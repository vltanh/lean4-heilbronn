module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmppmmmppm

/-! Scalar-area row `rmmppmppmmmppm` of the six-contact IIRR proof. -/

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


namespace rmmppmppmmmppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,1,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,1,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨5,0,1,6,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨1,0,2,3,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,0,4,5,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.quad (4,5,9,8) [6] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.fan (0,4,5) 6)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.fan (0,4,8) 9)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (0,5,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (0,1,6) 7)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (0,6,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (0,7,8) 9)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,4,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,5,8) 9)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,6,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (4,1,8) 6)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨0,3,1,7,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨8,0,2,1,9⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.fan (0,4,1) 6)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.fan (0,1,8) 7)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (0,1,8) 9)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.fan (2,1,8) 9)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (3,1,9) 7)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.fan (4,5,8) 6)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨0,2,4,1,9⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨0,5,6,7,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨1,0,4,8,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨6,0,4,1,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨7,0,4,1,6⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨8,0,5,1,6⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,0,5,6,7⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨8,0,1,7,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨8,0,6,7,9⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨9,0,2,3,1⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨9,0,3,4,1⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (3,7,8) 9)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (4,1,7) 6)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨1,0,4,6,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨6,0,5,1,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨8,3,4,5,7⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨4,1,6,7,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨1,0,7,8,9⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.fan (4,5,7) 6)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 59, 35],⟨areaIndex (0,4,7),false,(223233/500000)⟩⟩, ⟨.polynomial 0,[18, 64, 60],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 1,[18, 62, 61],⟨areaIndex (5,1,7),false,(12727/40000)⟩⟩, ⟨.polynomial 2,[10, 48, 29],⟨areaIndex (3,7,8),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 3,[11, 46, 28],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 4,[74, 63, 73, 71, 25],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 4,[75, 64, 74, 72, 27],⟨areaIndex (0,3,1),true,(124191/1000000)⟩⟩, ⟨.polynomial 5,[75, 69, 1, 71, 21],⟨areaIndex (0,2,4),true,(77397/500000)⟩⟩,
    ⟨.polynomial 6,[73, 67, 72, 68, 24],⟨areaIndex (0,4,7),true,(179479/1000000)⟩⟩, ⟨.polynomial 7,[74, 67, 71, 70, 26],⟨areaIndex (0,5,8),true,(331677/1000000)⟩⟩,
    ⟨.polynomial 8,[79, 54, 3, 63, 23],⟨areaIndex (0,3,8),true,(148529/1000000)⟩⟩, ⟨.polynomial 8,[80, 55, 4, 64, 30],⟨areaIndex (2,3,1),true,(137987/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(137987/1000000)⟩, ⟨areaIndex (0,3,8),true,(148529/1000000)⟩, ⟨areaIndex (0,5,8),true,(331677/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(179479/1000000)⟩, ⟨areaIndex (0,2,4),true,(77397/500000)⟩, ⟨areaIndex (0,3,1),true,(124191/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(145169/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,7,8),false,(614137/1000000)⟩,
    ⟨areaIndex (5,1,7),false,(12727/40000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,4,7),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 9,[5, 55, 1, 58, 19],⟨areaIndex (0,3,6),true,(47547/500000)⟩⟩, ⟨.polynomial 10,[1, 61, 66, 62, 20],⟨areaIndex (2,3,4),true,(64389/500000)⟩⟩,
    ⟨.polynomial 11,[6, 63, 78, 0, 26],⟨areaIndex (0,3,4),true,(39743/200000)⟩⟩, ⟨.polynomial 12,[0, 46, 77, 62, 24],⟨areaIndex (0,4,9),true,(26057/200000)⟩⟩,
    ⟨.polynomial 13,[80, 54, 78, 57, 34],⟨areaIndex (4,1,8),true,(145029/500000)⟩⟩, ⟨.polynomial 14,[8, 55, 79, 56, 35],⟨areaIndex (4,7,8),true,(168977/1000000)⟩⟩,
    ⟨.polynomial 15,[82, 52, 9, 54, 16],⟨areaIndex (0,4,6),true,(128439/1000000)⟩⟩, ⟨.polynomial 16,[80, 48, 9, 49, 23],⟨areaIndex (0,5,6),true,(96121/1000000)⟩⟩,
    ⟨.polynomial 17,[88, 64, 78, 8, 31],⟨areaIndex (0,3,1),true,(169763/1000000)⟩⟩, ⟨.polynomial 18,[0, 56, 85, 66, 31],⟨areaIndex (0,1,7),true,(28979/250000)⟩⟩,
    ⟨.polynomial 19,[83, 5, 80, 63, 39],⟨areaIndex (5,1,8),true,(44433/250000)⟩⟩, ⟨.polynomial 20,[68, 47, 67, 48, 18],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (5,1,8),true,(44433/250000)⟩, ⟨areaIndex (0,1,7),true,(28979/250000)⟩,
    ⟨areaIndex (0,3,1),true,(169763/1000000)⟩, ⟨areaIndex (0,5,6),true,(96121/1000000)⟩, ⟨areaIndex (0,4,6),true,(128439/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(168977/1000000)⟩, ⟨areaIndex (4,1,8),true,(145029/500000)⟩, ⟨areaIndex (0,4,9),true,(26057/200000)⟩,
    ⟨areaIndex (0,3,4),true,(39743/200000)⟩, ⟨areaIndex (2,3,4),true,(64389/500000)⟩, ⟨areaIndex (0,3,6),true,(47547/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[84, 59, 2, 63, 21],⟨areaIndex (0,4,7),true,(183193/1000000)⟩⟩, ⟨.polynomial 21,[85, 60, 3, 64, 24],⟨areaIndex (5,1,7),true,(130553/1000000)⟩⟩,
    ⟨.polynomial 22,[86, 8, 81, 65, 25],⟨areaIndex (5,7,8),true,(209547/1000000)⟩⟩, ⟨.polynomial 23,[21, 71, 85, 80, 38],⟨areaIndex (0,3,8),true,(175041/1000000)⟩⟩,
    ⟨.polynomial 24,[0, 11, 86, 76, 35],⟨areaIndex (0,4,8),true,(61089/200000)⟩⟩, ⟨.polynomial 25,[1, 53, 83, 73, 43],⟨areaIndex (3,8,9),true,(49373/500000)⟩⟩,
    ⟨.polynomial 26,[1, 3, 85, 68, 45],⟨areaIndex (4,7,8),true,(173307/1000000)⟩⟩, ⟨.polynomial 27,[2, 53, 85, 0, 36],⟨areaIndex (0,7,8),true,(287251/1000000)⟩⟩,
    ⟨.polynomial 28,[76, 61, 75, 9, 40],⟨areaIndex (1,6,8),true,(151737/1000000)⟩⟩, ⟨.polynomial 29,[77, 55, 3, 9, 29],⟨areaIndex (1,8,9),true,(24851/200000)⟩⟩,
    ⟨.polynomial 30,[18, 62, 88, 71, 39],⟨areaIndex (0,5,9),true,(245571/1000000)⟩⟩, ⟨.polynomial 31,[82, 63, 5, 72, 40],⟨areaIndex (3,5,9),true,(116771/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(116771/500000)⟩, ⟨areaIndex (0,5,9),true,(245571/1000000)⟩, ⟨areaIndex (1,8,9),true,(24851/200000)⟩,
    ⟨areaIndex (1,6,8),true,(151737/1000000)⟩, ⟨areaIndex (0,7,8),true,(287251/1000000)⟩, ⟨areaIndex (4,7,8),true,(173307/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(49373/500000)⟩, ⟨areaIndex (0,4,8),true,(61089/200000)⟩, ⟨areaIndex (0,3,8),true,(175041/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(209547/1000000)⟩, ⟨areaIndex (5,1,7),true,(130553/1000000)⟩, ⟨areaIndex (0,4,7),true,(183193/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[83, 59, 6, 68, 41],⟨areaIndex (3,6,9),true,(115047/1000000)⟩⟩, ⟨.polynomial 33,[42],⟨areaIndex (4,5,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[23, 9, 41, 40, 39, 38],⟨areaIndex (0,4,9),true,(68749/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[26, 20, 95, 42, 41, 40, 39],⟨areaIndex (0,6,9),true,(19293/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[107, 15, 8, 43, 42, 41, 40],⟨areaIndex (0,7,9),true,(6823/40000)⟩⟩, ⟨.polynomial 34,[22, 21, 81],⟨areaIndex (0,4,5),true,(7939/25000)⟩⟩,
    ⟨.polynomial 0,[59, 20, 77],⟨areaIndex (0,4,7),false,(8471/20000)⟩⟩, ⟨.polynomial 0,[60, 18, 21],⟨areaIndex (4,1,7),false,(519357/1000000)⟩⟩,
    ⟨.polynomial 35,[5, 98, 75],⟨areaIndex (0,4,8),true,(161749/500000)⟩⟩, ⟨.polynomial 1,[105, 23, 19],⟨areaIndex (0,5,1),true,(339469/1000000)⟩⟩,
    ⟨.polynomial 36,[11, 100, 74],⟨areaIndex (0,5,8),true,(431571/1000000)⟩⟩, ⟨.polynomial 37,[25, 104, 74],⟨areaIndex (0,1,6),true,(75479/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(75479/250000)⟩, ⟨areaIndex (0,5,8),true,(431571/1000000)⟩, ⟨areaIndex (0,5,1),true,(339469/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(161749/500000)⟩, ⟨areaIndex (4,1,7),false,(519357/1000000)⟩, ⟨areaIndex (0,4,7),false,(8471/20000)⟩,
    ⟨areaIndex (0,4,5),true,(7939/25000)⟩, ⟨areaIndex (0,7,9),true,(6823/40000)⟩, ⟨areaIndex (0,6,9),true,(19293/125000)⟩,
    ⟨areaIndex (0,4,9),true,(68749/500000)⟩, ⟨areaIndex (4,5,9),true,(147/500)⟩, ⟨areaIndex (3,6,9),true,(115047/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 38,[8, 102, 71],⟨areaIndex (0,6,8),true,(42543/125000)⟩⟩, ⟨.polynomial 39,[8, 103, 71],⟨areaIndex (0,7,8),true,(14263/40000)⟩⟩,
    ⟨.polynomial 40,[97, 20, 81],⟨areaIndex (3,4,8),true,(142373/500000)⟩⟩, ⟨.polynomial 40,[60, 98, 21],⟨areaIndex (4,8,9),false,(74627/500000)⟩⟩,
    ⟨.polynomial 41,[16, 22, 80],⟨areaIndex (3,5,8),true,(53161/125000)⟩⟩, ⟨.polynomial 2,[60, 98, 29],⟨areaIndex (3,7,8),false,(587961/1000000)⟩⟩,
    ⟨.polynomial 3,[61, 24, 20],⟨areaIndex (3,1,9),false,(36071/62500)⟩⟩, ⟨.polynomial 42,[18, 25, 78],⟨areaIndex (3,6,8),true,(306793/1000000)⟩⟩,
    ⟨.polynomial 43,[92, 89, 23],⟨areaIndex (4,1,8),true,(337737/1000000)⟩⟩, ⟨.polynomial 4,[126, 115, 125, 29, 77],⟨areaIndex (0,2,8),true,(160303/1000000)⟩⟩,
    ⟨.polynomial 5,[126, 13, 0, 122, 72],⟨areaIndex (0,2,4),true,(172683/1000000)⟩⟩, ⟨.polynomial 44,[38, 10, 31, 11, 73],⟨areaIndex (0,3,6),true,(67581/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(67581/500000)⟩, ⟨areaIndex (0,2,4),true,(172683/1000000)⟩, ⟨areaIndex (0,2,8),true,(160303/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(337737/1000000)⟩, ⟨areaIndex (3,6,8),true,(306793/1000000)⟩, ⟨areaIndex (3,1,9),false,(36071/62500)⟩,
    ⟨areaIndex (3,7,8),false,(587961/1000000)⟩, ⟨areaIndex (3,5,8),true,(53161/125000)⟩, ⟨areaIndex (4,8,9),false,(74627/500000)⟩,
    ⟨areaIndex (3,4,8),true,(142373/500000)⟩, ⟨areaIndex (0,7,8),true,(14263/40000)⟩, ⟨areaIndex (0,6,8),true,(42543/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 45,[39, 10, 32, 38, 74],⟨areaIndex (0,3,7),true,(98749/1000000)⟩⟩, ⟨.polynomial 6,[19, 39, 125, 121, 77],⟨areaIndex (0,4,7),true,(100513/500000)⟩⟩,
    ⟨.polynomial 8,[131, 106, 41, 115, 81],⟨areaIndex (2,3,1),true,(145673/1000000)⟩⟩, ⟨.polynomial 46,[0, 110, 115, 112, 8],⟨areaIndex (2,3,4),true,(27061/200000)⟩⟩,
    ⟨.polynomial 11,[5, 113, 128, 0, 76],⟨areaIndex (0,3,4),true,(8633/40000)⟩⟩, ⟨.polynomial 47,[0, 100, 3, 114, 82],⟨areaIndex (3,4,7),true,(122013/500000)⟩⟩,
    ⟨.polynomial 12,[1, 97, 21, 113, 75],⟨areaIndex (0,4,9),true,(9193/62500)⟩⟩, ⟨.polynomial 14,[5, 105, 22, 106, 85],⟨areaIndex (4,7,8),true,(193319/1000000)⟩⟩,
    ⟨.polynomial 15,[132, 102, 6, 104, 24],⟨areaIndex (0,4,6),true,(16027/100000)⟩⟩, ⟨.polynomial 48,[0, 12, 24, 105, 86],⟨areaIndex (4,6,8),true,(102893/1000000)⟩⟩,
    ⟨.polynomial 16,[24, 99, 23, 100, 74],⟨areaIndex (0,5,6),true,(60681/500000)⟩⟩, ⟨.polynomial 17,[139, 115, 129, 8, 82],⟨areaIndex (0,3,1),true,(43853/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(43853/250000)⟩, ⟨areaIndex (0,5,6),true,(60681/500000)⟩, ⟨areaIndex (4,6,8),true,(102893/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(16027/100000)⟩, ⟨areaIndex (4,7,8),true,(193319/1000000)⟩, ⟨areaIndex (0,4,9),true,(9193/62500)⟩,
    ⟨areaIndex (3,4,7),true,(122013/500000)⟩, ⟨areaIndex (0,3,4),true,(8633/40000)⟩, ⟨areaIndex (2,3,4),true,(27061/200000)⟩,
    ⟨areaIndex (2,3,1),true,(145673/1000000)⟩, ⟨areaIndex (0,4,7),true,(100513/500000)⟩, ⟨areaIndex (0,3,7),true,(98749/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 18,[0, 107, 136, 117, 82],⟨areaIndex (0,1,7),true,(29387/250000)⟩⟩, ⟨.polynomial 19,[27, 16, 131, 114, 90],⟨areaIndex (5,1,8),true,(218937/1000000)⟩⟩,
    ⟨.polynomial 20,[119, 40, 118, 99, 19],⟨areaIndex (1,7,8),true,(65927/500000)⟩⟩, ⟨.polynomial 49,[14, 114, 135, 9, 32],⟨areaIndex (3,5,7),true,(118629/1000000)⟩⟩,
    ⟨.polynomial 21,[136, 111, 3, 115, 33],⟨areaIndex (5,1,7),true,(138691/1000000)⟩⟩, ⟨.polynomial 22,[137, 9, 27, 116, 34],⟨areaIndex (5,7,8),true,(277329/1000000)⟩⟩,
    ⟨.polynomial 23,[20, 122, 136, 131, 89],⟨areaIndex (0,3,8),true,(46541/250000)⟩⟩, ⟨.polynomial 50,[21, 45, 133, 129, 93],⟨areaIndex (2,8,9),true,(103193/1000000)⟩⟩,
    ⟨.polynomial 24,[1, 23, 138, 29, 87],⟨areaIndex (0,4,8),true,(162777/500000)⟩⟩, ⟨.polynomial 25,[2, 47, 135, 125, 95],⟨areaIndex (3,8,9),true,(107119/1000000)⟩⟩,
    ⟨.polynomial 25,[96, 88, 136, 126, 48],⟨areaIndex (0,3,8),false,(501551/1000000)⟩⟩, ⟨.polynomial 26,[2, 5, 33, 121, 98],⟨areaIndex (4,7,8),true,(11593/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11593/50000)⟩, ⟨areaIndex (0,3,8),false,(501551/1000000)⟩, ⟨areaIndex (3,8,9),true,(107119/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(162777/500000)⟩, ⟨areaIndex (2,8,9),true,(103193/1000000)⟩, ⟨areaIndex (0,3,8),true,(46541/250000)⟩,
    ⟨areaIndex (5,7,8),true,(277329/1000000)⟩, ⟨areaIndex (5,1,7),true,(138691/1000000)⟩, ⟨areaIndex (3,5,7),true,(118629/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(65927/500000)⟩, ⟨areaIndex (5,1,8),true,(218937/1000000)⟩, ⟨areaIndex (0,1,7),true,(29387/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 28,[128, 113, 28, 10, 92],⟨areaIndex (1,6,8),true,(175111/1000000)⟩⟩, ⟨.polynomial 51,[32, 107, 3, 7, 31],⟨areaIndex (5,8,9),true,(23559/200000)⟩⟩,
    ⟨.polynomial 29,[130, 108, 4, 11, 32],⟨areaIndex (1,8,9),true,(66897/500000)⟩⟩, ⟨.polynomial 30,[20, 1, 141, 49, 35],⟨areaIndex (0,5,9),true,(74819/250000)⟩⟩,
    ⟨.polynomial 31,[135, 2, 6, 50, 36],⟨areaIndex (3,5,9),true,(711/2500)⟩⟩, ⟨.polynomial 33,[37],⟨areaIndex (4,5,9),true,(149873/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[159, 31, 32, 93, 92, 91, 90],⟨areaIndex (0,2,9),true,(133087/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[26, 10, 94, 93, 92, 91],⟨areaIndex (0,4,9),true,(2307/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[20, 156, 150, 95, 94, 93, 92],⟨areaIndex (0,1,9),true,(229139/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[33, 24, 44, 96, 95, 94, 93],⟨areaIndex (0,6,9),true,(12373/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[33, 32, 44, 97, 96, 95, 94],⟨areaIndex (0,7,9),true,(98479/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[19, 134, 17, 98, 97, 96, 95],⟨areaIndex (5,7,9),true,(12853/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12853/62500)⟩, ⟨areaIndex (0,7,9),true,(98479/500000)⟩, ⟨areaIndex (0,6,9),true,(12373/62500)⟩,
    ⟨areaIndex (0,1,9),true,(229139/500000)⟩, ⟨areaIndex (0,4,9),true,(2307/15625)⟩, ⟨areaIndex (0,2,9),true,(133087/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(149873/500000)⟩, ⟨areaIndex (3,5,9),true,(711/2500)⟩, ⟨areaIndex (0,5,9),true,(74819/250000)⟩,
    ⟨areaIndex (1,8,9),true,(66897/500000)⟩, ⟨areaIndex (5,8,9),true,(23559/200000)⟩, ⟨areaIndex (1,6,8),true,(175111/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 34,[27, 25, 136],⟨areaIndex (0,4,5),true,(46829/125000)⟩⟩, ⟨.polynomial 52,[114, 28, 133],⟨areaIndex (0,1,6),false,(141299/250000)⟩⟩,
    ⟨.polynomial 0,[115, 25, 133],⟨areaIndex (0,4,7),false,(210959/500000)⟩⟩, ⟨.polynomial 0,[116, 37, 26],⟨areaIndex (4,1,7),false,(124973/250000)⟩⟩,
    ⟨.polynomial 35,[8, 154, 131],⟨areaIndex (0,4,8),true,(20853/62500)⟩⟩, ⟨.polynomial 1,[161, 28, 24],⟨areaIndex (0,5,1),true,(349239/1000000)⟩⟩,
    ⟨.polynomial 36,[14, 156, 16],⟨areaIndex (0,5,8),true,(510071/1000000)⟩⟩, ⟨.polynomial 37,[30, 160, 130],⟨areaIndex (0,1,6),true,(75887/250000)⟩⟩,
    ⟨.polynomial 53,[118, 31, 29],⟨areaIndex (0,7,8),false,(71133/125000)⟩⟩, ⟨.polynomial 54,[119, 159, 18],⟨areaIndex (0,1,9),false,(73959/125000)⟩⟩,
    ⟨.polynomial 38,[12, 160, 129],⟨areaIndex (0,6,8),true,(11999/31250)⟩⟩, ⟨.polynomial 39,[12, 161, 129],⟨areaIndex (0,7,8),true,(191479/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(191479/500000)⟩, ⟨areaIndex (0,6,8),true,(11999/31250)⟩, ⟨areaIndex (0,1,9),false,(73959/125000)⟩,
    ⟨areaIndex (0,7,8),false,(71133/125000)⟩, ⟨areaIndex (0,1,6),true,(75887/250000)⟩, ⟨areaIndex (0,5,8),true,(510071/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(349239/1000000)⟩, ⟨areaIndex (0,4,8),true,(20853/62500)⟩, ⟨areaIndex (4,1,7),false,(124973/250000)⟩,
    ⟨areaIndex (0,4,7),false,(210959/500000)⟩, ⟨areaIndex (0,1,6),false,(141299/250000)⟩, ⟨areaIndex (0,4,5),true,(46829/125000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 55,[119, 28, 21],⟨areaIndex (2,1,9),false,(707299/1000000)⟩⟩, ⟨.polynomial 40,[156, 27, 140],⟨areaIndex (3,4,8),true,(293119/1000000)⟩⟩,
    ⟨.polynomial 40,[119, 157, 28],⟨areaIndex (4,8,9),false,(140881/1000000)⟩⟩, ⟨.polynomial 41,[22, 29, 25],⟨areaIndex (3,5,8),true,(254657/500000)⟩⟩,
    ⟨.polynomial 2,[119, 157, 37],⟨areaIndex (3,7,8),false,(575283/1000000)⟩⟩, ⟨.polynomial 3,[120, 31, 26],⟨areaIndex (3,1,9),false,(69903/125000)⟩⟩,
    ⟨.polynomial 56,[0, 159, 139],⟨areaIndex (3,7,9),false,(46653/125000)⟩⟩, ⟨.polynomial 57,[155, 45, 144],⟨areaIndex (4,5,8),true,(288893/1000000)⟩⟩,
    ⟨.polynomial 43,[152, 46, 31],⟨areaIndex (4,1,8),true,(92751/250000)⟩⟩, ⟨.polynomial 4,[186, 175, 185, 38, 137],⟨areaIndex (0,2,8),true,(81177/500000)⟩⟩,
    ⟨.polynomial 58,[186, 26, 27, 182, 12],⟨areaIndex (0,2,4),true,(179311/1000000)⟩⟩, ⟨.polynomial 59,[47, 18, 40, 183, 133],⟨areaIndex (0,3,4),true,(2867/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(2867/12500)⟩, ⟨areaIndex (0,2,4),true,(179311/1000000)⟩, ⟨areaIndex (0,2,8),true,(81177/500000)⟩,
    ⟨areaIndex (4,1,8),true,(92751/250000)⟩, ⟨areaIndex (4,5,8),true,(288893/1000000)⟩, ⟨areaIndex (3,7,9),false,(46653/125000)⟩,
    ⟨areaIndex (3,1,9),false,(69903/125000)⟩, ⟨areaIndex (3,7,8),false,(575283/1000000)⟩, ⟨areaIndex (3,5,8),true,(254657/500000)⟩,
    ⟨areaIndex (4,8,9),false,(140881/1000000)⟩, ⟨areaIndex (3,4,8),true,(293119/1000000)⟩, ⟨areaIndex (2,1,9),false,(707299/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 44,[48, 13, 41, 16, 134],⟨areaIndex (0,3,6),true,(75667/500000)⟩⟩, ⟨.polynomial 45,[49, 13, 42, 48, 135],⟨areaIndex (0,3,7),true,(108811/1000000)⟩⟩,
    ⟨.polynomial 6,[25, 49, 186, 182, 138],⟨areaIndex (0,4,7),true,(673/3125)⟩⟩, ⟨.polynomial 60,[52, 15, 183, 16, 138],⟨areaIndex (0,6,7),true,(50207/500000)⟩⟩,
    ⟨.polynomial 8,[193, 168, 52, 177, 41],⟨areaIndex (2,3,1),true,(16121/100000)⟩⟩, ⟨.polynomial 61,[174, 43, 172, 169, 134],⟨areaIndex (3,1,9),true,(5091/12500)⟩⟩,
    ⟨.polynomial 47,[6, 161, 3, 175, 143],⟨areaIndex (3,4,7),true,(130397/500000)⟩⟩, ⟨.polynomial 15,[191, 161, 4, 163, 27],⟨areaIndex (0,4,6),true,(169177/1000000)⟩⟩,
    ⟨.polynomial 16,[26, 157, 25, 158, 132],⟨areaIndex (0,5,6),true,(16907/125000)⟩⟩, ⟨.polynomial 17,[197, 173, 187, 4, 140],⟨areaIndex (0,3,1),true,(18683/100000)⟩⟩,
    ⟨.polynomial 18,[0, 165, 194, 175, 140],⟨areaIndex (0,1,7),true,(7553/62500)⟩⟩, ⟨.polynomial 19,[29, 14, 189, 172, 148],⟨areaIndex (5,1,8),true,(59291/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(59291/250000)⟩, ⟨areaIndex (0,1,7),true,(7553/62500)⟩, ⟨areaIndex (0,3,1),true,(18683/100000)⟩,
    ⟨areaIndex (0,5,6),true,(16907/125000)⟩, ⟨areaIndex (0,4,6),true,(169177/1000000)⟩, ⟨areaIndex (3,4,7),true,(130397/500000)⟩,
    ⟨areaIndex (3,1,9),true,(5091/12500)⟩, ⟨areaIndex (2,3,1),true,(16121/100000)⟩, ⟨areaIndex (0,6,7),true,(50207/500000)⟩,
    ⟨areaIndex (0,4,7),true,(673/3125)⟩, ⟨areaIndex (0,3,7),true,(108811/1000000)⟩, ⟨areaIndex (0,3,6),true,(75667/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 62,[196, 45, 39, 15, 146],⟨areaIndex (4,1,9),true,(321181/1000000)⟩⟩, ⟨.polynomial 20,[178, 46, 177, 158, 19],⟨areaIndex (1,7,8),true,(137663/1000000)⟩⟩,
    ⟨.polynomial 63,[6, 49, 27, 170, 36],⟨areaIndex (4,6,8),true,(57797/500000)⟩⟩, ⟨.polynomial 49,[13, 174, 195, 8, 36],⟨areaIndex (3,5,7),true,(129437/1000000)⟩⟩,
    ⟨.polynomial 21,[196, 171, 5, 175, 37],⟨areaIndex (5,1,7),true,(14141/100000)⟩⟩, ⟨.polynomial 22,[197, 53, 29, 176, 38],⟨areaIndex (5,7,8),true,(38043/125000)⟩⟩,
    ⟨.polynomial 64,[7, 172, 14, 173, 39],⟨areaIndex (1,6,7),true,(93037/1000000)⟩⟩, ⟨.polynomial 23,[21, 183, 197, 192, 150],⟨areaIndex (0,3,8),true,(187671/1000000)⟩⟩,
    ⟨.polynomial 50,[22, 53, 194, 190, 154],⟨areaIndex (2,8,9),true,(105397/1000000)⟩⟩, ⟨.polynomial 24,[1, 24, 199, 31, 148],⟨areaIndex (0,4,8),true,(68251/200000)⟩⟩,
    ⟨.polynomial 25,[2, 55, 196, 186, 156],⟨areaIndex (3,8,9),true,(21907/200000)⟩⟩, ⟨.polynomial 25,[157, 149, 197, 187, 56],⟨areaIndex (0,3,8),false,(465793/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(465793/1000000)⟩, ⟨areaIndex (3,8,9),true,(21907/200000)⟩, ⟨areaIndex (0,4,8),true,(68251/200000)⟩,
    ⟨areaIndex (2,8,9),true,(105397/1000000)⟩, ⟨areaIndex (0,3,8),true,(187671/1000000)⟩, ⟨areaIndex (1,6,7),true,(93037/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(38043/125000)⟩, ⟨areaIndex (5,1,7),true,(14141/100000)⟩, ⟨areaIndex (3,5,7),true,(129437/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(57797/500000)⟩, ⟨areaIndex (1,7,8),true,(137663/1000000)⟩, ⟨areaIndex (4,1,9),true,(321181/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 26,[2, 6, 36, 28, 159],⟨areaIndex (4,7,8),true,(131033/500000)⟩⟩, ⟨.polynomial 27,[3, 167, 199, 0, 34],⟨areaIndex (0,7,8),true,(398271/1000000)⟩⟩,
    ⟨.polynomial 65,[204, 175, 39, 14, 161],⟨areaIndex (1,6,8),true,(95059/500000)⟩⟩, ⟨.polynomial 66,[40, 9, 1, 176, 162],⟨areaIndex (6,7,8),true,(188031/1000000)⟩⟩,
    ⟨.polynomial 67,[206, 170, 202, 14, 43],⟨areaIndex (1,8,9),true,(27183/200000)⟩⟩, ⟨.polynomial 68,[42, 171, 203, 1, 44],⟨areaIndex (6,8,9),true,(93479/1000000)⟩⟩,
    ⟨.polynomial 69,[158, 39, 7, 34, 40],⟨areaIndex (5,8,9),false,(253549/1000000)⟩⟩, ⟨.polynomial 70,[41, 2, 8, 34, 158],⟨areaIndex (4,8,9),true,(100579/1000000)⟩⟩,
    ⟨.polynomial 70,[159, 41, 42, 3, 9],⟨areaIndex (4,1,8),false,(332701/500000)⟩⟩, ⟨.polynomial 51,[41, 175, 10, 15, 40],⟨areaIndex (5,8,9),true,(140283/1000000)⟩⟩,
    ⟨.polynomial 29,[198, 176, 11, 20, 41],⟨areaIndex (1,8,9),true,(138403/1000000)⟩⟩, ⟨.polynomial 71,[64, 29, 62, 207, 46],⟨areaIndex (0,3,9),true,(136891/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(136891/1000000)⟩, ⟨areaIndex (1,8,9),true,(138403/1000000)⟩, ⟨areaIndex (5,8,9),true,(140283/1000000)⟩,
    ⟨areaIndex (4,1,8),false,(332701/500000)⟩, ⟨areaIndex (4,8,9),true,(100579/1000000)⟩, ⟨areaIndex (5,8,9),false,(253549/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(93479/1000000)⟩, ⟨areaIndex (1,8,9),true,(27183/200000)⟩, ⟨areaIndex (6,7,8),true,(188031/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(95059/500000)⟩, ⟨areaIndex (0,7,8),true,(398271/1000000)⟩, ⟨areaIndex (4,7,8),true,(131033/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 72,[0, 23, 63, 203, 42],⟨areaIndex (0,4,9),true,(154833/1000000)⟩⟩, ⟨.polynomial 30,[0, 3, 211, 67, 46],⟨areaIndex (0,5,9),true,(352047/1000000)⟩⟩,
    ⟨.polynomial 31,[205, 4, 15, 68, 47],⟨areaIndex (3,5,9),true,(325657/1000000)⟩⟩, ⟨.polynomial 73,[0, 181, 16, 63, 8],⟨areaIndex (3,7,9),true,(20829/100000)⟩⟩,
    ⟨.polynomial 73,[1, 182, 17, 64, 45],⟨areaIndex (5,8,9),true,(141501/1000000)⟩⟩, ⟨.polynomial 33,[50],⟨areaIndex (4,5,9),true,(308119/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[231, 43, 44, 165, 164, 163, 162],⟨areaIndex (0,2,9),true,(67727/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[43, 21, 166, 165, 164, 163],⟨areaIndex (0,4,9),true,(77811/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[34, 228, 222, 167, 166, 165, 164],⟨areaIndex (0,1,9),true,(115867/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[44, 37, 58, 168, 167, 166, 165],⟨areaIndex (0,6,9),true,(43929/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[44, 43, 20, 169, 168, 167, 166],⟨areaIndex (0,7,9),true,(216813/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[42, 218, 217, 170, 169, 168, 167],⟨areaIndex (2,1,9),true,(225911/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(225911/500000)⟩, ⟨areaIndex (0,7,9),true,(216813/1000000)⟩, ⟨areaIndex (0,6,9),true,(43929/200000)⟩,
    ⟨areaIndex (0,1,9),true,(115867/250000)⟩, ⟨areaIndex (0,4,9),true,(77811/500000)⟩, ⟨areaIndex (0,2,9),true,(67727/500000)⟩,
    ⟨areaIndex (4,5,9),true,(308119/1000000)⟩, ⟨areaIndex (5,8,9),true,(141501/1000000)⟩, ⟨areaIndex (3,7,9),true,(20829/100000)⟩,
    ⟨areaIndex (3,5,9),true,(325657/1000000)⟩, ⟨areaIndex (0,5,9),true,(352047/1000000)⟩, ⟨areaIndex (0,4,9),true,(154833/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[32, 207, 30, 171, 170, 169, 168],⟨areaIndex (5,7,9),true,(27241/125000)⟩⟩, ⟨.polynomial 34,[41, 40, 209],⟨areaIndex (0,4,5),true,(397433/1000000)⟩⟩,
    ⟨.polynomial 52,[187, 42, 206],⟨areaIndex (0,1,6),false,(556289/1000000)⟩⟩, ⟨.polynomial 0,[188, 40, 206],⟨areaIndex (0,4,7),false,(209309/500000)⟩⟩,
    ⟨.polynomial 0,[189, 49, 41],⟨areaIndex (4,1,7),false,(241129/500000)⟩⟩, ⟨.polynomial 35,[9, 227, 21],⟨areaIndex (0,4,8),true,(349201/1000000)⟩⟩,
    ⟨.polynomial 1,[234, 43, 37],⟨areaIndex (0,5,1),true,(177629/500000)⟩⟩, ⟨.polynomial 36,[17, 229, 14],⟨areaIndex (0,5,8),true,(146637/250000)⟩⟩,
    ⟨.polynomial 37,[45, 52, 37],⟨areaIndex (0,1,6),true,(314299/1000000)⟩⟩, ⟨.polynomial 53,[191, 46, 43],⟨areaIndex (0,7,8),false,(111991/200000)⟩⟩,
    ⟨.polynomial 54,[13, 232, 23],⟨areaIndex (0,1,8),true,(694871/1000000)⟩⟩, ⟨.polynomial 54,[193, 233, 24],⟨areaIndex (0,1,9),false,(587063/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),false,(587063/1000000)⟩, ⟨areaIndex (0,1,8),true,(694871/1000000)⟩, ⟨areaIndex (0,7,8),false,(111991/200000)⟩,
    ⟨areaIndex (0,1,6),true,(314299/1000000)⟩, ⟨areaIndex (0,5,8),true,(146637/250000)⟩, ⟨areaIndex (0,5,1),true,(177629/500000)⟩,
    ⟨areaIndex (0,4,8),true,(349201/1000000)⟩, ⟨areaIndex (4,1,7),false,(241129/500000)⟩, ⟨areaIndex (0,4,7),false,(209309/500000)⟩,
    ⟨areaIndex (0,1,6),false,(556289/1000000)⟩, ⟨areaIndex (0,4,5),true,(397433/1000000)⟩, ⟨areaIndex (5,7,9),true,(27241/125000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 38,[14, 234, 30],⟨areaIndex (0,6,8),true,(101531/250000)⟩⟩, ⟨.polynomial 39,[14, 235, 203],⟨areaIndex (0,7,8),true,(402813/1000000)⟩⟩,
    ⟨.polynomial 55,[14, 41, 27],⟨areaIndex (2,1,8),true,(347811/500000)⟩⟩, ⟨.polynomial 55,[194, 42, 28],⟨areaIndex (2,1,9),false,(350243/500000)⟩⟩,
    ⟨.polynomial 40,[231, 41, 32],⟨areaIndex (3,4,8),true,(151557/500000)⟩⟩, ⟨.polynomial 40,[194, 232, 33],⟨areaIndex (3,8,9),false,(147421/1000000)⟩⟩,
    ⟨.polynomial 40,[195, 233, 43],⟨areaIndex (4,8,9),false,(27693/200000)⟩⟩, ⟨.polynomial 41,[28, 44, 26],⟨areaIndex (3,5,8),true,(576693/1000000)⟩⟩,
    ⟨.polynomial 2,[195, 233, 54],⟨areaIndex (3,7,8),false,(284737/500000)⟩⟩, ⟨.polynomial 3,[196, 46, 34],⟨areaIndex (3,1,9),false,(552199/1000000)⟩⟩,
    ⟨.polynomial 74,[30, 47, 212],⟨areaIndex (3,7,8),true,(16433/40000)⟩⟩, ⟨.polynomial 57,[231, 56, 220],⟨areaIndex (4,5,8),true,(150797/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(150797/500000)⟩, ⟨areaIndex (3,7,8),true,(16433/40000)⟩, ⟨areaIndex (3,1,9),false,(552199/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(284737/500000)⟩, ⟨areaIndex (3,5,8),true,(576693/1000000)⟩, ⟨areaIndex (4,8,9),false,(27693/200000)⟩,
    ⟨areaIndex (3,8,9),false,(147421/1000000)⟩, ⟨areaIndex (3,4,8),true,(151557/500000)⟩, ⟨areaIndex (2,1,9),false,(350243/500000)⟩,
    ⟨areaIndex (2,1,8),true,(347811/500000)⟩, ⟨areaIndex (0,7,8),true,(402813/1000000)⟩, ⟨areaIndex (0,6,8),true,(101531/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 75,[228, 226, 53],⟨areaIndex (4,1,7),true,(279037/1000000)⟩⟩, ⟨.polynomial 43,[229, 58, 46],⟨areaIndex (4,1,8),true,(49839/125000)⟩⟩,
    ⟨.polynomial 4,[263, 15, 262, 54, 214],⟨areaIndex (0,2,8),true,(162793/1000000)⟩⟩, ⟨.polynomial 58,[263, 31, 32, 259, 15],⟨areaIndex (0,2,4),true,(9239/50000)⟩⟩,
    ⟨.polynomial 44,[66, 15, 56, 19, 210],⟨areaIndex (0,3,6),true,(41193/250000)⟩⟩, ⟨.polynomial 76,[27, 15, 23, 257, 212],⟨areaIndex (0,4,7),true,(235277/1000000)⟩⟩,
    ⟨.polynomial 60,[69, 16, 258, 17, 213],⟨areaIndex (0,6,7),true,(112713/1000000)⟩⟩, ⟨.polynomial 8,[268, 243, 69, 252, 55],⟨areaIndex (2,3,1),true,(87933/500000)⟩⟩,
    ⟨.polynomial 61,[249, 57, 247, 244, 209],⟨areaIndex (3,1,9),true,(412197/1000000)⟩⟩, ⟨.polynomial 15,[265, 235, 3, 237, 28],⟨areaIndex (0,4,6),true,(44801/250000)⟩⟩,
    ⟨.polynomial 17,[270, 246, 23, 2, 213],⟨areaIndex (0,3,1),true,(49441/250000)⟩⟩, ⟨.polynomial 18,[0, 10, 267, 248, 213],⟨areaIndex (0,1,7),true,(24803/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24803/200000)⟩, ⟨areaIndex (0,3,1),true,(49441/250000)⟩, ⟨areaIndex (0,4,6),true,(44801/250000)⟩,
    ⟨areaIndex (3,1,9),true,(412197/1000000)⟩, ⟨areaIndex (2,3,1),true,(87933/500000)⟩, ⟨areaIndex (0,6,7),true,(112713/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(235277/1000000)⟩, ⟨areaIndex (0,3,6),true,(41193/250000)⟩, ⟨areaIndex (0,2,4),true,(9239/50000)⟩,
    ⟨areaIndex (0,2,8),true,(162793/1000000)⟩, ⟨areaIndex (4,1,8),true,(49839/125000)⟩, ⟨areaIndex (4,1,7),true,(279037/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 19,[29, 10, 25, 245, 221],⟨areaIndex (5,1,8),true,(126009/500000)⟩⟩, ⟨.polynomial 77,[34, 52, 26, 241, 269],⟨areaIndex (1,6,8),false,(1761/4000)⟩⟩,
    ⟨.polynomial 62,[270, 51, 41, 12, 220],⟨areaIndex (4,1,9),true,(85783/250000)⟩⟩, ⟨.polynomial 20,[252, 52, 251, 232, 17],⟨areaIndex (1,7,8),true,(140191/1000000)⟩⟩,
    ⟨.polynomial 63,[6, 61, 27, 244, 37],⟨areaIndex (4,6,8),true,(6457/50000)⟩⟩, ⟨.polynomial 78,[32, 238, 28, 239, 3],⟨areaIndex (0,5,6),true,(19023/125000)⟩⟩,
    ⟨.polynomial 21,[270, 17, 6, 249, 38],⟨areaIndex (5,1,7),true,(36161/250000)⟩⟩, ⟨.polynomial 22,[271, 66, 29, 250, 39],⟨areaIndex (5,7,8),true,(163343/500000)⟩⟩,
    ⟨.polynomial 64,[8, 246, 13, 19, 40],⟨areaIndex (1,6,7),true,(102681/1000000)⟩⟩, ⟨.polynomial 23,[18, 257, 34, 266, 224],⟨areaIndex (0,3,8),true,(2351/12500)⟩⟩,
    ⟨.polynomial 50,[19, 59, 268, 31, 228],⟨areaIndex (2,8,9),true,(106569/1000000)⟩⟩, ⟨.polynomial 24,[1, 21, 36, 30, 222],⟨areaIndex (0,4,8),true,(356957/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(356957/1000000)⟩, ⟨areaIndex (2,8,9),true,(106569/1000000)⟩, ⟨areaIndex (0,3,8),true,(2351/12500)⟩,
    ⟨areaIndex (1,6,7),true,(102681/1000000)⟩, ⟨areaIndex (5,7,8),true,(163343/500000)⟩, ⟨areaIndex (5,1,7),true,(36161/250000)⟩,
    ⟨areaIndex (0,5,6),true,(19023/125000)⟩, ⟨areaIndex (4,6,8),true,(6457/50000)⟩, ⟨areaIndex (1,7,8),true,(140191/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(85783/250000)⟩, ⟨areaIndex (1,6,8),false,(1761/4000)⟩, ⟨areaIndex (5,1,8),true,(126009/500000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 25,[2, 61, 270, 260, 230],⟨areaIndex (3,8,9),true,(110661/1000000)⟩⟩, ⟨.polynomial 25,[231, 31, 271, 261, 62],⟨areaIndex (0,3,8),false,(202731/500000)⟩⟩,
    ⟨.polynomial 26,[2, 6, 36, 26, 233],⟨areaIndex (4,7,8),true,(72727/250000)⟩⟩, ⟨.polynomial 27,[3, 241, 273, 0, 32],⟨areaIndex (0,7,8),true,(217569/500000)⟩⟩,
    ⟨.polynomial 65,[41, 249, 39, 15, 235],⟨areaIndex (1,6,8),true,(25501/125000)⟩⟩, ⟨.polynomial 66,[40, 9, 1, 250, 236],⟨areaIndex (6,7,8),true,(42309/200000)⟩⟩,
    ⟨.polynomial 79,[46, 244, 276, 10, 44],⟨areaIndex (5,8,9),true,(75837/500000)⟩⟩, ⟨.polynomial 67,[44, 245, 277, 15, 45],⟨areaIndex (1,8,9),true,(138691/1000000)⟩⟩,
    ⟨.polynomial 68,[43, 246, 278, 2, 46],⟨areaIndex (6,8,9),true,(20517/200000)⟩⟩, ⟨.polynomial 80,[40, 13, 34, 33, 233],⟨areaIndex (4,7,8),true,(296383/1000000)⟩⟩,
    ⟨.polynomial 69,[234, 39, 9, 34, 41],⟨areaIndex (5,8,9),false,(233483/1000000)⟩⟩, ⟨.polynomial 69,[235, 40, 42, 4, 10],⟨areaIndex (4,5,8),false,(525679/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(525679/1000000)⟩, ⟨areaIndex (5,8,9),false,(233483/1000000)⟩, ⟨areaIndex (4,7,8),true,(296383/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(20517/200000)⟩, ⟨areaIndex (1,8,9),true,(138691/1000000)⟩, ⟨areaIndex (5,8,9),true,(75837/500000)⟩,
    ⟨areaIndex (6,7,8),true,(42309/200000)⟩, ⟨areaIndex (1,6,8),true,(25501/125000)⟩, ⟨areaIndex (0,7,8),true,(217569/500000)⟩,
    ⟨areaIndex (4,7,8),true,(72727/250000)⟩, ⟨areaIndex (0,3,8),false,(202731/500000)⟩, ⟨areaIndex (3,8,9),true,(110661/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 70,[43, 4, 11, 34, 235],⟨areaIndex (4,8,9),true,(53841/500000)⟩⟩, ⟨.polynomial 51,[41, 251, 12, 17, 40],⟨areaIndex (5,8,9),true,(157661/1000000)⟩⟩,
    ⟨.polynomial 29,[274, 252, 13, 22, 41],⟨areaIndex (1,8,9),true,(70289/500000)⟩⟩, ⟨.polynomial 71,[68, 30, 66, 283, 47],⟨areaIndex (0,3,9),true,(141239/1000000)⟩⟩,
    ⟨.polynomial 72,[0, 25, 67, 279, 42],⟨areaIndex (0,4,9),true,(8291/50000)⟩⟩, ⟨.polynomial 30,[0, 3, 287, 71, 46],⟨areaIndex (0,5,9),true,(98939/250000)⟩⟩,
    ⟨.polynomial 31,[281, 4, 17, 72, 47],⟨areaIndex (3,5,9),true,(352141/1000000)⟩⟩, ⟨.polynomial 73,[0, 257, 18, 66, 8],⟨areaIndex (3,7,9),true,(243551/1000000)⟩⟩,
    ⟨.polynomial 33,[49],⟨areaIndex (4,5,9),true,(62107/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[306, 41, 42, 240, 239, 238, 237],⟨areaIndex (0,2,9),true,(27413/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[35, 302, 59, 241, 240, 239, 238],⟨areaIndex (0,1,9),true,(18747/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[42, 37, 58, 242, 241, 240, 239],⟨areaIndex (0,6,9),true,(234531/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(234531/1000000)⟩, ⟨areaIndex (0,1,9),true,(18747/40000)⟩, ⟨areaIndex (0,2,9),true,(27413/200000)⟩,
    ⟨areaIndex (4,5,9),true,(62107/200000)⟩, ⟨areaIndex (3,7,9),true,(243551/1000000)⟩, ⟨areaIndex (3,5,9),true,(352141/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(98939/250000)⟩, ⟨areaIndex (0,4,9),true,(8291/50000)⟩, ⟨areaIndex (0,3,9),true,(141239/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(70289/500000)⟩, ⟨areaIndex (5,8,9),true,(157661/1000000)⟩, ⟨areaIndex (4,8,9),true,(53841/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 34,[38, 30, 280],⟨areaIndex (0,4,5),true,(106097/250000)⟩⟩, ⟨.polynomial 0,[258, 37, 48],⟨areaIndex (0,4,7),false,(207707/500000)⟩⟩,
    ⟨.polynomial 0,[259, 44, 38],⟨areaIndex (4,1,7),false,(229587/500000)⟩⟩, ⟨.polynomial 35,[10, 297, 14],⟨areaIndex (0,4,8),true,(183251/500000)⟩⟩,
    ⟨.polynomial 1,[304, 40, 33],⟨areaIndex (0,5,1),true,(361659/1000000)⟩⟩, ⟨.polynomial 36,[11, 299, 15],⟨areaIndex (0,5,8),true,(646417/1000000)⟩⟩,
    ⟨.polynomial 53,[260, 42, 38],⟨areaIndex (0,7,8),false,(27713/50000)⟩⟩, ⟨.polynomial 54,[8, 301, 16],⟨areaIndex (0,1,8),true,(702253/1000000)⟩⟩,
    ⟨.polynomial 54,[262, 302, 17],⟨areaIndex (0,1,9),false,(73111/125000)⟩⟩, ⟨.polynomial 38,[9, 303, 24],⟨areaIndex (0,6,8),true,(107529/250000)⟩⟩,
    ⟨.polynomial 55,[261, 35, 19],⟨areaIndex (2,1,9),false,(697139/1000000)⟩⟩, ⟨.polynomial 40,[298, 34, 22],⟨areaIndex (3,4,8),true,(311343/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(311343/1000000)⟩, ⟨areaIndex (2,1,9),false,(697139/1000000)⟩, ⟨areaIndex (0,6,8),true,(107529/250000)⟩,
    ⟨areaIndex (0,1,9),false,(73111/125000)⟩, ⟨areaIndex (0,1,8),true,(702253/1000000)⟩, ⟨areaIndex (0,7,8),false,(27713/50000)⟩,
    ⟨areaIndex (0,5,8),true,(646417/1000000)⟩, ⟨areaIndex (0,5,1),true,(361659/1000000)⟩, ⟨areaIndex (0,4,8),true,(183251/500000)⟩,
    ⟨areaIndex (4,1,7),false,(229587/500000)⟩, ⟨areaIndex (0,4,7),false,(207707/500000)⟩, ⟨areaIndex (0,4,5),true,(106097/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 40,[261, 299, 23],⟨areaIndex (3,8,9),false,(70159/500000)⟩⟩, ⟨.polynomial 40,[262, 300, 36],⟨areaIndex (4,8,9),false,(137339/1000000)⟩⟩,
    ⟨.polynomial 2,[261, 299, 46],⟨areaIndex (3,7,8),false,(283473/500000)⟩⟩, ⟨.polynomial 56,[300, 19, 280],⟨areaIndex (3,1,9),true,(429551/1000000)⟩⟩,
    ⟨.polynomial 74,[20, 39, 278],⟨areaIndex (3,7,8),true,(111803/250000)⟩⟩, ⟨.polynomial 57,[297, 48, 286],⟨areaIndex (4,5,8),true,(15757/50000)⟩⟩,
    ⟨.polynomial 75,[294, 292, 45],⟨areaIndex (4,1,7),true,(288681/1000000)⟩⟩, ⟨.polynomial 43,[295, 50, 38],⟨areaIndex (4,1,8),true,(106537/250000)⟩⟩,
    ⟨.polynomial 4,[329, 12, 328, 46, 280],⟨areaIndex (0,2,8),true,(16423/100000)⟩⟩, ⟨.polynomial 76,[20, 41, 17, 321, 276],⟨areaIndex (0,4,7),true,(26727/100000)⟩⟩,
    ⟨.polynomial 8,[331, 306, 59, 315, 44],⟨areaIndex (2,3,1),true,(102271/500000)⟩⟩, ⟨.polynomial 15,[327, 297, 1, 299, 20],⟨areaIndex (0,4,6),true,(194693/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(194693/1000000)⟩, ⟨areaIndex (2,3,1),true,(102271/500000)⟩, ⟨areaIndex (0,4,7),true,(26727/100000)⟩,
    ⟨areaIndex (0,2,8),true,(16423/100000)⟩, ⟨areaIndex (4,1,8),true,(106537/250000)⟩, ⟨areaIndex (4,1,7),true,(288681/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(15757/50000)⟩, ⟨areaIndex (3,7,8),true,(111803/250000)⟩, ⟨areaIndex (3,1,9),true,(429551/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(283473/500000)⟩, ⟨areaIndex (4,8,9),false,(137339/1000000)⟩, ⟨areaIndex (3,8,9),false,(70159/500000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 81,[300, 38, 4, 298, 21],⟨areaIndex (4,6,8),true,(146339/1000000)⟩⟩, ⟨.polynomial 82,[24, 294, 19, 305, 37],⟨areaIndex (0,5,6),true,(592/3125)⟩⟩,
    ⟨.polynomial 83,[306, 54, 305, 295, 38],⟨areaIndex (5,6,7),true,(53577/500000)⟩⟩, ⟨.polynomial 17,[335, 311, 19, 4, 278],⟨areaIndex (0,3,1),true,(44093/200000)⟩⟩,
    ⟨.polynomial 18,[0, 9, 332, 313, 278],⟨areaIndex (0,1,7),true,(132779/1000000)⟩⟩, ⟨.polynomial 19,[24, 9, 21, 310, 286],⟨areaIndex (5,1,8),true,(134049/500000)⟩⟩,
    ⟨.polynomial 84,[1, 39, 22, 295, 21],⟨areaIndex (1,7,8),true,(5743/40000)⟩⟩, ⟨.polynomial 22,[331, 45, 51, 310, 29],⟨areaIndex (5,7,8),true,(358599/1000000)⟩⟩,
    ⟨.polynomial 23,[11, 316, 24, 325, 283],⟨areaIndex (0,3,8),true,(189863/1000000)⟩⟩, ⟨.polynomial 24,[0, 13, 25, 21, 280],⟨areaIndex (0,4,8),true,(599/1600)⟩⟩,
    ⟨.polynomial 25,[1, 43, 328, 318, 288],⟨areaIndex (3,8,9),true,(111467/1000000)⟩⟩, ⟨.polynomial 26,[1, 3, 55, 17, 290],⟨areaIndex (4,7,8),true,(331571/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(331571/1000000)⟩, ⟨areaIndex (3,8,9),true,(111467/1000000)⟩, ⟨areaIndex (0,4,8),true,(599/1600)⟩,
    ⟨areaIndex (0,3,8),true,(189863/1000000)⟩, ⟨areaIndex (5,7,8),true,(358599/1000000)⟩, ⟨areaIndex (1,7,8),true,(5743/40000)⟩,
    ⟨areaIndex (5,1,8),true,(134049/500000)⟩, ⟨areaIndex (0,1,7),true,(132779/1000000)⟩, ⟨areaIndex (0,3,1),true,(44093/200000)⟩,
    ⟨areaIndex (5,6,7),true,(53577/500000)⟩, ⟨areaIndex (0,5,6),true,(592/3125)⟩, ⟨areaIndex (4,6,8),true,(146339/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 27,[2, 298, 330, 0, 22],⟨areaIndex (0,7,8),true,(95607/200000)⟩⟩, ⟨.polynomial 27,[3, 299, 331, 1, 30],⟨areaIndex (4,8,9),true,(118451/1000000)⟩⟩,
    ⟨.polynomial 65,[30, 307, 28, 8, 293],⟨areaIndex (1,6,8),true,(55171/250000)⟩⟩, ⟨.polynomial 79,[33, 301, 333, 7, 32],⟨areaIndex (5,8,9),true,(21079/125000)⟩⟩,
    ⟨.polynomial 80,[28, 8, 23, 22, 288],⟨areaIndex (4,7,8),true,(83953/250000)⟩⟩, ⟨.polynomial 69,[29, 1, 6, 23, 27],⟨areaIndex (3,5,8),true,(79757/125000)⟩⟩,
    ⟨.polynomial 85,[30, 304, 7, 1, 28],⟨areaIndex (3,7,8),true,(483379/1000000)⟩⟩, ⟨.polynomial 85,[28, 29, 31, 305, 8],⟨areaIndex (4,7,8),false,(17551/40000)⟩⟩,
    ⟨.polynomial 51,[2, 306, 9, 12, 29],⟨areaIndex (5,8,9),true,(2737/15625)⟩⟩, ⟨.polynomial 71,[47, 29, 46, 337, 34],⟨areaIndex (0,3,9),true,(4593/31250)⟩⟩,
    ⟨.polynomial 86,[0, 8, 340, 333, 33],⟨areaIndex (0,4,9),true,(185709/1000000)⟩⟩, ⟨.polynomial 31,[334, 2, 12, 50, 33],⟨areaIndex (3,5,9),true,(92663/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(92663/250000)⟩, ⟨areaIndex (0,4,9),true,(185709/1000000)⟩, ⟨areaIndex (0,3,9),true,(4593/31250)⟩,
    ⟨areaIndex (5,8,9),true,(2737/15625)⟩, ⟨areaIndex (4,7,8),false,(17551/40000)⟩, ⟨areaIndex (3,7,8),true,(483379/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(79757/125000)⟩, ⟨areaIndex (4,7,8),true,(83953/250000)⟩, ⟨areaIndex (5,8,9),true,(21079/125000)⟩,
    ⟨areaIndex (1,6,8),true,(55171/250000)⟩, ⟨areaIndex (4,8,9),true,(118451/1000000)⟩, ⟨areaIndex (0,7,8),true,(95607/200000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 34,[24, 22, 328],⟨areaIndex (0,4,5),true,(477133/1000000)⟩⟩, ⟨.polynomial 0,[306, 20, 30],⟨areaIndex (0,4,7),false,(198503/500000)⟩⟩,
    ⟨.polynomial 35,[3, 344, 12],⟨areaIndex (0,4,8),true,(9929/25000)⟩⟩, ⟨.polynomial 53,[22, 14, 20],⟨areaIndex (0,1,8),true,(754389/1000000)⟩⟩,
    ⟨.polynomial 40,[339, 17, 14],⟨areaIndex (3,4,8),true,(161459/500000)⟩⟩, ⟨.polynomial 40,[302, 340, 15],⟨areaIndex (3,8,9),false,(129549/1000000)⟩⟩,
    ⟨.polynomial 40,[303, 341, 19],⟨areaIndex (4,8,9),false,(136533/1000000)⟩⟩, ⟨.polynomial 41,[7, 20, 10],⟨areaIndex (3,5,8),true,(657287/1000000)⟩⟩,
    ⟨.polynomial 2,[341, 13, 25],⟨areaIndex (3,1,8),true,(359977/500000)⟩⟩, ⟨.polynomial 87,[337, 331, 30],⟨areaIndex (4,5,7),true,(146577/500000)⟩⟩,
    ⟨.polynomial 57,[338, 33, 327],⟨areaIndex (4,5,8),true,(332339/1000000)⟩⟩, ⟨.polynomial 43,[335, 34, 20],⟨areaIndex (4,1,8),true,(460023/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(460023/1000000)⟩, ⟨areaIndex (4,5,8),true,(332339/1000000)⟩, ⟨areaIndex (4,5,7),true,(146577/500000)⟩,
    ⟨areaIndex (3,1,8),true,(359977/500000)⟩, ⟨areaIndex (3,5,8),true,(657287/1000000)⟩, ⟨areaIndex (4,8,9),false,(136533/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(129549/1000000)⟩, ⟨areaIndex (3,4,8),true,(161459/500000)⟩, ⟨areaIndex (0,1,8),true,(754389/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(9929/25000)⟩, ⟨areaIndex (0,4,7),false,(198503/500000)⟩, ⟨areaIndex (0,4,5),true,(477133/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 4,[369, 8, 368, 27, 320],⟨areaIndex (0,2,8),true,(5443/31250)⟩⟩, ⟨.polynomial 76,[12, 24, 10, 361, 316],⟨areaIndex (0,4,7),true,(323803/1000000)⟩⟩,
    ⟨.polynomial 76,[12, 317, 11, 362, 25],⟨areaIndex (0,4,5),false,(602467/1000000)⟩⟩, ⟨.polynomial 14,[1, 4, 12, 5, 0],⟨areaIndex (4,7,8),true,(371873/1000000)⟩⟩,
    ⟨.polynomial 22,[364, 0, 27, 6, 14],⟨areaIndex (5,7,8),true,(440099/1000000)⟩⟩, ⟨.polynomial 23,[4, 8, 13, 358, 316],⟨areaIndex (0,3,8),true,(41419/200000)⟩⟩,
    ⟨.polynomial 24,[0, 6, 14, 13, 313],⟨areaIndex (0,4,8),true,(2647/6250)⟩⟩, ⟨.polynomial 88,[1, 2, 30, 11, 322],⟨areaIndex (3,7,8),true,(247627/500000)⟩⟩,
    ⟨.polynomial 89,[2, 330, 362, 0, 14],⟨areaIndex (0,7,8),true,(252099/500000)⟩⟩, ⟨.polynomial 26,[2, 4, 0, 10, 324],⟨areaIndex (4,7,8),true,(216231/500000)⟩⟩,
    ⟨.polynomial 26,[325, 26, 3, 5, 11],⟨areaIndex (0,7,8),false,(259873/500000)⟩⟩, ⟨.polynomial 27,[4, 333, 365, 1, 16],⟨areaIndex (0,7,8),true,(116611/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116611/200000)⟩, ⟨areaIndex (0,7,8),false,(259873/500000)⟩, ⟨areaIndex (4,7,8),true,(216231/500000)⟩,
    ⟨areaIndex (0,7,8),true,(252099/500000)⟩, ⟨areaIndex (3,7,8),true,(247627/500000)⟩, ⟨areaIndex (0,4,8),true,(2647/6250)⟩,
    ⟨areaIndex (0,3,8),true,(41419/200000)⟩, ⟨areaIndex (5,7,8),true,(440099/1000000)⟩, ⟨areaIndex (4,7,8),true,(371873/1000000)⟩,
    ⟨areaIndex (0,4,5),false,(602467/1000000)⟩, ⟨areaIndex (0,4,7),true,(323803/1000000)⟩, ⟨areaIndex (0,2,8),true,(5443/31250)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,7,8)) (low := (116611/200000)) (high := (259873/500000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmppmmmppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
