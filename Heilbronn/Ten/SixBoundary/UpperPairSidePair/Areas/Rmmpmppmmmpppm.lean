module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmppmmmpppm

/-! Scalar-area row `rmmpmppmmmpppm` of the six-contact IIRR proof. -/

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


namespace rmmpmppmmmpppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩,
    ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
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
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,1,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,1,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨1,0,2,3,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,0,3,7,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,0,2,1,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,3,1,6,7⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (4,7,9,8) [6] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.fan (0,4,7) 6)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.fan (0,4,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (0,5,1) 7)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.fan (0,1,6) 7)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (0,1,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (0,6,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (2,1,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (3,4,8) 9)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,1,9) 7)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,6,8) 9)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,7,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (4,1,8) 6)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨1,0,7,8,9⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨6,0,4,7,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨9,0,2,3,1⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,0,3,4,7⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (0,1,9) 7)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (0,7,8) 9)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (2,1,9) 7)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨0,2,4,1,9⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨7,3,1,8,9⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨9,3,1,7,8⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.fan (0,1,8) 7)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.fan (4,7,8) 6)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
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
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 51, 33],⟨areaIndex (0,4,7),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[7, 40, 23],⟨areaIndex (3,7,8),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 2,[8, 38, 22],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 3,[62, 53, 61, 60, 19],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 3,[63, 54, 62, 61, 21],⟨areaIndex (0,3,1),true,(124191/1000000)⟩⟩, ⟨.polynomial 4,[63, 59, 1, 61, 17],⟨areaIndex (0,2,4),true,(77397/500000)⟩⟩,
    ⟨.polynomial 5,[65, 44, 1, 52, 17],⟨areaIndex (0,3,8),true,(148529/1000000)⟩⟩, ⟨.polynomial 5,[66, 45, 2, 53, 22],⟨areaIndex (2,3,1),true,(137987/1000000)⟩⟩,
    ⟨.polynomial 6,[3, 45, 1, 48, 14],⟨areaIndex (0,3,6),true,(47547/500000)⟩⟩, ⟨.polynomial 7,[1, 51, 55, 52, 15],⟨areaIndex (2,3,4),true,(64389/500000)⟩⟩,
    ⟨.polynomial 8,[4, 53, 66, 0, 20],⟨areaIndex (0,3,4),true,(39743/200000)⟩⟩, ⟨.polynomial 9,[0, 37, 65, 52, 19],⟨areaIndex (0,4,9),true,(26057/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(26057/200000)⟩, ⟨areaIndex (0,3,4),true,(39743/200000)⟩, ⟨areaIndex (2,3,4),true,(64389/500000)⟩,
    ⟨areaIndex (0,3,6),true,(47547/500000)⟩, ⟨areaIndex (2,3,1),true,(137987/1000000)⟩, ⟨areaIndex (0,3,8),true,(148529/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(77397/500000)⟩, ⟨areaIndex (0,3,1),true,(124191/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,7,8),false,(614137/1000000)⟩, ⟨areaIndex (0,4,7),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[68, 46, 66, 47, 26],⟨areaIndex (4,1,8),true,(145029/500000)⟩⟩, ⟨.polynomial 11,[69, 44, 68, 46, 12],⟨areaIndex (4,1,6),true,(115723/1000000)⟩⟩,
    ⟨.polynomial 12,[72, 52, 64, 6, 23],⟨areaIndex (0,3,1),true,(169763/1000000)⟩⟩, ⟨.polynomial 13,[0, 37, 65, 54, 21],⟨areaIndex (0,1,7),true,(20079/200000)⟩⟩,
    ⟨.polynomial 14,[69, 3, 66, 51, 29],⟨areaIndex (5,1,8),true,(44433/250000)⟩⟩, ⟨.polynomial 15,[60, 38, 56, 49, 14],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩,
    ⟨.polynomial 16,[57, 38, 56, 39, 15],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩, ⟨.polynomial 17,[15, 57, 69, 65, 28],⟨areaIndex (0,3,8),true,(175041/1000000)⟩⟩,
    ⟨.polynomial 18,[16, 40, 67, 64, 32],⟨areaIndex (2,8,9),true,(11919/125000)⟩⟩, ⟨.polynomial 19,[1, 8, 71, 63, 27],⟨areaIndex (0,4,8),true,(61089/200000)⟩⟩,
    ⟨.polynomial 20,[2, 42, 69, 60, 34],⟨areaIndex (3,8,9),true,(49373/500000)⟩⟩, ⟨.polynomial 21,[65, 41, 0, 51, 27],⟨areaIndex (3,7,8),true,(172571/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(172571/500000)⟩, ⟨areaIndex (3,8,9),true,(49373/500000)⟩, ⟨areaIndex (0,4,8),true,(61089/200000)⟩,
    ⟨areaIndex (2,8,9),true,(11919/125000)⟩, ⟨areaIndex (0,3,8),true,(175041/1000000)⟩, ⟨areaIndex (1,7,8),true,(14897/125000)⟩,
    ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (5,1,8),true,(44433/250000)⟩, ⟨areaIndex (0,1,7),true,(20079/200000)⟩,
    ⟨areaIndex (0,3,1),true,(169763/1000000)⟩, ⟨areaIndex (4,1,6),true,(115723/1000000)⟩, ⟨areaIndex (4,1,8),true,(145029/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[62, 48, 61, 7, 31],⟨areaIndex (1,6,8),true,(151737/1000000)⟩⟩, ⟨.polynomial 23,[62, 6, 1, 0, 31],⟨areaIndex (6,7,8),true,(107007/1000000)⟩⟩,
    ⟨.polynomial 24,[64, 44, 3, 7, 24],⟨areaIndex (1,8,9),true,(24851/200000)⟩⟩, ⟨.polynomial 25,[15, 45, 74, 54, 31],⟨areaIndex (0,7,9),true,(245571/1000000)⟩⟩,
    ⟨.polynomial 26,[73, 54, 7, 69, 33],⟨areaIndex (2,4,9),true,(113011/1000000)⟩⟩, ⟨.polynomial 27,[0, 47, 8, 56, 33],⟨areaIndex (2,7,9),true,(2993/12500)⟩⟩,
    ⟨.polynomial 28,[71, 49, 7, 59, 34],⟨areaIndex (3,6,9),true,(115047/1000000)⟩⟩, ⟨.polynomial 29,[72, 49, 8, 58, 35],⟨areaIndex (3,7,9),true,(116771/500000)⟩⟩,
    ⟨.polynomial 30,[40],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 31,[37],⟨areaIndex (4,7,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[93, 28, 30, 37, 36, 35, 34],⟨areaIndex (0,2,9),true,(1551/12500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[24, 13, 38, 37, 36, 35],⟨areaIndex (0,4,9),true,(68749/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(68749/500000)⟩, ⟨areaIndex (0,2,9),true,(1551/12500)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩,
    ⟨areaIndex (3,4,7),true,(403/1000)⟩, ⟨areaIndex (3,7,9),true,(116771/500000)⟩, ⟨areaIndex (3,6,9),true,(115047/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(2993/12500)⟩, ⟨areaIndex (2,4,9),true,(113011/1000000)⟩, ⟨areaIndex (0,7,9),true,(245571/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(24851/200000)⟩, ⟨areaIndex (6,7,8),true,(107007/1000000)⟩, ⟨areaIndex (1,6,8),true,(151737/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[21, 92, 86, 39, 38, 37, 36],⟨areaIndex (0,1,9),true,(45571/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[28, 92, 85, 40, 39, 38, 37],⟨areaIndex (0,6,9),true,(72149/500000)⟩⟩,
    ⟨.polynomial 0,[51, 22, 20],⟨areaIndex (0,4,7),false,(71341/125000)⟩⟩, ⟨.polynomial 32,[0, 94, 70],⟨areaIndex (0,6,7),false,(48091/125000)⟩⟩,
    ⟨.polynomial 33,[4, 87, 66],⟨areaIndex (0,4,8),true,(161749/500000)⟩⟩, ⟨.polynomial 34,[93, 25, 66],⟨areaIndex (0,5,1),true,(57279/200000)⟩⟩,
    ⟨.polynomial 35,[26, 91, 65],⟨areaIndex (0,1,6),true,(57279/200000)⟩⟩, ⟨.polynomial 36,[55, 90, 16],⟨areaIndex (0,1,9),false,(601211/1000000)⟩⟩,
    ⟨.polynomial 37,[6, 91, 63],⟨areaIndex (0,6,8),true,(165149/500000)⟩⟩, ⟨.polynomial 38,[54, 24, 18],⟨areaIndex (2,1,9),false,(724679/1000000)⟩⟩,
    ⟨.polynomial 39,[54, 87, 23],⟨areaIndex (4,8,9),false,(74627/500000)⟩⟩, ⟨.polynomial 1,[53, 86, 28],⟨areaIndex (3,7,8),false,(587961/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(587961/1000000)⟩, ⟨areaIndex (4,8,9),false,(74627/500000)⟩, ⟨areaIndex (2,1,9),false,(724679/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(165149/500000)⟩, ⟨areaIndex (0,1,9),false,(601211/1000000)⟩, ⟨areaIndex (0,1,6),true,(57279/200000)⟩,
    ⟨areaIndex (0,5,1),true,(57279/200000)⟩, ⟨areaIndex (0,4,8),true,(161749/500000)⟩, ⟨areaIndex (0,6,7),false,(48091/125000)⟩,
    ⟨areaIndex (0,4,7),false,(71341/125000)⟩, ⟨areaIndex (0,6,9),true,(72149/500000)⟩, ⟨areaIndex (0,1,9),true,(45571/100000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 2,[54, 25, 21],⟨areaIndex (3,1,9),false,(36071/62500)⟩⟩, ⟨.polynomial 40,[88, 17, 70],⟨areaIndex (3,1,9),true,(209771/500000)⟩⟩,
    ⟨.polynomial 40,[1, 89, 71],⟨areaIndex (3,7,9),false,(12223/31250)⟩⟩, ⟨.polynomial 41,[20, 28, 70],⟨areaIndex (3,6,8),true,(306793/1000000)⟩⟩,
    ⟨.polynomial 42,[20, 29, 70],⟨areaIndex (3,7,8),true,(53161/125000)⟩⟩, ⟨.polynomial 43,[39, 83, 28],⟨areaIndex (4,1,8),true,(18023/50000)⟩⟩,
    ⟨.polynomial 3,[113, 104, 112, 34, 70],⟨areaIndex (0,2,8),true,(160303/1000000)⟩⟩, ⟨.polynomial 4,[113, 14, 0, 111, 67],⟨areaIndex (0,2,4),true,(172683/1000000)⟩⟩,
    ⟨.polynomial 44,[41, 11, 36, 13, 68],⟨areaIndex (0,3,6),true,(64879/500000)⟩⟩, ⟨.polynomial 5,[116, 95, 42, 103, 72],⟨areaIndex (2,3,1),true,(145673/1000000)⟩⟩,
    ⟨.polynomial 11,[114, 89, 113, 40, 19],⟨areaIndex (4,1,6),true,(17137/125000)⟩⟩, ⟨.polynomial 12,[117, 97, 109, 1, 68],⟨areaIndex (0,3,1),true,(43853/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(43853/250000)⟩, ⟨areaIndex (4,1,6),true,(17137/125000)⟩, ⟨areaIndex (2,3,1),true,(145673/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(64879/500000)⟩, ⟨areaIndex (0,2,4),true,(172683/1000000)⟩, ⟨areaIndex (0,2,8),true,(160303/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(18023/50000)⟩, ⟨areaIndex (3,7,8),true,(53161/125000)⟩, ⟨areaIndex (3,6,8),true,(306793/1000000)⟩,
    ⟨areaIndex (3,7,9),false,(12223/31250)⟩, ⟨areaIndex (3,1,9),true,(209771/500000)⟩, ⟨areaIndex (3,1,9),false,(36071/62500)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 13,[0, 41, 110, 99, 66],⟨areaIndex (0,1,7),true,(10679/100000)⟩⟩, ⟨.polynomial 14,[19, 7, 111, 96, 74],⟨areaIndex (5,1,8),true,(51247/250000)⟩⟩,
    ⟨.polynomial 45,[1, 35, 112, 83, 18],⟨areaIndex (1,7,8),true,(8089/62500)⟩⟩, ⟨.polynomial 46,[5, 0, 107, 102, 69],⟨areaIndex (2,1,7),true,(52113/500000)⟩⟩,
    ⟨.polynomial 16,[103, 37, 102, 85, 15],⟨areaIndex (1,7,8),true,(65927/500000)⟩⟩, ⟨.polynomial 47,[120, 39, 20, 96, 25],⟨areaIndex (4,6,8),true,(105709/1000000)⟩⟩,
    ⟨.polynomial 48,[33, 87, 105, 32, 15],⟨areaIndex (4,1,7),true,(41431/250000)⟩⟩, ⟨.polynomial 17,[12, 105, 117, 113, 76],⟨areaIndex (0,3,8),true,(46541/250000)⟩⟩,
    ⟨.polynomial 18,[13, 41, 115, 112, 80],⟨areaIndex (2,8,9),true,(103193/1000000)⟩⟩, ⟨.polynomial 20,[1, 42, 116, 107, 81],⟨areaIndex (3,8,9),true,(107119/1000000)⟩⟩,
    ⟨.polynomial 20,[82, 75, 117, 108, 43],⟨areaIndex (0,3,8),false,(501551/1000000)⟩⟩, ⟨.polynomial 22,[109, 95, 19, 9, 78],⟨areaIndex (1,6,8),true,(169421/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(169421/1000000)⟩, ⟨areaIndex (0,3,8),false,(501551/1000000)⟩, ⟨areaIndex (3,8,9),true,(107119/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(103193/1000000)⟩, ⟨areaIndex (0,3,8),true,(46541/250000)⟩, ⟨areaIndex (4,1,7),true,(41431/250000)⟩,
    ⟨areaIndex (4,6,8),true,(105709/1000000)⟩, ⟨areaIndex (1,7,8),true,(65927/500000)⟩, ⟨areaIndex (2,1,7),true,(52113/500000)⟩,
    ⟨areaIndex (1,7,8),true,(8089/62500)⟩, ⟨areaIndex (5,1,8),true,(51247/250000)⟩, ⟨areaIndex (0,1,7),true,(10679/100000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 23,[20, 7, 19, 0, 78],⟨areaIndex (6,7,8),true,(70303/500000)⟩⟩, ⟨.polynomial 24,[111, 91, 3, 8, 25],⟨areaIndex (1,8,9),true,(66897/500000)⟩⟩,
    ⟨.polynomial 49,[39, 24, 37, 119, 28],⟨areaIndex (0,3,9),true,(32579/250000)⟩⟩, ⟨.polynomial 50,[0, 41, 47, 116, 24],⟨areaIndex (0,4,9),true,(78171/500000)⟩⟩,
    ⟨.polynomial 25,[0, 94, 123, 42, 29],⟨areaIndex (0,7,9),true,(280607/1000000)⟩⟩, ⟨.polynomial 51,[122, 43, 47, 118, 26],⟨areaIndex (2,4,9),true,(25367/200000)⟩⟩,
    ⟨.polynomial 27,[0, 96, 9, 44, 31],⟨areaIndex (2,7,9),true,(282299/1000000)⟩⟩, ⟨.polynomial 28,[120, 98, 9, 108, 32],⟨areaIndex (3,6,9),true,(124693/1000000)⟩⟩,
    ⟨.polynomial 29,[121, 98, 10, 46, 33],⟨areaIndex (3,7,9),true,(5379/20000)⟩⟩, ⟨.polynomial 31,[34],⟨areaIndex (4,7,9),true,(149873/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[141, 26, 27, 85, 84, 83, 82],⟨areaIndex (0,2,9),true,(133087/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[26, 138, 38, 86, 85, 84, 83],⟨areaIndex (0,6,9),true,(83871/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(83871/500000)⟩, ⟨areaIndex (0,2,9),true,(133087/1000000)⟩, ⟨areaIndex (4,7,9),true,(149873/500000)⟩,
    ⟨areaIndex (3,7,9),true,(5379/20000)⟩, ⟨areaIndex (3,6,9),true,(124693/1000000)⟩, ⟨areaIndex (2,7,9),true,(282299/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(25367/200000)⟩, ⟨areaIndex (0,7,9),true,(280607/1000000)⟩, ⟨areaIndex (0,4,9),true,(78171/500000)⟩,
    ⟨areaIndex (0,3,9),true,(32579/250000)⟩, ⟨areaIndex (1,8,9),true,(66897/500000)⟩, ⟨areaIndex (6,7,8),true,(70303/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 0,[97, 23, 17],⟨areaIndex (0,4,7),false,(17061/31250)⟩⟩, ⟨.polynomial 32,[0, 140, 116],⟨areaIndex (0,6,7),false,(22497/62500)⟩⟩,
    ⟨.polynomial 34,[138, 25, 111],⟨areaIndex (0,5,1),true,(29279/100000)⟩⟩, ⟨.polynomial 36,[99, 134, 13],⟨areaIndex (0,1,9),false,(73959/125000)⟩⟩,
    ⟨.polynomial 52,[27, 11, 109],⟨areaIndex (0,1,9),true,(480397/1000000)⟩⟩, ⟨.polynomial 52,[1, 28, 110],⟨areaIndex (0,7,9),false,(195941/500000)⟩⟩,
    ⟨.polynomial 37,[6, 137, 109],⟨areaIndex (0,6,8),true,(176871/500000)⟩⟩, ⟨.polynomial 53,[14, 138, 109],⟨areaIndex (0,7,8),true,(466607/1000000)⟩⟩,
    ⟨.polynomial 38,[101, 23, 18],⟨areaIndex (2,1,9),false,(707299/1000000)⟩⟩, ⟨.polynomial 54,[29, 14, 114],⟨areaIndex (2,1,9),true,(19181/40000)⟩⟩,
    ⟨.polynomial 39,[102, 135, 24],⟨areaIndex (4,8,9),false,(140881/1000000)⟩⟩, ⟨.polynomial 1,[101, 134, 30],⟨areaIndex (3,7,8),false,(575283/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(575283/1000000)⟩, ⟨areaIndex (4,8,9),false,(140881/1000000)⟩, ⟨areaIndex (2,1,9),true,(19181/40000)⟩,
    ⟨areaIndex (2,1,9),false,(707299/1000000)⟩, ⟨areaIndex (0,7,8),true,(466607/1000000)⟩, ⟨areaIndex (0,6,8),true,(176871/500000)⟩,
    ⟨areaIndex (0,7,9),false,(195941/500000)⟩, ⟨areaIndex (0,1,9),true,(480397/1000000)⟩, ⟨areaIndex (0,1,9),false,(73959/125000)⟩,
    ⟨areaIndex (0,5,1),true,(29279/100000)⟩, ⟨areaIndex (0,6,7),false,(22497/62500)⟩, ⟨areaIndex (0,4,7),false,(17061/31250)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 2,[102, 26, 22],⟨areaIndex (3,1,9),false,(69903/125000)⟩⟩, ⟨.polynomial 40,[136, 16, 118],⟨areaIndex (3,1,9),true,(9099/20000)⟩⟩,
    ⟨.polynomial 40,[1, 137, 119],⟨areaIndex (3,7,9),false,(46653/125000)⟩⟩, ⟨.polynomial 41,[19, 29, 118],⟨areaIndex (3,6,8),true,(81203/250000)⟩⟩,
    ⟨.polynomial 42,[19, 30, 118],⟨areaIndex (3,7,8),true,(469069/1000000)⟩⟩, ⟨.polynomial 43,[42, 35, 29],⟨areaIndex (4,1,8),true,(206113/500000)⟩⟩,
    ⟨.polynomial 3,[161, 152, 160, 34, 118],⟨areaIndex (0,2,8),true,(81177/500000)⟩⟩, ⟨.polynomial 55,[161, 27, 20, 159, 15],⟨areaIndex (0,2,4),true,(90339/500000)⟩⟩,
    ⟨.polynomial 5,[163, 142, 44, 150, 33],⟨areaIndex (2,3,1),true,(16121/100000)⟩⟩, ⟨.polynomial 12,[163, 143, 155, 0, 114],⟨areaIndex (0,3,1),true,(18683/100000)⟩⟩,
    ⟨.polynomial 13,[0, 41, 156, 145, 112],⟨areaIndex (0,1,7),true,(111451/1000000)⟩⟩, ⟨.polynomial 14,[20, 5, 157, 142, 120],⟨areaIndex (5,1,8),true,(226323/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(226323/1000000)⟩, ⟨areaIndex (0,1,7),true,(111451/1000000)⟩, ⟨areaIndex (0,3,1),true,(18683/100000)⟩,
    ⟨areaIndex (2,3,1),true,(16121/100000)⟩, ⟨areaIndex (0,2,4),true,(90339/500000)⟩, ⟨areaIndex (0,2,8),true,(81177/500000)⟩,
    ⟨areaIndex (4,1,8),true,(206113/500000)⟩, ⟨areaIndex (3,7,8),true,(469069/1000000)⟩, ⟨areaIndex (3,6,8),true,(81203/250000)⟩,
    ⟨areaIndex (3,7,9),false,(46653/125000)⟩, ⟨areaIndex (3,1,9),true,(9099/20000)⟩, ⟨areaIndex (3,1,9),false,(69903/125000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 47,[163, 35, 17, 139, 22],⟨areaIndex (4,6,8),true,(127723/1000000)⟩⟩, ⟨.polynomial 56,[148, 127, 8, 130, 10],⟨areaIndex (1,7,8),true,(17507/125000)⟩⟩,
    ⟨.polynomial 17,[7, 148, 160, 156, 119],⟨areaIndex (0,3,8),true,(187671/1000000)⟩⟩, ⟨.polynomial 20,[0, 37, 158, 149, 123],⟨areaIndex (3,8,9),true,(21907/200000)⟩⟩,
    ⟨.polynomial 22,[150, 136, 12, 4, 119],⟨areaIndex (1,6,8),true,(91773/500000)⟩⟩, ⟨.polynomial 23,[13, 3, 12, 0, 119],⟨areaIndex (6,7,8),true,(20557/125000)⟩⟩,
    ⟨.polynomial 24,[152, 132, 2, 4, 18],⟨areaIndex (1,8,9),true,(69429/500000)⟩⟩, ⟨.polynomial 49,[32, 17, 26, 160, 22],⟨areaIndex (0,3,9),true,(148769/1000000)⟩⟩,
    ⟨.polynomial 57,[33, 1, 163, 22, 28],⟨areaIndex (2,8,9),true,(53303/500000)⟩⟩, ⟨.polynomial 50,[1, 35, 40, 158, 18],⟨areaIndex (0,4,9),true,(189401/1000000)⟩⟩,
    ⟨.polynomial 25,[0, 136, 165, 36, 23],⟨areaIndex (0,7,9),true,(322901/1000000)⟩⟩, ⟨.polynomial 25,[1, 137, 166, 37, 29],⟨areaIndex (4,8,9),true,(58041/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(58041/500000)⟩, ⟨areaIndex (0,7,9),true,(322901/1000000)⟩, ⟨areaIndex (0,4,9),true,(189401/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(53303/500000)⟩, ⟨areaIndex (0,3,9),true,(148769/1000000)⟩, ⟨areaIndex (1,8,9),true,(69429/500000)⟩,
    ⟨areaIndex (6,7,8),true,(20557/125000)⟩, ⟨areaIndex (1,6,8),true,(91773/500000)⟩, ⟨areaIndex (3,8,9),true,(21907/200000)⟩,
    ⟨areaIndex (0,3,8),true,(187671/1000000)⟩, ⟨areaIndex (1,7,8),true,(17507/125000)⟩, ⟨areaIndex (4,6,8),true,(127723/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 29,[161, 138, 8, 38, 25],⟨areaIndex (3,7,9),true,(73611/250000)⟩⟩, ⟨.polynomial 58,[23, 139, 9, 142, 22],⟨areaIndex (1,8,9),true,(70329/500000)⟩⟩,
    ⟨.polynomial 31,[27],⟨areaIndex (4,7,9),true,(308119/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[182, 19, 20, 126, 125, 124, 123],⟨areaIndex (0,2,9),true,(67913/500000)⟩⟩,
    ⟨.polynomial 59,[17, 32, 14],⟨areaIndex (0,1,8),true,(359057/500000)⟩⟩, ⟨.polynomial 59,[137, 18, 15],⟨areaIndex (0,7,8),false,(566959/1000000)⟩⟩,
    ⟨.polynomial 36,[138, 173, 4],⟨areaIndex (0,1,9),false,(73101/125000)⟩⟩, ⟨.polynomial 52,[20, 8, 148],⟨areaIndex (0,1,9),true,(65919/125000)⟩⟩,
    ⟨.polynomial 52,[1, 21, 149],⟨areaIndex (0,7,9),false,(380357/1000000)⟩⟩, ⟨.polynomial 53,[10, 176, 147],⟨areaIndex (0,7,8),true,(508901/1000000)⟩⟩,
    ⟨.polynomial 38,[139, 13, 8],⟨areaIndex (2,1,9),false,(348511/500000)⟩⟩, ⟨.polynomial 39,[172, 19, 11],⟨areaIndex (3,4,8),true,(318617/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(318617/1000000)⟩, ⟨areaIndex (2,1,9),false,(348511/500000)⟩, ⟨areaIndex (0,7,8),true,(508901/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(380357/1000000)⟩, ⟨areaIndex (0,1,9),true,(65919/125000)⟩, ⟨areaIndex (0,1,9),false,(73101/125000)⟩,
    ⟨areaIndex (0,7,8),false,(566959/1000000)⟩, ⟨areaIndex (0,1,8),true,(359057/500000)⟩, ⟨areaIndex (0,2,9),true,(67913/500000)⟩,
    ⟨areaIndex (4,7,9),true,(308119/1000000)⟩, ⟨areaIndex (1,8,9),true,(70329/500000)⟩, ⟨areaIndex (3,7,9),true,(73611/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 39,[140, 173, 20],⟨areaIndex (4,8,9),false,(27693/200000)⟩⟩, ⟨.polynomial 1,[139, 172, 23],⟨areaIndex (3,7,8),false,(567081/1000000)⟩⟩,
    ⟨.polynomial 2,[36, 22, 12],⟨areaIndex (3,1,8),true,(705143/1000000)⟩⟩, ⟨.polynomial 40,[174, 14, 156],⟨areaIndex (3,1,9),true,(120111/250000)⟩⟩,
    ⟨.polynomial 60,[167, 27, 22],⟨areaIndex (4,7,8),true,(385179/1000000)⟩⟩, ⟨.polynomial 3,[196, 12, 195, 26, 153],⟨areaIndex (0,2,8),true,(4177/25000)⟩⟩,
    ⟨.polynomial 17,[0, 3, 13, 184, 147],⟨areaIndex (0,3,8),true,(195491/1000000)⟩⟩, ⟨.polynomial 61,[0, 2, 9, 7, 5],⟨areaIndex (0,4,8),true,(418711/1000000)⟩⟩,
    ⟨.polynomial 62,[0, 158, 187, 3, 14],⟨areaIndex (4,8,9),true,(16483/125000)⟩⟩, ⟨.polynomial 62,[15, 8, 188, 4, 159],⟨areaIndex (0,4,8),false,(9179/20000)⟩⟩,
    ⟨.polynomial 21,[8, 9, 10, 160, 5],⟨areaIndex (3,8,9),false,(126927/1000000)⟩⟩, ⟨.polynomial 49,[19, 7, 15, 188, 12],⟨areaIndex (0,3,9),true,(10249/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(10249/62500)⟩, ⟨areaIndex (3,8,9),false,(126927/1000000)⟩, ⟨areaIndex (0,4,8),false,(9179/20000)⟩,
    ⟨areaIndex (4,8,9),true,(16483/125000)⟩, ⟨areaIndex (0,4,8),true,(418711/1000000)⟩, ⟨areaIndex (0,3,8),true,(195491/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(4177/25000)⟩, ⟨areaIndex (4,7,8),true,(385179/1000000)⟩, ⟨areaIndex (3,1,9),true,(120111/250000)⟩,
    ⟨areaIndex (3,1,8),true,(705143/1000000)⟩, ⟨areaIndex (3,7,8),false,(567081/1000000)⟩, ⟨areaIndex (4,8,9),false,(27693/200000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 63,[0, 3, 191, 185, 1],⟨areaIndex (0,4,9),true,(238503/1000000)⟩⟩, ⟨.polynomial 25,[0, 163, 192, 22, 16],⟨areaIndex (4,8,9),true,(33413/250000)⟩⟩,
    ⟨.polynomial 33,[1, 193, 0],⟨areaIndex (0,4,8),true,(93031/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93031/200000)⟩, ⟨areaIndex (4,8,9),true,(33413/250000)⟩, ⟨areaIndex (0,4,9),true,(238503/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,4,8)) (low := (93031/200000)) (high := (9179/20000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmppmmmpppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
