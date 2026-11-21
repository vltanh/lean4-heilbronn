module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmmmmmpmm

/-! Scalar-area row `rmmppmmmmmmpmm` of the six-contact IIRR proof. -/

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


namespace rmmppmmmmmmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,8),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
    ⟨areaIndex (3,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(347/500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,3,6) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,4,5) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,4,1) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (2,6,8) 7)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (3,5,8) 9)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.fan (3,1,8) 9)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,5,6⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,2,3,5,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,2,4,1⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨5,2,3,4,6⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨5,2,1,6,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨6,2,3,4,7⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨6,2,3,5,7⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,2,4,5,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨8,2,5,1,6⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.quad (0,9,8,4) [7] true)

def clause38 : Clause := [(rel38.index facts true).getD []]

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

def terms40 : SignedPoly := [(-5,[(6,8,3)]), (-3,[(6,8,4)]), (11,[(6,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply signed_clause hs terms40 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).1
  change min (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + min (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + min (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) ≤ 11*sarea (W 6) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel41 : Relation := (.fan (0,4,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (0,5,8) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (0,1,8) 7)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,4,6) 7)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (2,5,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (2,1,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (2,7,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (3,4,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (3,5,6) 7)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (3,7,8) 9)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.fan (4,5,7) 6)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.fan (4,5,8) 6)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.fan (4,1,8) 6)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨2,5,1,6,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨2,1,6,7,8⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨5,3,4,8,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨6,2,3,7,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨6,2,4,1,8⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨8,3,4,1,7⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨9,2,5,7,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨9,4,5,7,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def terms71 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply signed_clause hs terms71 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel72 : Relation := (.fan (2,4,8) 9)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (2,1,9) 7)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (3,5,8) 7)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (3,1,9) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨2,3,4,6,8⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨7,2,5,1,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨7,2,1,8,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨9,2,1,7,8⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨9,3,1,7,8⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨9,5,1,7,8⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.fan (2,5,8) 7)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.fan (2,5,9) 7)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,2,5,1,7⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨8,2,1,7,9⟩)

def clause88 : Clause := [(rel88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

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
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [7] true (by decide +kernel),
    clause39_holds p hs,
    clause40_holds p hs,
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    clause71_holds p hs,
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[18, 57, 44],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[18, 58, 33],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[16, 49, 36],⟨areaIndex (2,3,7),false,(278657/1000000)⟩⟩, ⟨.polynomial 3,[16, 55, 33],⟨areaIndex (2,5,6),false,(5243/10000)⟩⟩,
    ⟨.polynomial 4,[16, 56, 31],⟨areaIndex (2,1,6),false,(154589/250000)⟩⟩, ⟨.polynomial 5,[14, 52, 50],⟨areaIndex (6,7,8),false,(219571/500000)⟩⟩,
    ⟨.polynomial 6,[12, 38, 28],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 7,[12, 39, 27],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 8,[81, 57, 80, 58, 18],⟨areaIndex (0,2,5),true,(23957/250000)⟩⟩, ⟨.polynomial 9,[83, 45, 80, 65, 26],⟨areaIndex (2,3,5),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 10,[84, 45, 80, 66, 27],⟨areaIndex (2,3,1),true,(132727/1000000)⟩⟩, ⟨.polynomial 11,[1, 51, 66, 54, 4],⟨areaIndex (2,3,4),true,(135803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(135803/1000000)⟩, ⟨areaIndex (2,3,1),true,(132727/1000000)⟩, ⟨areaIndex (2,3,5),true,(132727/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(23957/250000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩,
    ⟨areaIndex (6,7,8),false,(219571/500000)⟩, ⟨areaIndex (2,1,6),false,(154589/250000)⟩, ⟨areaIndex (2,5,6),false,(5243/10000)⟩,
    ⟨areaIndex (2,3,7),false,(278657/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[55, 44, 52, 48, 19],⟨areaIndex (3,5,9),true,(75709/200000)⟩⟩, ⟨.polynomial 13,[55, 45, 53, 48, 20],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩,
    ⟨.polynomial 14,[53, 47, 51, 49, 20],⟨areaIndex (3,1,7),true,(60153/500000)⟩⟩, ⟨.polynomial 15,[3, 45, 67, 58, 28],⟨areaIndex (3,4,6),true,(230119/1000000)⟩⟩,
    ⟨.polynomial 16,[4, 44, 70, 56, 24],⟨areaIndex (2,4,9),true,(58777/500000)⟩⟩, ⟨.polynomial 17,[8, 60, 86, 7, 30],⟨areaIndex (0,3,5),true,(57757/500000)⟩⟩,
    ⟨.polynomial 18,[9, 49, 83, 72, 34],⟨areaIndex (2,5,1),true,(97033/1000000)⟩⟩, ⟨.polynomial 19,[1, 50, 84, 62, 35],⟨areaIndex (3,5,1),true,(99451/1000000)⟩⟩,
    ⟨.polynomial 20,[10, 50, 74, 58, 28],⟨areaIndex (2,5,6),true,(11819/50000)⟩⟩, ⟨.polynomial 21,[2, 45, 70, 47, 17],⟨areaIndex (5,1,8),true,(17539/125000)⟩⟩,
    ⟨.polynomial 22,[7, 42, 57, 43, 14],⟨areaIndex (1,7,8),true,(123311/1000000)⟩⟩, ⟨.polynomial 23,[75, 57, 70, 7, 37],⟨areaIndex (4,6,7),true,(101899/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(101899/1000000)⟩, ⟨areaIndex (1,7,8),true,(123311/1000000)⟩, ⟨areaIndex (5,1,8),true,(17539/125000)⟩,
    ⟨areaIndex (2,5,6),true,(11819/50000)⟩, ⟨areaIndex (3,5,1),true,(99451/1000000)⟩, ⟨areaIndex (2,5,1),true,(97033/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(57757/500000)⟩, ⟨areaIndex (2,4,9),true,(58777/500000)⟩, ⟨areaIndex (3,4,6),true,(230119/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(60153/500000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩, ⟨areaIndex (3,5,9),true,(75709/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[3, 58, 71, 62, 38],⟨areaIndex (5,6,7),true,(6447/62500)⟩⟩, ⟨.polynomial 25,[77, 49, 71, 55, 21],⟨areaIndex (4,6,8),true,(17259/100000)⟩⟩,
    ⟨.polynomial 26,[73, 59, 71, 60, 20],⟨areaIndex (2,3,7),true,(118171/1000000)⟩⟩, ⟨.polynomial 27,[87, 71, 84, 73, 45],⟨areaIndex (6,8,9),true,(153543/1000000)⟩⟩,
    ⟨.polynomial 28,[95, 60, 85, 69, 32],⟨areaIndex (0,3,8),true,(837/2500)⟩⟩, ⟨.polynomial 29,[0, 7, 91, 65, 34],⟨areaIndex (0,5,8),true,(300701/1000000)⟩⟩,
    ⟨.polynomial 30,[0, 62, 87, 66, 47],⟨areaIndex (5,8,9),true,(33551/200000)⟩⟩, ⟨.polynomial 31,[79, 55, 77, 9, 42],⟨areaIndex (1,6,8),true,(45163/250000)⟩⟩,
    ⟨.polynomial 32,[73, 1, 64, 61, 38],⟨areaIndex (4,8,9),true,(96723/1000000)⟩⟩, ⟨.polynomial 32,[39, 37, 65, 62, 74],⟨areaIndex (5,8,9),false,(162431/500000)⟩⟩,
    ⟨.polynomial 33,[70, 11, 67, 12, 39],⟨areaIndex (5,7,8),true,(155879/1000000)⟩⟩, ⟨.polynomial 34,[101, 79, 92, 18, 39],⟨areaIndex (0,2,9),true,(59483/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59483/250000)⟩, ⟨areaIndex (5,7,8),true,(155879/1000000)⟩, ⟨areaIndex (5,8,9),false,(162431/500000)⟩,
    ⟨areaIndex (4,8,9),true,(96723/1000000)⟩, ⟨areaIndex (1,6,8),true,(45163/250000)⟩, ⟨areaIndex (5,8,9),true,(33551/200000)⟩,
    ⟨areaIndex (0,5,8),true,(300701/1000000)⟩, ⟨areaIndex (0,3,8),true,(837/2500)⟩, ⟨areaIndex (6,8,9),true,(153543/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(118171/1000000)⟩, ⟨areaIndex (4,6,8),true,(17259/100000)⟩, ⟨areaIndex (5,6,7),true,(6447/62500)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[34, 40, 93, 76, 68],⟨areaIndex (0,4,9),false,(516067/1000000)⟩⟩, ⟨.polynomial 36,[98, 69, 94, 23, 35],⟨areaIndex (1,8,9),true,(167337/1000000)⟩⟩,
    ⟨.polynomial 37,[25, 57, 70, 61, 4],⟨areaIndex (3,7,9),true,(134991/1000000)⟩⟩, ⟨.polynomial 38,[43],⟨areaIndex (0,4,9),true,(147/500)⟩⟩,
    ⟨.polynomial 39,[0, 97],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[31, 95, 90, 44, 43, 42, 41],⟨areaIndex (2,5,9),true,(3511/8000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[31, 95, 90, 45, 44, 43, 42],⟨areaIndex (2,1,9),true,(3511/8000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[16, 94, 88, 46, 45, 44, 43],⟨areaIndex (2,7,9),true,(2353/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[50, 73, 47, 46, 45, 44],⟨areaIndex (5,8,9),false,(66449/250000)⟩⟩, ⟨.polynomial 40,[19, 17],⟨areaIndex (3,6,8),true,(110337/250000)⟩⟩,
    ⟨.polynomial 0,[10, 103, 90],⟨areaIndex (0,2,8),true,(105983/250000)⟩⟩, ⟨.polynomial 1,[6, 104, 79],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(2091/5000)⟩, ⟨areaIndex (0,2,8),true,(105983/250000)⟩, ⟨areaIndex (3,6,8),true,(110337/250000)⟩,
    ⟨areaIndex (5,8,9),false,(66449/250000)⟩, ⟨areaIndex (2,7,9),true,(2353/15625)⟩, ⟨areaIndex (2,1,9),true,(3511/8000)⟩,
    ⟨areaIndex (2,5,9),true,(3511/8000)⟩, ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,9),true,(147/500)⟩,
    ⟨areaIndex (3,7,9),true,(134991/1000000)⟩, ⟨areaIndex (1,8,9),true,(167337/1000000)⟩, ⟨areaIndex (0,4,9),false,(516067/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 41,[11, 116, 106],⟨areaIndex (4,7,9),false,(330067/1000000)⟩⟩, ⟨.polynomial 42,[113, 108, 14],⟨areaIndex (0,5,8),true,(341879/1000000)⟩⟩,
    ⟨.polynomial 43,[113, 109, 27],⟨areaIndex (0,1,8),true,(309311/1000000)⟩⟩, ⟨.polynomial 44,[102, 98, 27],⟨areaIndex (2,4,6),true,(287899/1000000)⟩⟩,
    ⟨.polynomial 45,[10, 96, 21],⟨areaIndex (2,5,8),true,(69963/100000)⟩⟩, ⟨.polynomial 46,[10, 97, 15],⟨areaIndex (2,1,8),true,(174803/250000)⟩⟩,
    ⟨.polynomial 47,[10, 98, 73],⟨areaIndex (2,7,8),true,(21037/62500)⟩⟩, ⟨.polynomial 48,[95, 87, 22],⟨areaIndex (3,4,8),true,(282723/1000000)⟩⟩,
    ⟨.polynomial 49,[93, 90, 31],⟨areaIndex (3,5,6),true,(4518/15625)⟩⟩, ⟨.polynomial 6,[63, 89, 26],⟨areaIndex (3,5,9),false,(491397/1000000)⟩⟩,
    ⟨.polynomial 7,[63, 90, 20],⟨areaIndex (3,1,9),false,(2699/5000)⟩⟩, ⟨.polynomial 50,[20, 91, 78],⟨areaIndex (3,7,8),true,(320991/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(320991/1000000)⟩, ⟨areaIndex (3,1,9),false,(2699/5000)⟩, ⟨areaIndex (3,5,9),false,(491397/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(4518/15625)⟩, ⟨areaIndex (3,4,8),true,(282723/1000000)⟩, ⟨areaIndex (2,7,8),true,(21037/62500)⟩,
    ⟨areaIndex (2,1,8),true,(174803/250000)⟩, ⟨areaIndex (2,5,8),true,(69963/100000)⟩, ⟨areaIndex (2,4,6),true,(287899/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(309311/1000000)⟩, ⟨areaIndex (0,5,8),true,(341879/1000000)⟩, ⟨areaIndex (4,7,9),false,(330067/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 51,[90, 36, 35],⟨areaIndex (4,5,7),true,(298051/1000000)⟩⟩, ⟨.polynomial 52,[91, 35, 85],⟨areaIndex (4,5,8),true,(35859/100000)⟩⟩,
    ⟨.polynomial 53,[89, 36, 30],⟨areaIndex (4,1,8),true,(223121/500000)⟩⟩, ⟨.polynomial 54,[137, 13, 54, 15, 81],⟨areaIndex (0,3,5),true,(2439/20000)⟩⟩,
    ⟨.polynomial 55,[138, 125, 137, 23, 63],⟨areaIndex (0,3,1),true,(11787/100000)⟩⟩, ⟨.polynomial 8,[138, 12, 18, 46, 75],⟨areaIndex (0,2,5),true,(112467/1000000)⟩⟩,
    ⟨.polynomial 56,[47, 112, 45, 12, 77],⟨areaIndex (2,1,6),true,(129767/500000)⟩⟩, ⟨.polynomial 57,[0, 12, 13, 114, 76],⟨areaIndex (2,1,7),true,(187863/1000000)⟩⟩,
    ⟨.polynomial 9,[142, 104, 4, 124, 85],⟨areaIndex (2,3,5),true,(137609/1000000)⟩⟩, ⟨.polynomial 58,[4, 105, 21, 49, 74],⟨areaIndex (0,3,5),true,(154213/1000000)⟩⟩,
    ⟨.polynomial 11,[1, 110, 125, 113, 12],⟨areaIndex (2,3,4),true,(157387/1000000)⟩⟩, ⟨.polynomial 14,[51, 11, 108, 106, 77],⟨areaIndex (3,1,7),true,(128251/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,1,7),true,(128251/1000000)⟩, ⟨areaIndex (2,3,4),true,(157387/1000000)⟩, ⟨areaIndex (0,3,5),true,(154213/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(137609/1000000)⟩, ⟨areaIndex (2,1,7),true,(187863/1000000)⟩, ⟨areaIndex (2,1,6),true,(129767/500000)⟩,
    ⟨areaIndex (0,2,5),true,(112467/1000000)⟩, ⟨areaIndex (0,3,1),true,(11787/100000)⟩, ⟨areaIndex (0,3,5),true,(2439/20000)⟩,
    ⟨areaIndex (4,1,8),true,(223121/500000)⟩, ⟨areaIndex (4,5,8),true,(35859/100000)⟩, ⟨areaIndex (4,5,7),true,(298051/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 15,[1, 102, 20, 115, 85],⟨areaIndex (3,4,6),true,(239249/1000000)⟩⟩, ⟨.polynomial 18,[7, 104, 138, 127, 89],⟨areaIndex (2,5,1),true,(99077/1000000)⟩⟩,
    ⟨.polynomial 59,[4, 52, 139, 110, 89],⟨areaIndex (3,5,1),true,(52647/500000)⟩⟩, ⟨.polynomial 20,[6, 105, 129, 18, 83],⟨areaIndex (2,5,6),true,(244987/1000000)⟩⟩,
    ⟨.polynomial 21,[2, 100, 23, 102, 72],⟨areaIndex (5,1,8),true,(70837/500000)⟩⟩, ⟨.polynomial 60,[120, 46, 64, 15, 83],⟨areaIndex (4,5,9),true,(335257/1000000)⟩⟩,
    ⟨.polynomial 22,[6, 40, 113, 99, 19],⟨areaIndex (1,7,8),true,(39831/250000)⟩⟩, ⟨.polynomial 23,[27, 113, 126, 6, 93],⟨areaIndex (4,6,7),true,(105507/1000000)⟩⟩,
    ⟨.polynomial 24,[4, 114, 127, 23, 94],⟨areaIndex (5,6,7),true,(53453/500000)⟩⟩, ⟨.polynomial 61,[128, 35, 127, 115, 95],⟨areaIndex (6,7,8),true,(227237/1000000)⟩⟩,
    ⟨.polynomial 62,[30, 50, 128, 109, 77],⟨areaIndex (4,6,8),true,(94243/500000)⟩⟩, ⟨.polynomial 63,[151, 106, 141, 22, 34],⟨areaIndex (0,5,7),true,(55091/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(55091/500000)⟩, ⟨areaIndex (4,6,8),true,(94243/500000)⟩, ⟨areaIndex (6,7,8),true,(227237/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(53453/500000)⟩, ⟨areaIndex (4,6,7),true,(105507/1000000)⟩, ⟨areaIndex (1,7,8),true,(39831/250000)⟩,
    ⟨areaIndex (4,5,9),true,(335257/1000000)⟩, ⟨areaIndex (5,1,8),true,(70837/500000)⟩, ⟨areaIndex (2,5,6),true,(244987/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(52647/500000)⟩, ⟨areaIndex (2,5,1),true,(99077/1000000)⟩, ⟨areaIndex (3,4,6),true,(239249/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 26,[131, 24, 29, 118, 78],⟨areaIndex (2,3,7),true,(6963/50000)⟩⟩, ⟨.polynomial 29,[37, 8, 34, 121, 90],⟨areaIndex (0,5,8),true,(42791/125000)⟩⟩,
    ⟨.polynomial 30,[0, 118, 143, 122, 103],⟨areaIndex (5,8,9),true,(21847/125000)⟩⟩, ⟨.polynomial 64,[36, 119, 144, 122, 104],⟨areaIndex (1,8,9),true,(169207/1000000)⟩⟩,
    ⟨.polynomial 31,[34, 112, 134, 11, 99],⟨areaIndex (1,6,8),true,(182247/1000000)⟩⟩, ⟨.polynomial 65,[33, 10, 29, 26, 94],⟨areaIndex (4,7,8),true,(47063/200000)⟩⟩,
    ⟨.polynomial 66,[34, 2, 122, 27, 95],⟨areaIndex (4,8,9),true,(55827/500000)⟩⟩, ⟨.polynomial 33,[127, 12, 31, 14, 96],⟨areaIndex (5,7,8),true,(7801/40000)⟩⟩,
    ⟨.polynomial 67,[56, 132, 52, 147, 90],⟨areaIndex (2,4,9),true,(13537/100000)⟩⟩, ⟨.polynomial 34,[53, 137, 150, 0, 97],⟨areaIndex (0,2,9),true,(128811/500000)⟩⟩,
    ⟨.polynomial 68,[149, 16, 52, 134, 36],⟨areaIndex (2,4,9),true,(146509/1000000)⟩⟩, ⟨.polynomial 69,[53, 114, 139, 118, 50],⟨areaIndex (2,7,9),true,(186099/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(186099/1000000)⟩, ⟨areaIndex (2,4,9),true,(146509/1000000)⟩, ⟨areaIndex (0,2,9),true,(128811/500000)⟩,
    ⟨areaIndex (2,4,9),true,(13537/100000)⟩, ⟨areaIndex (5,7,8),true,(7801/40000)⟩, ⟨areaIndex (4,8,9),true,(55827/500000)⟩,
    ⟨areaIndex (4,7,8),true,(47063/200000)⟩, ⟨areaIndex (1,6,8),true,(182247/1000000)⟩, ⟨areaIndex (1,8,9),true,(169207/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(21847/125000)⟩, ⟨areaIndex (0,5,8),true,(42791/125000)⟩, ⟨areaIndex (2,3,7),true,(6963/50000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 37,[83, 115, 128, 119, 51],⟨areaIndex (3,7,9),true,(16499/100000)⟩⟩, ⟨.polynomial 70,[19, 116, 6, 120, 52],⟨areaIndex (4,7,9),true,(15637/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[29, 152, 45, 101, 100, 99, 98],⟨areaIndex (2,5,9),true,(44263/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[24, 130, 22, 102, 101, 100, 99],⟨areaIndex (5,1,9),true,(109627/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[106, 38, 103, 102, 101, 100],⟨areaIndex (5,8,9),false,(24409/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[106, 38, 104, 103, 102, 101],⟨areaIndex (1,8,9),false,(241997/1000000)⟩⟩,
    ⟨.polynomial 71,[12, 121],⟨areaIndex (3,7,8),true,(345789/1000000)⟩⟩, ⟨.polynomial 0,[9, 160, 147],⟨areaIndex (0,2,8),true,(221811/500000)⟩⟩,
    ⟨.polynomial 41,[172, 162, 6],⟨areaIndex (0,4,9),true,(34237/100000)⟩⟩, ⟨.polynomial 42,[21, 164, 13],⟨areaIndex (0,5,8),true,(398207/1000000)⟩⟩,
    ⟨.polynomial 2,[21, 153, 140],⟨areaIndex (2,3,6),true,(16263/50000)⟩⟩, ⟨.polynomial 3,[120, 55, 137],⟨areaIndex (2,5,6),false,(515401/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,6),false,(515401/1000000)⟩, ⟨areaIndex (2,3,6),true,(16263/50000)⟩, ⟨areaIndex (0,5,8),true,(398207/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(34237/100000)⟩, ⟨areaIndex (0,2,8),true,(221811/500000)⟩, ⟨areaIndex (3,7,8),true,(345789/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(241997/1000000)⟩, ⟨areaIndex (5,8,9),false,(24409/100000)⟩, ⟨areaIndex (5,1,9),true,(109627/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(44263/100000)⟩, ⟨areaIndex (4,7,9),true,(15637/100000)⟩, ⟨areaIndex (3,7,9),true,(16499/100000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 44,[159, 155, 28],⟨areaIndex (2,4,6),true,(291507/1000000)⟩⟩, ⟨.polynomial 72,[14, 153, 18],⟨areaIndex (2,4,8),true,(351163/1000000)⟩⟩,
    ⟨.polynomial 45,[11, 154, 23],⟨areaIndex (2,5,8),true,(355203/500000)⟩⟩, ⟨.polynomial 73,[43, 15, 132],⟨areaIndex (2,1,9),true,(233481/500000)⟩⟩,
    ⟨.polynomial 5,[121, 159, 30],⟨areaIndex (2,7,8),false,(98181/200000)⟩⟩, ⟨.polynomial 47,[17, 157, 132],⟨areaIndex (2,7,8),true,(372099/1000000)⟩⟩,
    ⟨.polynomial 47,[1, 158, 133],⟨areaIndex (2,7,9),false,(60981/200000)⟩⟩, ⟨.polynomial 48,[155, 147, 24],⟨areaIndex (3,4,8),true,(148827/500000)⟩⟩,
    ⟨.polynomial 49,[153, 150, 35],⟨areaIndex (3,5,6),true,(146453/500000)⟩⟩, ⟨.polynomial 74,[123, 154, 14],⟨areaIndex (5,7,8),false,(313363/1000000)⟩⟩,
    ⟨.polynomial 7,[123, 150, 30],⟨areaIndex (3,1,9),false,(53793/100000)⟩⟩, ⟨.polynomial 75,[47, 22, 140],⟨areaIndex (3,1,9),true,(386241/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(386241/1000000)⟩, ⟨areaIndex (3,1,9),false,(53793/100000)⟩, ⟨areaIndex (5,7,8),false,(313363/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(146453/500000)⟩, ⟨areaIndex (3,4,8),true,(148827/500000)⟩, ⟨areaIndex (2,7,9),false,(60981/200000)⟩,
    ⟨areaIndex (2,7,8),true,(372099/1000000)⟩, ⟨areaIndex (2,7,8),false,(98181/200000)⟩, ⟨areaIndex (2,1,9),true,(233481/500000)⟩,
    ⟨areaIndex (2,5,8),true,(355203/500000)⟩, ⟨areaIndex (2,4,8),true,(351163/1000000)⟩, ⟨areaIndex (2,4,6),true,(291507/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 50,[23, 152, 139],⟨areaIndex (3,7,8),true,(35099/100000)⟩⟩, ⟨.polynomial 53,[148, 38, 32],⟨areaIndex (4,1,8),true,(463733/1000000)⟩⟩,
    ⟨.polynomial 8,[195, 11, 18, 48, 132],⟨areaIndex (0,2,5),true,(116511/1000000)⟩⟩, ⟨.polynomial 76,[16, 13, 179, 14, 132],⟨areaIndex (2,3,4),true,(34847/200000)⟩⟩,
    ⟨.polynomial 77,[48, 10, 13, 171, 133],⟨areaIndex (2,5,7),true,(96917/500000)⟩⟩, ⟨.polynomial 9,[199, 161, 55, 181, 142],⟨areaIndex (2,3,5),true,(2861/20000)⟩⟩,
    ⟨.polynomial 14,[51, 5, 163, 161, 132],⟨areaIndex (3,1,7),true,(26989/200000)⟩⟩, ⟨.polynomial 78,[3, 36, 17, 167, 134],⟨areaIndex (2,4,9),true,(152821/1000000)⟩⟩,
    ⟨.polynomial 79,[5, 51, 193, 17, 143],⟨areaIndex (2,5,1),true,(100889/1000000)⟩⟩, ⟨.polynomial 20,[3, 159, 183, 12, 137],⟨areaIndex (2,5,6),true,(248557/1000000)⟩⟩,
    ⟨.polynomial 21,[1, 154, 19, 156, 22],⟨areaIndex (5,1,8),true,(146391/1000000)⟩⟩, ⟨.polynomial 22,[4, 43, 166, 152, 12],⟨areaIndex (1,7,8),true,(162429/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(162429/1000000)⟩, ⟨areaIndex (5,1,8),true,(146391/1000000)⟩, ⟨areaIndex (2,5,6),true,(248557/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(100889/1000000)⟩, ⟨areaIndex (2,4,9),true,(152821/1000000)⟩, ⟨areaIndex (3,1,7),true,(26989/200000)⟩,
    ⟨areaIndex (2,3,5),true,(2861/20000)⟩, ⟨areaIndex (2,5,7),true,(96917/500000)⟩, ⟨areaIndex (2,3,4),true,(34847/200000)⟩,
    ⟨areaIndex (0,2,5),true,(116511/1000000)⟩, ⟨areaIndex (4,1,8),true,(463733/1000000)⟩, ⟨areaIndex (3,7,8),true,(35099/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 26,[179, 11, 18, 166, 129],⟨areaIndex (6,7,8),true,(120663/500000)⟩⟩, ⟨.polynomial 80,[8, 1, 19, 158, 15],⟨areaIndex (2,1,7),true,(210903/1000000)⟩⟩,
    ⟨.polynomial 81,[0, 153, 20, 155, 19],⟨areaIndex (1,7,8),true,(177823/1000000)⟩⟩, ⟨.polynomial 30,[29, 167, 192, 171, 152],⟨areaIndex (5,8,9),true,(921/5000)⟩⟩,
    ⟨.polynomial 30,[153, 35, 193, 172, 168],⟨areaIndex (0,5,8),false,(376661/500000)⟩⟩, ⟨.polynomial 65,[21, 2, 16, 15, 142],⟨areaIndex (4,7,8),true,(269573/1000000)⟩⟩,
    ⟨.polynomial 33,[174, 3, 17, 7, 143],⟨areaIndex (5,7,8),true,(218451/1000000)⟩⟩, ⟨.polynomial 34,[34, 183, 196, 11, 143],⟨areaIndex (0,2,9),true,(148557/500000)⟩⟩,
    ⟨.polynomial 82,[28, 159, 184, 161, 38],⟨areaIndex (2,7,9),true,(107597/500000)⟩⟩, ⟨.polynomial 83,[21, 160, 173, 162, 39],⟨areaIndex (3,7,9),true,(184173/1000000)⟩⟩,
    ⟨.polynomial 84,[42, 161, 6, 163, 40],⟨areaIndex (5,7,9),true,(56459/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[148, 21, 146, 145, 144, 143],⟨areaIndex (1,8,9),false,(118613/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(118613/500000)⟩, ⟨areaIndex (5,7,9),true,(56459/500000)⟩, ⟨areaIndex (3,7,9),true,(184173/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(107597/500000)⟩, ⟨areaIndex (0,2,9),true,(148557/500000)⟩, ⟨areaIndex (5,7,8),true,(218451/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(269573/1000000)⟩, ⟨areaIndex (0,5,8),false,(376661/500000)⟩, ⟨areaIndex (5,8,9),true,(921/5000)⟩,
    ⟨areaIndex (1,7,8),true,(177823/1000000)⟩, ⟨areaIndex (2,1,7),true,(210903/1000000)⟩, ⟨areaIndex (6,7,8),true,(120663/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 71,[6, 163],⟨areaIndex (3,7,8),true,(366343/1000000)⟩⟩, ⟨.polynomial 0,[5, 202, 189],⟨areaIndex (0,2,8),true,(241557/500000)⟩⟩,
    ⟨.polynomial 85,[21, 32, 7],⟨areaIndex (2,5,8),true,(12256/15625)⟩⟩, ⟨.polynomial 45,[158, 191, 11],⟨areaIndex (2,5,9),false,(6191/10000)⟩⟩,
    ⟨.polynomial 86,[0, 7, 5],⟨areaIndex (2,5,7),false,(72747/250000)⟩⟩, ⟨.polynomial 5,[158, 196, 16],⟨areaIndex (2,7,8),false,(29801/62500)⟩⟩,
    ⟨.polynomial 47,[9, 194, 169],⟨areaIndex (2,7,8),true,(200597/500000)⟩⟩, ⟨.polynomial 47,[1, 195, 170],⟨areaIndex (2,7,9),false,(4544/15625)⟩⟩,
    ⟨.polynomial 74,[158, 189, 7],⟨areaIndex (5,7,8),false,(292809/1000000)⟩⟩, ⟨.polynomial 50,[11, 185, 172],⟨areaIndex (3,7,8),true,(370173/1000000)⟩⟩,
    ⟨.polynomial 8,[227, 7, 8, 25, 164],⟨areaIndex (0,2,5),true,(32217/250000)⟩⟩, ⟨.polynomial 77,[25, 4, 8, 202, 164],⟨areaIndex (2,5,7),true,(212869/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(212869/1000000)⟩, ⟨areaIndex (0,2,5),true,(32217/250000)⟩, ⟨areaIndex (3,7,8),true,(370173/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(292809/1000000)⟩, ⟨areaIndex (2,7,9),false,(4544/15625)⟩, ⟨areaIndex (2,7,8),true,(200597/500000)⟩,
    ⟨areaIndex (2,7,8),false,(29801/62500)⟩, ⟨areaIndex (2,5,7),false,(72747/250000)⟩, ⟨areaIndex (2,5,9),false,(6191/10000)⟩,
    ⟨areaIndex (2,5,8),true,(12256/15625)⟩, ⟨areaIndex (0,2,8),true,(241557/500000)⟩, ⟨areaIndex (3,7,8),true,(366343/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 77,[7, 165, 9, 203, 5],⟨areaIndex (2,5,6),false,(406499/1000000)⟩⟩, ⟨.polynomial 79,[2, 26, 222, 10, 20],⟨areaIndex (2,5,1),true,(121877/1000000)⟩⟩,
    ⟨.polynomial 21,[0, 182, 11, 184, 1],⟨areaIndex (5,1,8),true,(25917/125000)⟩⟩, ⟨.polynomial 80,[3, 24, 8, 184, 6],⟨areaIndex (2,1,7),true,(256699/1000000)⟩⟩,
    ⟨.polynomial 81,[0, 179, 9, 181, 8],⟨areaIndex (1,7,8),true,(210387/1000000)⟩⟩, ⟨.polynomial 87,[14, 0, 10, 2, 8],⟨areaIndex (2,1,8),true,(105959/125000)⟩⟩,
    ⟨.polynomial 88,[0, 181, 206, 1, 18],⟨areaIndex (2,7,8),true,(51849/125000)⟩⟩, ⟨.polynomial 33,[199, 2, 9, 4, 168],⟨areaIndex (5,7,8),true,(174/625)⟩⟩,
    ⟨.polynomial 85,[8, 1, 0],⟨areaIndex (2,5,8),true,(906061/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(906061/1000000)⟩, ⟨areaIndex (5,7,8),true,(174/625)⟩, ⟨areaIndex (2,7,8),true,(51849/125000)⟩,
    ⟨areaIndex (2,1,8),true,(105959/125000)⟩, ⟨areaIndex (1,7,8),true,(210387/1000000)⟩, ⟨areaIndex (2,1,7),true,(256699/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(25917/125000)⟩, ⟨areaIndex (2,5,1),true,(121877/1000000)⟩, ⟨areaIndex (2,5,6),false,(406499/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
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
  exact false_of_endpoints (l := 0) (u := 176)
    (index := areaIndex (2,5,8)) (low := (906061/1000000)) (high := (8963/10000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmmmmmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
