module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpmmmpmm

/-! Scalar-area row `rmmppmmpmmmpmm` of the six-contact IIRR proof. -/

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


namespace rmmppmmpmmmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,8),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
    ⟨areaIndex (3,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,4,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,0,2,6,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,0,4,5,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨3,4,6,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,2,3,5,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨5,0,2,4,1⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,3,7,8,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,3,4,5,7⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,3,6,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.quad (0,9,8,4) [7] true)

def clause39 : Clause := [(rel39.index facts true).getD []]

def terms40 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply signed_clause hs terms40 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms41 : SignedPoly := [(-5,[(0,9,3)]), (-3,[(0,9,4)]), (-3,[(0,9,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply signed_clause hs terms41 _ (by decide +kernel)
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
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel42 : Relation := (.fan (0,4,8) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (0,4,9) 7)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (0,5,8) 7)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (0,1,8) 7)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (2,4,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (2,5,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (2,6,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (3,4,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (3,5,9) 7)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.fan (3,1,6) 7)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (3,6,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (3,7,8) 9)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (4,1,8) 6)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨2,0,4,5,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨5,3,4,8,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨6,0,3,4,1⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨7,0,4,1,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨8,3,4,1,7⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,3,5,6,7⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨9,4,5,7,8⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.fan (0,3,6) 7)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.fan (0,4,1) 6)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.fan (0,1,9) 7)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (0,6,9) 7)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (3,4,5) 7)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.fan (3,5,8) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨0,4,1,7,9⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨4,3,5,6,7⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨9,0,2,6,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨9,3,5,1,7⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.fan (0,6,8) 7)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨7,5,1,6,9⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.fan (3,1,8) 7)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.fan (3,1,9) 7)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.fan (4,1,7) 6)

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨1,0,3,7,9⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨7,4,1,8,9⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨9,3,1,7,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨7,3,1,8,9⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.fan (2,1,8) 9)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨8,2,3,1,9⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [7] true (by decide +kernel),
    clause40_holds p hs,
    clause41_holds p hs,
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[15, 58, 51],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[15, 59, 37],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[11, 46, 36],⟨areaIndex (3,4,6),false,(499349/1000000)⟩⟩, ⟨.polynomial 2,[12, 51, 37],⟨areaIndex (3,5,6),false,(685349/1000000)⟩⟩,
    ⟨.polynomial 3,[10, 40, 24],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 4,[10, 41, 22],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 5,[86, 59, 85, 60, 16],⟨areaIndex (0,2,5),true,(23957/250000)⟩⟩, ⟨.polynomial 6,[89, 49, 84, 64, 21],⟨areaIndex (2,3,5),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 7,[90, 46, 83, 64, 6],⟨areaIndex (2,3,6),true,(94669/1000000)⟩⟩, ⟨.polynomial 8,[87, 54, 85, 59, 17],⟨areaIndex (0,3,5),true,(93731/1000000)⟩⟩,
    ⟨.polynomial 9,[0, 57, 84, 60, 16],⟨areaIndex (0,3,4),true,(292197/1000000)⟩⟩, ⟨.polynomial 10,[3, 57, 67, 61, 6],⟨areaIndex (2,3,4),true,(135803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(135803/1000000)⟩, ⟨areaIndex (0,3,4),true,(292197/1000000)⟩, ⟨areaIndex (0,3,5),true,(93731/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(94669/1000000)⟩, ⟨areaIndex (2,3,5),true,(132727/1000000)⟩, ⟨areaIndex (0,2,5),true,(23957/250000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (3,5,6),false,(685349/1000000)⟩,
    ⟨areaIndex (3,4,6),false,(499349/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[62, 48, 58, 54, 19],⟨areaIndex (3,5,9),true,(75709/200000)⟩⟩, ⟨.polynomial 12,[62, 49, 59, 54, 20],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩,
    ⟨.polynomial 13,[62, 50, 60, 53, 21],⟨areaIndex (3,6,9),true,(50727/500000)⟩⟩, ⟨.polynomial 14,[60, 52, 58, 56, 21],⟨areaIndex (3,1,7),true,(60153/500000)⟩⟩,
    ⟨.polynomial 15,[97, 50, 88, 71, 29],⟨areaIndex (2,4,6),true,(7471/62500)⟩⟩, ⟨.polynomial 16,[6, 51, 89, 67, 30],⟨areaIndex (3,4,6),true,(60579/500000)⟩⟩,
    ⟨.polynomial 17,[6, 49, 73, 64, 27],⟨areaIndex (2,4,9),true,(58777/500000)⟩⟩, ⟨.polynomial 18,[12, 69, 92, 11, 31],⟨areaIndex (0,3,5),true,(57757/500000)⟩⟩,
    ⟨.polynomial 19,[13, 55, 88, 75, 33],⟨areaIndex (2,5,1),true,(97033/1000000)⟩⟩, ⟨.polynomial 20,[1, 56, 89, 71, 34],⟨areaIndex (3,5,1),true,(99451/1000000)⟩⟩,
    ⟨.polynomial 21,[0, 44, 64, 47, 18],⟨areaIndex (5,1,8),true,(107669/1000000)⟩⟩, ⟨.polynomial 22,[66, 43, 65, 44, 18],⟨areaIndex (5,7,8),true,(64639/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(64639/500000)⟩, ⟨areaIndex (5,1,8),true,(107669/1000000)⟩, ⟨areaIndex (3,5,1),true,(99451/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(97033/1000000)⟩, ⟨areaIndex (0,3,5),true,(57757/500000)⟩, ⟨areaIndex (2,4,9),true,(58777/500000)⟩,
    ⟨areaIndex (3,4,6),true,(60579/500000)⟩, ⟨areaIndex (2,4,6),true,(7471/62500)⟩, ⟨areaIndex (3,1,7),true,(60153/500000)⟩,
    ⟨areaIndex (3,6,9),true,(50727/500000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩, ⟨areaIndex (3,5,9),true,(75709/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[8, 41, 65, 42, 18],⟨areaIndex (1,7,8),true,(123311/1000000)⟩⟩, ⟨.polynomial 24,[95, 61, 83, 72, 29],⟨areaIndex (0,3,8),true,(837/2500)⟩⟩,
    ⟨.polynomial 25,[0, 3, 90, 68, 31],⟨areaIndex (0,5,8),true,(287043/1000000)⟩⟩, ⟨.polynomial 26,[0, 63, 85, 69, 41],⟨areaIndex (5,8,9),true,(41363/250000)⟩⟩,
    ⟨.polynomial 27,[75, 4, 65, 60, 34],⟨areaIndex (4,7,8),true,(30289/200000)⟩⟩, ⟨.polynomial 28,[76, 1, 65, 61, 35],⟨areaIndex (4,8,9),true,(95869/1000000)⟩⟩,
    ⟨.polynomial 28,[36, 34, 66, 62, 77],⟨areaIndex (5,8,9),false,(162431/500000)⟩⟩, ⟨.polynomial 29,[72, 53, 70, 8, 37],⟨areaIndex (1,6,8),true,(31437/250000)⟩⟩,
    ⟨.polynomial 30,[74, 7, 69, 9, 37],⟨areaIndex (5,7,8),true,(144497/1000000)⟩⟩, ⟨.polynomial 31,[102, 84, 91, 14, 37],⟨areaIndex (0,2,9),true,(59483/250000)⟩⟩,
    ⟨.polynomial 32,[32, 38, 92, 80, 70],⟨areaIndex (0,4,9),false,(516067/1000000)⟩⟩, ⟨.polynomial 33,[101, 71, 93, 22, 33],⟨areaIndex (5,8,9),true,(167337/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(167337/1000000)⟩, ⟨areaIndex (0,4,9),false,(516067/1000000)⟩, ⟨areaIndex (0,2,9),true,(59483/250000)⟩,
    ⟨areaIndex (5,7,8),true,(144497/1000000)⟩, ⟨areaIndex (1,6,8),true,(31437/250000)⟩, ⟨areaIndex (5,8,9),false,(162431/500000)⟩,
    ⟨areaIndex (4,8,9),true,(95869/1000000)⟩, ⟨areaIndex (4,7,8),true,(30289/200000)⟩, ⟨areaIndex (5,8,9),true,(41363/250000)⟩,
    ⟨areaIndex (0,5,8),true,(287043/1000000)⟩, ⟨areaIndex (0,3,8),true,(837/2500)⟩, ⟨areaIndex (1,7,8),true,(123311/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[99, 72, 94, 22, 34],⟨areaIndex (1,8,9),true,(167337/1000000)⟩⟩, ⟨.polynomial 35,[98, 73, 95, 22, 35],⟨areaIndex (6,8,9),true,(4841/50000)⟩⟩,
    ⟨.polynomial 36,[84, 0, 74, 64, 42],⟨areaIndex (3,6,9),true,(28473/250000)⟩⟩, ⟨.polynomial 37,[26, 55, 75, 60, 8],⟨areaIndex (3,7,9),true,(134991/1000000)⟩⟩,
    ⟨.polynomial 38,[47],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩, ⟨.polynomial 39,[45],⟨areaIndex (0,4,9),true,(147/500)⟩⟩,
    ⟨.polynomial 40,[56, 100],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩, ⟨.polynomial 41,[1, 101],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[36, 99, 97, 47, 46, 45, 44],⟨areaIndex (2,5,9),true,(3511/8000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[36, 28, 97, 48, 47, 46, 45],⟨areaIndex (2,6,9),true,(151723/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[52, 78, 49, 48, 47, 46],⟨areaIndex (5,8,9),false,(66449/250000)⟩⟩, ⟨.polynomial 0,[13, 105, 98],⟨areaIndex (0,2,8),true,(105983/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(105983/250000)⟩, ⟨areaIndex (5,8,9),false,(66449/250000)⟩, ⟨areaIndex (2,6,9),true,(151723/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(3511/8000)⟩, ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(147/500)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩, ⟨areaIndex (3,7,9),true,(134991/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28473/250000)⟩, ⟨areaIndex (6,8,9),true,(4841/50000)⟩, ⟨areaIndex (1,8,9),true,(167337/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 1,[4, 106, 84],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩, ⟨.polynomial 42,[120, 109, 20],⟨areaIndex (0,4,8),true,(67489/200000)⟩⟩,
    ⟨.polynomial 43,[15, 121, 109],⟨areaIndex (4,7,9),false,(330067/1000000)⟩⟩, ⟨.polynomial 44,[118, 111, 18],⟨areaIndex (0,5,8),true,(330497/1000000)⟩⟩,
    ⟨.polynomial 45,[117, 112, 27],⟨areaIndex (0,1,8),true,(309311/1000000)⟩⟩, ⟨.polynomial 46,[34, 104, 23],⟨areaIndex (2,4,8),true,(306423/1000000)⟩⟩,
    ⟨.polynomial 47,[9, 105, 18],⟨areaIndex (2,5,8),true,(174803/250000)⟩⟩, ⟨.polynomial 48,[9, 106, 17],⟨areaIndex (2,6,8),true,(341543/1000000)⟩⟩,
    ⟨.polynomial 2,[65, 38, 90],⟨areaIndex (3,5,6),false,(657191/1000000)⟩⟩, ⟨.polynomial 49,[103, 93, 27],⟨areaIndex (3,4,8),true,(281869/1000000)⟩⟩,
    ⟨.polynomial 3,[64, 94, 22],⟨areaIndex (3,5,9),false,(98363/200000)⟩⟩, ⟨.polynomial 50,[0, 19, 80],⟨areaIndex (3,5,7),false,(16489/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(16489/62500)⟩, ⟨areaIndex (3,5,9),false,(98363/200000)⟩, ⟨areaIndex (3,4,8),true,(281869/1000000)⟩,
    ⟨areaIndex (3,5,6),false,(657191/1000000)⟩, ⟨areaIndex (2,6,8),true,(341543/1000000)⟩, ⟨areaIndex (2,5,8),true,(174803/250000)⟩,
    ⟨areaIndex (2,4,8),true,(306423/1000000)⟩, ⟨areaIndex (0,1,8),true,(309311/1000000)⟩, ⟨areaIndex (0,5,8),true,(330497/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(330067/1000000)⟩, ⟨areaIndex (0,4,8),true,(67489/200000)⟩, ⟨areaIndex (0,3,8),true,(2091/5000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 51,[44, 100, 79],⟨areaIndex (3,1,6),true,(153153/500000)⟩⟩, ⟨.polynomial 4,[66, 97, 24],⟨areaIndex (3,1,9),false,(2699/5000)⟩⟩,
    ⟨.polynomial 52,[23, 98, 24],⟨areaIndex (3,6,8),true,(9491/31250)⟩⟩, ⟨.polynomial 53,[23, 99, 79],⟨areaIndex (3,7,8),true,(320991/1000000)⟩⟩,
    ⟨.polynomial 54,[94, 91, 32],⟨areaIndex (4,1,8),true,(77937/250000)⟩⟩, ⟨.polynomial 55,[147, 128, 145, 21, 64],⟨areaIndex (0,3,1),true,(11787/100000)⟩⟩,
    ⟨.polynomial 56,[25, 126, 17, 137, 23],⟨areaIndex (0,3,7),true,(26423/200000)⟩⟩, ⟨.polynomial 57,[60, 13, 19, 122, 78],⟨areaIndex (0,2,4),true,(361009/1000000)⟩⟩,
    ⟨.polynomial 5,[148, 13, 20, 47, 78],⟨areaIndex (0,2,5),true,(4497/40000)⟩⟩, ⟨.polynomial 7,[151, 30, 144, 125, 67],⟨areaIndex (2,3,6),true,(49993/500000)⟩⟩,
    ⟨.polynomial 8,[29, 48, 4, 120, 78],⟨areaIndex (0,3,5),true,(15781/125000)⟩⟩, ⟨.polynomial 9,[0, 13, 22, 121, 77],⟨areaIndex (0,3,4),true,(433179/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(433179/1000000)⟩, ⟨areaIndex (0,3,5),true,(15781/125000)⟩, ⟨areaIndex (2,3,6),true,(49993/500000)⟩,
    ⟨areaIndex (0,2,5),true,(4497/40000)⟩, ⟨areaIndex (0,2,4),true,(361009/1000000)⟩, ⟨areaIndex (0,3,7),true,(26423/200000)⟩,
    ⟨areaIndex (0,3,1),true,(11787/100000)⟩, ⟨areaIndex (4,1,8),true,(77937/250000)⟩, ⟨areaIndex (3,7,8),true,(320991/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9491/31250)⟩, ⟨areaIndex (3,1,9),false,(2699/5000)⟩, ⟨areaIndex (3,1,6),true,(153153/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 58,[6, 114, 23, 50, 77],⟨areaIndex (0,3,5),true,(154213/1000000)⟩⟩, ⟨.polynomial 59,[123, 9, 80, 13, 79],⟨areaIndex (3,4,7),true,(35313/200000)⟩⟩,
    ⟨.polynomial 13,[56, 110, 120, 11, 81],⟨areaIndex (3,6,9),true,(115873/1000000)⟩⟩, ⟨.polynomial 14,[53, 11, 118, 116, 81],⟨areaIndex (3,1,7),true,(128251/1000000)⟩⟩,
    ⟨.polynomial 15,[8, 110, 148, 131, 89],⟨areaIndex (2,4,6),true,(32403/250000)⟩⟩, ⟨.polynomial 16,[5, 111, 149, 127, 90],⟨areaIndex (3,4,6),true,(69239/500000)⟩⟩,
    ⟨.polynomial 20,[5, 113, 146, 128, 91],⟨areaIndex (3,5,1),true,(52103/500000)⟩⟩, ⟨.polynomial 60,[129, 43, 66, 111, 85],⟨areaIndex (4,5,9),true,(58963/200000)⟩⟩,
    ⟨.polynomial 21,[1, 102, 122, 105, 23],⟨areaIndex (5,1,8),true,(22591/200000)⟩⟩, ⟨.polynomial 23,[5, 44, 122, 99, 19],⟨areaIndex (1,7,8),true,(39831/250000)⟩⟩,
    ⟨.polynomial 61,[157, 112, 154, 21, 79],⟨areaIndex (0,1,6),true,(6813/62500)⟩⟩, ⟨.polynomial 62,[154, 104, 142, 116, 32],⟨areaIndex (0,5,7),true,(20963/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20963/200000)⟩, ⟨areaIndex (0,1,6),true,(6813/62500)⟩, ⟨areaIndex (1,7,8),true,(39831/250000)⟩,
    ⟨areaIndex (5,1,8),true,(22591/200000)⟩, ⟨areaIndex (4,5,9),true,(58963/200000)⟩, ⟨areaIndex (3,5,1),true,(52103/500000)⟩,
    ⟨areaIndex (3,4,6),true,(69239/500000)⟩, ⟨areaIndex (2,4,6),true,(32403/250000)⟩, ⟨areaIndex (3,1,7),true,(128251/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(115873/1000000)⟩, ⟨areaIndex (3,4,7),true,(35313/200000)⟩, ⟨areaIndex (0,3,5),true,(154213/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 63,[155, 102, 143, 113, 33],⟨areaIndex (0,1,7),true,(20963/200000)⟩⟩, ⟨.polynomial 24,[35, 121, 143, 27, 99],⟨areaIndex (4,8,9),true,(52223/500000)⟩⟩,
    ⟨.polynomial 26,[34, 122, 144, 128, 100],⟨areaIndex (5,8,9),true,(8639/50000)⟩⟩, ⟨.polynomial 64,[34, 123, 145, 128, 101],⟨areaIndex (1,8,9),true,(169207/1000000)⟩⟩,
    ⟨.polynomial 65,[30, 6, 24, 23, 93],⟨areaIndex (4,7,8),true,(18119/100000)⟩⟩, ⟨.polynomial 30,[131, 7, 25, 8, 94],⟨areaIndex (5,7,8),true,(11469/62500)⟩⟩,
    ⟨.polynomial 66,[27, 0, 26, 112, 96],⟨areaIndex (6,7,8),true,(56893/500000)⟩⟩, ⟨.polynomial 67,[57, 137, 49, 147, 89],⟨areaIndex (2,4,9),true,(13537/100000)⟩⟩,
    ⟨.polynomial 31,[50, 143, 150, 0, 96],⟨areaIndex (0,2,9),true,(128811/500000)⟩⟩, ⟨.polynomial 35,[154, 129, 151, 18, 91],⟨areaIndex (6,8,9),true,(10049/100000)⟩⟩,
    ⟨.polynomial 68,[150, 14, 49, 140, 35],⟨areaIndex (2,4,9),true,(138737/1000000)⟩⟩, ⟨.polynomial 37,[82, 111, 131, 116, 48],⟨areaIndex (3,7,9),true,(16499/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(16499/100000)⟩, ⟨areaIndex (2,4,9),true,(138737/1000000)⟩, ⟨areaIndex (6,8,9),true,(10049/100000)⟩,
    ⟨areaIndex (0,2,9),true,(128811/500000)⟩, ⟨areaIndex (2,4,9),true,(13537/100000)⟩, ⟨areaIndex (6,7,8),true,(56893/500000)⟩,
    ⟨areaIndex (5,7,8),true,(11469/62500)⟩, ⟨areaIndex (4,7,8),true,(18119/100000)⟩, ⟨areaIndex (1,8,9),true,(169207/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(8639/50000)⟩, ⟨areaIndex (4,8,9),true,(52223/500000)⟩, ⟨areaIndex (0,1,7),true,(20963/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 69,[16, 112, 10, 117, 49],⟨areaIndex (4,7,9),true,(69849/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[27, 20, 41, 100, 99, 98, 97],⟨areaIndex (2,6,9),true,(34789/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[20, 35, 101, 100, 99, 98],⟨areaIndex (3,6,9),true,(120597/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[20, 134, 18, 102, 101, 100, 99],⟨areaIndex (5,1,9),true,(50749/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[140, 128, 9, 103, 102, 101, 100],⟨areaIndex (6,7,9),true,(24667/250000)⟩⟩, ⟨.polynomial 0,[8, 159, 152],⟨areaIndex (0,2,8),true,(221811/500000)⟩⟩,
    ⟨.polynomial 70,[35, 164, 142],⟨areaIndex (0,3,6),true,(63623/200000)⟩⟩, ⟨.polynomial 71,[175, 20, 133],⟨areaIndex (0,4,1),true,(9219/31250)⟩⟩,
    ⟨.polynomial 42,[175, 164, 15],⟨areaIndex (0,4,8),true,(36719/100000)⟩⟩, ⟨.polynomial 43,[176, 164, 8],⟨areaIndex (0,4,9),true,(162849/500000)⟩⟩,
    ⟨.polynomial 44,[22, 166, 16],⟨areaIndex (0,5,8),true,(381319/1000000)⟩⟩, ⟨.polynomial 45,[22, 167, 25],⟨areaIndex (0,1,8),true,(357139/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(357139/1000000)⟩, ⟨areaIndex (0,5,8),true,(381319/1000000)⟩, ⟨areaIndex (0,4,9),true,(162849/500000)⟩,
    ⟨areaIndex (0,4,8),true,(36719/100000)⟩, ⟨areaIndex (0,4,1),true,(9219/31250)⟩, ⟨areaIndex (0,3,6),true,(63623/200000)⟩,
    ⟨areaIndex (0,2,8),true,(221811/500000)⟩, ⟨areaIndex (6,7,9),true,(24667/250000)⟩, ⟨areaIndex (5,1,9),true,(50749/500000)⟩,
    ⟨areaIndex (3,6,9),true,(120597/1000000)⟩, ⟨areaIndex (2,6,9),true,(34789/200000)⟩, ⟨areaIndex (4,7,9),true,(69849/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 72,[23, 167, 126],⟨areaIndex (0,1,9),true,(58163/200000)⟩⟩, ⟨.polynomial 73,[171, 168, 8],⟨areaIndex (0,6,9),true,(71167/250000)⟩⟩,
    ⟨.polynomial 46,[15, 161, 24],⟨areaIndex (2,4,8),true,(336183/1000000)⟩⟩, ⟨.polynomial 48,[13, 162, 17],⟨areaIndex (2,6,8),true,(73487/200000)⟩⟩,
    ⟨.polynomial 2,[121, 34, 146],⟨areaIndex (3,5,6),false,(639871/1000000)⟩⟩, ⟨.polynomial 74,[122, 39, 156],⟨areaIndex (4,5,7),false,(75223/125000)⟩⟩,
    ⟨.polynomial 49,[160, 150, 28],⟨areaIndex (3,4,8),true,(145223/500000)⟩⟩, ⟨.polynomial 75,[121, 158, 51],⟨areaIndex (5,7,8),false,(338161/1000000)⟩⟩,
    ⟨.polynomial 3,[122, 152, 29],⟨areaIndex (3,5,9),false,(121593/250000)⟩⟩, ⟨.polynomial 50,[0, 21, 138],⟨areaIndex (3,5,7),false,(114191/500000)⟩⟩,
    ⟨.polynomial 51,[42, 158, 137],⟨areaIndex (3,1,6),true,(314251/1000000)⟩⟩, ⟨.polynomial 4,[124, 155, 31],⟨areaIndex (3,1,9),false,(53793/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(53793/100000)⟩, ⟨areaIndex (3,1,6),true,(314251/1000000)⟩, ⟨areaIndex (3,5,7),false,(114191/500000)⟩,
    ⟨areaIndex (3,5,9),false,(121593/250000)⟩, ⟨areaIndex (5,7,8),false,(338161/1000000)⟩, ⟨areaIndex (3,4,8),true,(145223/500000)⟩,
    ⟨areaIndex (4,5,7),false,(75223/125000)⟩, ⟨areaIndex (3,5,6),false,(639871/1000000)⟩, ⟨areaIndex (2,6,8),true,(73487/200000)⟩,
    ⟨areaIndex (2,4,8),true,(336183/1000000)⟩, ⟨areaIndex (0,6,9),true,(71167/250000)⟩, ⟨areaIndex (0,1,9),true,(58163/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 52,[21, 156, 26],⟨areaIndex (3,6,8),true,(314087/1000000)⟩⟩, ⟨.polynomial 53,[25, 157, 137],⟨areaIndex (3,7,8),true,(35099/100000)⟩⟩,
    ⟨.polynomial 76,[204, 14, 202, 73, 137],⟨areaIndex (0,3,1),true,(122351/1000000)⟩⟩, ⟨.polynomial 77,[19, 182, 194, 14, 88],⟨areaIndex (0,1,7),true,(10557/100000)⟩⟩,
    ⟨.polynomial 57,[55, 13, 22, 179, 135],⟨areaIndex (0,2,4),true,(192831/500000)⟩⟩, ⟨.polynomial 7,[207, 26, 22, 181, 123],⟨areaIndex (2,3,6),true,(55823/500000)⟩⟩,
    ⟨.polynomial 58,[3, 168, 77, 47, 131],⟨areaIndex (0,3,5),true,(32117/200000)⟩⟩, ⟨.polynomial 59,[177, 5, 134, 9, 133],⟨areaIndex (3,4,7),true,(220313/1000000)⟩⟩,
    ⟨.polynomial 14,[49, 6, 171, 169, 134],⟨areaIndex (3,1,7),true,(134437/1000000)⟩⟩, ⟨.polynomial 15,[4, 163, 201, 184, 142],⟨areaIndex (2,4,6),true,(829/6250)⟩⟩,
    ⟨.polynomial 78,[180, 158, 2, 164, 16],⟨areaIndex (3,4,6),true,(70649/500000)⟩⟩, ⟨.polynomial 20,[4, 166, 199, 181, 144],⟨areaIndex (3,5,1),true,(104989/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(104989/1000000)⟩, ⟨areaIndex (3,4,6),true,(70649/500000)⟩, ⟨areaIndex (2,4,6),true,(829/6250)⟩,
    ⟨areaIndex (3,1,7),true,(134437/1000000)⟩, ⟨areaIndex (3,4,7),true,(220313/1000000)⟩, ⟨areaIndex (0,3,5),true,(32117/200000)⟩,
    ⟨areaIndex (2,3,6),true,(55823/500000)⟩, ⟨areaIndex (0,2,4),true,(192831/500000)⟩, ⟨areaIndex (0,1,7),true,(10557/100000)⟩,
    ⟨areaIndex (0,3,1),true,(122351/1000000)⟩, ⟨areaIndex (3,7,8),true,(35099/100000)⟩, ⟨areaIndex (3,6,8),true,(314087/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 60,[182, 45, 119, 164, 138],⟨areaIndex (4,5,9),true,(299837/1000000)⟩⟩, ⟨.polynomial 21,[1, 155, 175, 158, 20],⟨areaIndex (5,1,8),true,(58063/500000)⟩⟩,
    ⟨.polynomial 23,[5, 46, 175, 152, 14],⟨areaIndex (1,7,8),true,(162269/1000000)⟩⟩, ⟨.polynomial 61,[32, 165, 207, 16, 132],⟨areaIndex (0,1,6),true,(117773/1000000)⟩⟩,
    ⟨.polynomial 79,[179, 1, 14, 160, 20],⟨areaIndex (3,1,7),true,(70577/500000)⟩⟩, ⟨.polynomial 80,[32, 188, 195, 26, 152],⟨areaIndex (4,8,9),true,(22199/200000)⟩⟩,
    ⟨.polynomial 26,[31, 174, 196, 180, 152],⟨areaIndex (5,8,9),true,(181351/1000000)⟩⟩, ⟨.polynomial 64,[31, 175, 197, 180, 153],⟨areaIndex (1,8,9),true,(88637/500000)⟩⟩,
    ⟨.polynomial 27,[25, 50, 18, 172, 146],⟨areaIndex (4,7,8),true,(40211/200000)⟩⟩, ⟨.polynomial 29,[182, 163, 20, 7, 147],⟨areaIndex (1,6,8),true,(67151/500000)⟩⟩,
    ⟨.polynomial 30,[184, 7, 20, 8, 147],⟨areaIndex (5,7,8),true,(47921/250000)⟩⟩, ⟨.polynomial 66,[22, 0, 21, 165, 149],⟨areaIndex (6,7,8),true,(61721/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(61721/500000)⟩, ⟨areaIndex (5,7,8),true,(47921/250000)⟩, ⟨areaIndex (1,6,8),true,(67151/500000)⟩,
    ⟨areaIndex (4,7,8),true,(40211/200000)⟩, ⟨areaIndex (1,8,9),true,(88637/500000)⟩, ⟨areaIndex (5,8,9),true,(181351/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(22199/200000)⟩, ⟨areaIndex (3,1,7),true,(70577/500000)⟩, ⟨areaIndex (0,1,6),true,(117773/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(162269/1000000)⟩, ⟨areaIndex (5,1,8),true,(58063/500000)⟩, ⟨areaIndex (4,5,9),true,(299837/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 67,[51, 190, 38, 200, 142],⟨areaIndex (2,4,9),true,(148447/1000000)⟩⟩, ⟨.polynomial 81,[35, 196, 203, 47, 144],⟨areaIndex (6,8,9),true,(21149/200000)⟩⟩,
    ⟨.polynomial 32,[40, 182, 204, 192, 150],⟨areaIndex (0,3,9),true,(125609/500000)⟩⟩, ⟨.polynomial 82,[134, 165, 51, 47, 27],⟨areaIndex (5,7,9),true,(3863/40000)⟩⟩,
    ⟨.polynomial 37,[135, 164, 184, 0, 101],⟨areaIndex (3,7,9),true,(1039/6250)⟩⟩, ⟨.polynomial 69,[16, 165, 11, 1, 102],⟨areaIndex (4,7,9),true,(145239/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[24, 20, 38, 153, 152, 151, 150],⟨areaIndex (2,6,9),true,(46783/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[20, 30, 154, 153, 152, 151],⟨areaIndex (3,6,9),true,(24839/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[20, 187, 18, 155, 154, 153, 152],⟨areaIndex (5,1,9),true,(6411/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[193, 181, 9, 156, 155, 154, 153],⟨areaIndex (6,7,9),true,(50651/500000)⟩⟩,
    ⟨.polynomial 1,[7, 212, 190],⟨areaIndex (0,3,8),true,(218609/500000)⟩⟩, ⟨.polynomial 71,[227, 19, 185],⟨areaIndex (0,4,1),true,(303773/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(303773/1000000)⟩, ⟨areaIndex (0,3,8),true,(218609/500000)⟩, ⟨areaIndex (6,7,9),true,(50651/500000)⟩,
    ⟨areaIndex (5,1,9),true,(6411/62500)⟩, ⟨areaIndex (3,6,9),true,(24839/200000)⟩, ⟨areaIndex (2,6,9),true,(46783/250000)⟩,
    ⟨areaIndex (4,7,9),true,(145239/1000000)⟩, ⟨areaIndex (3,7,9),true,(1039/6250)⟩, ⟨areaIndex (5,7,9),true,(3863/40000)⟩,
    ⟨areaIndex (0,3,9),true,(125609/500000)⟩, ⟨areaIndex (6,8,9),true,(21149/200000)⟩, ⟨areaIndex (2,4,9),true,(148447/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 42,[227, 216, 15],⟨areaIndex (0,4,8),true,(77411/200000)⟩⟩, ⟨.polynomial 43,[228, 216, 7],⟨areaIndex (0,4,9),true,(331239/1000000)⟩⟩,
    ⟨.polynomial 45,[34, 218, 23],⟨areaIndex (0,1,8),true,(360839/1000000)⟩⟩, ⟨.polynomial 72,[35, 218, 177],⟨areaIndex (0,1,9),true,(29157/100000)⟩⟩,
    ⟨.polynomial 83,[222, 220, 16],⟨areaIndex (0,6,8),true,(154721/500000)⟩⟩, ⟨.polynomial 46,[16, 212, 23],⟨areaIndex (2,4,8),true,(176221/500000)⟩⟩,
    ⟨.polynomial 48,[11, 213, 16],⟨areaIndex (2,6,8),true,(385877/1000000)⟩⟩, ⟨.polynomial 2,[172, 32, 197],⟨areaIndex (3,5,6),false,(637051/1000000)⟩⟩,
    ⟨.polynomial 74,[173, 36, 207],⟨areaIndex (4,5,7),false,(139509/250000)⟩⟩, ⟨.polynomial 49,[211, 201, 27],⟨areaIndex (3,4,8),true,(59399/200000)⟩⟩,
    ⟨.polynomial 75,[172, 44, 23],⟨areaIndex (3,5,7),false,(104739/500000)⟩⟩, ⟨.polynomial 75,[173, 210, 45],⟨areaIndex (5,7,8),false,(154081/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(154081/500000)⟩, ⟨areaIndex (3,5,7),false,(104739/500000)⟩, ⟨areaIndex (3,4,8),true,(59399/200000)⟩,
    ⟨areaIndex (4,5,7),false,(139509/250000)⟩, ⟨areaIndex (3,5,6),false,(637051/1000000)⟩, ⟨areaIndex (2,6,8),true,(385877/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(176221/500000)⟩, ⟨areaIndex (0,6,8),true,(154721/500000)⟩, ⟨areaIndex (0,1,9),true,(29157/100000)⟩,
    ⟨areaIndex (0,1,8),true,(360839/1000000)⟩, ⟨areaIndex (0,4,9),true,(331239/1000000)⟩, ⟨areaIndex (0,4,8),true,(77411/200000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 3,[174, 204, 29],⟨areaIndex (3,5,9),false,(477801/1000000)⟩⟩, ⟨.polynomial 4,[174, 205, 29],⟨areaIndex (3,1,9),false,(529863/1000000)⟩⟩,
    ⟨.polynomial 52,[18, 206, 24],⟨areaIndex (3,6,8),true,(16147/50000)⟩⟩, ⟨.polynomial 53,[22, 207, 187],⟨areaIndex (3,7,8),true,(4403/12500)⟩⟩,
    ⟨.polynomial 54,[202, 199, 30],⟨areaIndex (4,1,8),true,(160151/500000)⟩⟩, ⟨.polynomial 76,[255, 14, 253, 18, 188],⟨areaIndex (0,3,1),true,(7871/62500)⟩⟩,
    ⟨.polynomial 77,[18, 233, 245, 14, 139],⟨areaIndex (0,1,7),true,(53643/500000)⟩⟩, ⟨.polynomial 58,[1, 217, 20, 43, 180],⟨areaIndex (0,3,5),true,(166599/1000000)⟩⟩,
    ⟨.polynomial 59,[226, 4, 183, 9, 182],⟨areaIndex (3,4,7),true,(57509/250000)⟩⟩, ⟨.polynomial 78,[227, 205, 0, 211, 12],⟨areaIndex (3,4,6),true,(38499/250000)⟩⟩,
    ⟨.polynomial 20,[2, 213, 246, 228, 191],⟨areaIndex (3,5,1),true,(105727/1000000)⟩⟩, ⟨.polynomial 60,[229, 40, 166, 211, 185],⟨areaIndex (4,5,9),true,(153873/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(153873/500000)⟩, ⟨areaIndex (3,5,1),true,(105727/1000000)⟩, ⟨areaIndex (3,4,6),true,(38499/250000)⟩,
    ⟨areaIndex (3,4,7),true,(57509/250000)⟩, ⟨areaIndex (0,3,5),true,(166599/1000000)⟩, ⟨areaIndex (0,1,7),true,(53643/500000)⟩,
    ⟨areaIndex (0,3,1),true,(7871/62500)⟩, ⟨areaIndex (4,1,8),true,(160151/500000)⟩, ⟨areaIndex (3,7,8),true,(4403/12500)⟩,
    ⟨areaIndex (3,6,8),true,(16147/50000)⟩, ⟨areaIndex (3,1,9),false,(529863/1000000)⟩, ⟨areaIndex (3,5,9),false,(477801/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 21,[1, 202, 222, 205, 16],⟨areaIndex (5,1,8),true,(29187/250000)⟩⟩, ⟨.polynomial 22,[12, 13, 224, 42, 223],⟨areaIndex (5,7,9),false,(9393/50000)⟩⟩,
    ⟨.polynomial 23,[45, 42, 223, 200, 12],⟨areaIndex (1,7,8),true,(84517/500000)⟩⟩, ⟨.polynomial 79,[226, 0, 11, 207, 15],⟨areaIndex (3,1,7),true,(78657/500000)⟩⟩,
    ⟨.polynomial 84,[208, 30, 207, 202, 2],⟨areaIndex (1,6,7),true,(96189/1000000)⟩⟩, ⟨.polynomial 80,[28, 236, 243, 23, 200],⟨areaIndex (4,8,9),true,(23339/200000)⟩⟩,
    ⟨.polynomial 85,[25, 237, 244, 23, 201],⟨areaIndex (6,8,9),true,(27431/250000)⟩⟩, ⟨.polynomial 64,[28, 223, 245, 228, 201],⟨areaIndex (1,8,9),true,(88949/500000)⟩⟩,
    ⟨.polynomial 27,[22, 45, 16, 220, 194],⟨areaIndex (4,7,8),true,(206347/1000000)⟩⟩, ⟨.polynomial 29,[230, 211, 18, 8, 195],⟨areaIndex (1,6,8),true,(2124/15625)⟩⟩,
    ⟨.polynomial 30,[232, 7, 18, 9, 195],⟨areaIndex (5,7,8),true,(198007/1000000)⟩⟩, ⟨.polynomial 32,[33, 227, 249, 237, 195],⟨areaIndex (0,3,9),true,(254543/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(254543/1000000)⟩, ⟨areaIndex (5,7,8),true,(198007/1000000)⟩, ⟨areaIndex (1,6,8),true,(2124/15625)⟩,
    ⟨areaIndex (4,7,8),true,(206347/1000000)⟩, ⟨areaIndex (1,8,9),true,(88949/500000)⟩, ⟨areaIndex (6,8,9),true,(27431/250000)⟩,
    ⟨areaIndex (4,8,9),true,(23339/200000)⟩, ⟨areaIndex (1,6,7),true,(96189/1000000)⟩, ⟨areaIndex (3,1,7),true,(78657/500000)⟩,
    ⟨areaIndex (1,7,8),true,(84517/500000)⟩, ⟨areaIndex (5,7,9),false,(9393/50000)⟩, ⟨areaIndex (5,1,8),true,(29187/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 82,[179, 210, 43, 39, 22],⟨areaIndex (5,7,9),true,(98623/1000000)⟩⟩, ⟨.polynomial 37,[180, 209, 229, 0, 146],⟨areaIndex (3,7,9),true,(166957/1000000)⟩⟩,
    ⟨.polynomial 69,[14, 210, 8, 1, 147],⟨areaIndex (4,7,9),true,(150977/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[17, 24, 198, 197, 196, 195],⟨areaIndex (3,6,9),true,(130073/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[201, 23, 199, 198, 197, 196],⟨areaIndex (1,8,9),false,(34543/125000)⟩⟩, ⟨.polynomial 1,[5, 255, 233],⟨areaIndex (0,3,8),true,(440543/1000000)⟩⟩,
    ⟨.polynomial 43,[269, 257, 3],⟨areaIndex (0,4,9),true,(336977/1000000)⟩⟩, ⟨.polynomial 45,[24, 259, 16],⟨areaIndex (0,1,8),true,(9233/25000)⟩⟩,
    ⟨.polynomial 72,[25, 259, 218],⟨areaIndex (0,1,9),true,(146643/500000)⟩⟩, ⟨.polynomial 2,[210, 23, 235],⟨areaIndex (3,5,6),false,(624353/1000000)⟩⟩,
    ⟨.polynomial 74,[211, 25, 245],⟨areaIndex (4,5,7),false,(548313/1000000)⟩⟩, ⟨.polynomial 75,[209, 31, 12],⟨areaIndex (3,5,7),false,(40381/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(40381/200000)⟩, ⟨areaIndex (4,5,7),false,(548313/1000000)⟩, ⟨areaIndex (3,5,6),false,(624353/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(146643/500000)⟩, ⟨areaIndex (0,1,8),true,(9233/25000)⟩, ⟨areaIndex (0,4,9),true,(336977/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(440543/1000000)⟩, ⟨areaIndex (1,8,9),false,(34543/125000)⟩, ⟨areaIndex (3,6,9),true,(130073/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(150977/1000000)⟩, ⟨areaIndex (3,7,9),true,(166957/1000000)⟩, ⟨areaIndex (5,7,9),true,(98623/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 75,[210, 247, 32],⟨areaIndex (5,7,8),false,(9591/31250)⟩⟩, ⟨.polynomial 86,[210, 21, 33],⟨areaIndex (1,7,8),false,(290583/1000000)⟩⟩,
    ⟨.polynomial 4,[211, 242, 18],⟨areaIndex (3,1,9),false,(529239/1000000)⟩⟩, ⟨.polynomial 87,[23, 13, 225],⟨areaIndex (3,1,9),true,(417271/1000000)⟩⟩,
    ⟨.polynomial 52,[12, 244, 21],⟨areaIndex (3,6,8),true,(332797/1000000)⟩⟩, ⟨.polynomial 53,[15, 245, 225],⟨areaIndex (3,7,8),true,(352957/1000000)⟩⟩,
    ⟨.polynomial 88,[240, 238, 25],⟨areaIndex (4,1,7),true,(282189/1000000)⟩⟩, ⟨.polynomial 54,[241, 238, 21],⟨areaIndex (4,1,8),true,(20121/62500)⟩⟩,
    ⟨.polynomial 76,[294, 12, 292, 14, 227],⟨areaIndex (0,3,1),true,(127799/1000000)⟩⟩, ⟨.polynomial 58,[0, 255, 15, 34, 218],⟨areaIndex (0,3,5),true,(84529/500000)⟩⟩,
    ⟨.polynomial 59,[264, 4, 221, 10, 220],⟨areaIndex (3,4,7),true,(234131/1000000)⟩⟩, ⟨.polynomial 78,[265, 243, 0, 249, 12],⟨areaIndex (3,4,6),true,(157421/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(157421/1000000)⟩, ⟨areaIndex (3,4,7),true,(234131/1000000)⟩, ⟨areaIndex (0,3,5),true,(84529/500000)⟩,
    ⟨areaIndex (0,3,1),true,(127799/1000000)⟩, ⟨areaIndex (4,1,8),true,(20121/62500)⟩, ⟨areaIndex (4,1,7),true,(282189/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(352957/1000000)⟩, ⟨areaIndex (3,6,8),true,(332797/1000000)⟩, ⟨areaIndex (3,1,9),true,(417271/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(529239/1000000)⟩, ⟨areaIndex (1,7,8),false,(290583/1000000)⟩, ⟨areaIndex (5,7,8),false,(9591/31250)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 20,[2, 251, 284, 266, 229],⟨areaIndex (3,5,1),true,(10603/100000)⟩⟩, ⟨.polynomial 21,[0, 239, 259, 242, 15],⟨areaIndex (5,1,8),true,(119167/1000000)⟩⟩,
    ⟨.polynomial 89,[5, 236, 17, 34, 11],⟨areaIndex (0,1,7),true,(21927/200000)⟩⟩, ⟨.polynomial 23,[35, 31, 260, 237, 12],⟨areaIndex (1,7,8),true,(174831/1000000)⟩⟩,
    ⟨.polynomial 79,[263, 0, 10, 244, 15],⟨areaIndex (3,1,7),true,(159929/1000000)⟩⟩, ⟨.polynomial 90,[10, 237, 32, 239, 15],⟨areaIndex (4,7,9),true,(78177/500000)⟩⟩,
    ⟨.polynomial 29,[263, 244, 13, 4, 228],⟨areaIndex (1,6,8),true,(17317/125000)⟩⟩, ⟨.polynomial 30,[265, 3, 13, 5, 228],⟨areaIndex (5,7,8),true,(204207/1000000)⟩⟩,
    ⟨.polynomial 32,[25, 260, 282, 270, 228],⟨areaIndex (0,3,9),true,(128993/500000)⟩⟩, ⟨.polynomial 34,[24, 261, 283, 17, 223],⟨areaIndex (1,8,9),true,(45207/250000)⟩⟩,
    ⟨.polynomial 91,[18, 242, 262, 244, 29],⟨areaIndex (3,7,9),true,(6869/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[232, 15, 230, 229, 228, 227],⟨areaIndex (1,8,9),false,(137949/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(137949/500000)⟩, ⟨areaIndex (3,7,9),true,(6869/40000)⟩, ⟨areaIndex (1,8,9),true,(45207/250000)⟩,
    ⟨areaIndex (0,3,9),true,(128993/500000)⟩, ⟨areaIndex (5,7,8),true,(204207/1000000)⟩, ⟨areaIndex (1,6,8),true,(17317/125000)⟩,
    ⟨areaIndex (4,7,9),true,(78177/500000)⟩, ⟨areaIndex (3,1,7),true,(159929/1000000)⟩, ⟨areaIndex (1,7,8),true,(174831/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(21927/200000)⟩, ⟨areaIndex (5,1,8),true,(119167/1000000)⟩, ⟨areaIndex (3,5,1),true,(10603/100000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 1,[3, 286, 264],⟨areaIndex (0,3,8),true,(221993/500000)⟩⟩, ⟨.polynomial 43,[300, 288, 7],⟨areaIndex (0,4,9),true,(171177/500000)⟩⟩,
    ⟨.polynomial 45,[11, 290, 10],⟨areaIndex (0,1,8),true,(188733/500000)⟩⟩, ⟨.polynomial 72,[12, 290, 249],⟨areaIndex (0,1,9),true,(59127/200000)⟩⟩,
    ⟨.polynomial 2,[241, 16, 266],⟨areaIndex (3,5,6),false,(9702/15625)⟩⟩, ⟨.polynomial 74,[242, 18, 276],⟨areaIndex (4,5,7),false,(272109/500000)⟩⟩,
    ⟨.polynomial 75,[240, 24, 10],⟨areaIndex (3,5,7),false,(48747/250000)⟩⟩, ⟨.polynomial 75,[241, 278, 11],⟨areaIndex (3,7,8),false,(90989/200000)⟩⟩,
    ⟨.polynomial 75,[242, 279, 26],⟨areaIndex (5,7,8),false,(61239/200000)⟩⟩, ⟨.polynomial 4,[242, 273, 11],⟨areaIndex (3,1,9),false,(526309/1000000)⟩⟩,
    ⟨.polynomial 87,[17, 11, 256],⟨areaIndex (3,1,9),true,(212327/500000)⟩⟩, ⟨.polynomial 53,[12, 275, 255],⟨areaIndex (3,7,8),true,(14309/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14309/40000)⟩, ⟨areaIndex (3,1,9),true,(212327/500000)⟩, ⟨areaIndex (3,1,9),false,(526309/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(61239/200000)⟩, ⟨areaIndex (3,7,8),false,(90989/200000)⟩, ⟨areaIndex (3,5,7),false,(48747/250000)⟩,
    ⟨areaIndex (4,5,7),false,(272109/500000)⟩, ⟨areaIndex (3,5,6),false,(9702/15625)⟩, ⟨areaIndex (0,1,9),true,(59127/200000)⟩,
    ⟨areaIndex (0,1,8),true,(188733/500000)⟩, ⟨areaIndex (0,4,9),true,(171177/500000)⟩, ⟨areaIndex (0,3,8),true,(221993/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 53,[4, 276, 256],⟨areaIndex (3,7,9),false,(53789/200000)⟩⟩, ⟨.polynomial 54,[271, 268, 18],⟨areaIndex (4,1,8),true,(40567/125000)⟩⟩,
    ⟨.polynomial 76,[324, 11, 322, 13, 257],⟨areaIndex (0,3,1),true,(32407/250000)⟩⟩, ⟨.polynomial 58,[0, 285, 14, 26, 248],⟨areaIndex (0,3,5),true,(171267/1000000)⟩⟩,
    ⟨.polynomial 59,[294, 4, 251, 9, 250],⟨areaIndex (3,4,7),true,(241667/1000000)⟩⟩, ⟨.polynomial 78,[295, 273, 0, 279, 11],⟨areaIndex (3,4,6),true,(159893/1000000)⟩⟩,
    ⟨.polynomial 20,[2, 281, 314, 296, 259],⟨areaIndex (3,5,1),true,(106301/1000000)⟩⟩, ⟨.polynomial 21,[0, 269, 289, 272, 14],⟨areaIndex (5,1,8),true,(23973/200000)⟩⟩,
    ⟨.polynomial 89,[5, 266, 16, 27, 10],⟨areaIndex (0,1,7),true,(112739/1000000)⟩⟩, ⟨.polynomial 23,[28, 23, 290, 267, 11],⟨areaIndex (1,7,8),true,(177579/1000000)⟩⟩,
    ⟨.polynomial 79,[293, 0, 10, 274, 13],⟨areaIndex (3,1,7),true,(81293/500000)⟩⟩, ⟨.polynomial 92,[0, 267, 11, 269, 10],⟨areaIndex (1,7,8),true,(179921/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(179921/1000000)⟩, ⟨areaIndex (3,1,7),true,(81293/500000)⟩, ⟨areaIndex (1,7,8),true,(177579/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(112739/1000000)⟩, ⟨areaIndex (5,1,8),true,(23973/200000)⟩, ⟨areaIndex (3,5,1),true,(106301/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(159893/1000000)⟩, ⟨areaIndex (3,4,7),true,(241667/1000000)⟩, ⟨areaIndex (0,3,5),true,(171267/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(32407/250000)⟩, ⟨areaIndex (4,1,8),true,(40567/125000)⟩, ⟨areaIndex (3,7,9),false,(53789/200000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 30,[294, 0, 12, 4, 257],⟨areaIndex (5,7,8),true,(52411/250000)⟩⟩, ⟨.polynomial 32,[23, 289, 311, 299, 257],⟨areaIndex (0,3,9),true,(65303/250000)⟩⟩,
    ⟨.polynomial 34,[22, 290, 312, 15, 252],⟨areaIndex (1,8,9),true,(22913/125000)⟩⟩, ⟨.polynomial 91,[16, 271, 291, 273, 27],⟨areaIndex (3,7,9),true,(174491/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[261, 14, 259, 258, 257, 256],⟨areaIndex (1,8,9),false,(275189/1000000)⟩⟩, ⟨.polynomial 1,[3, 315, 293],⟨areaIndex (0,3,8),true,(111803/250000)⟩⟩,
    ⟨.polynomial 45,[9, 318, 6],⟨areaIndex (0,1,8),true,(19283/50000)⟩⟩, ⟨.polynomial 72,[10, 318, 277],⟨areaIndex (0,1,9),true,(298739/1000000)⟩⟩,
    ⟨.polynomial 2,[269, 14, 294],⟨areaIndex (3,5,6),false,(77307/125000)⟩⟩, ⟨.polynomial 75,[267, 304, 8],⟨areaIndex (3,7,8),false,(112377/250000)⟩⟩,
    ⟨.polynomial 75,[268, 305, 22],⟨areaIndex (5,7,8),false,(301427/1000000)⟩⟩, ⟨.polynomial 4,[24, 299, 8],⟨areaIndex (3,1,8),true,(350479/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(350479/500000)⟩, ⟨areaIndex (5,7,8),false,(301427/1000000)⟩, ⟨areaIndex (3,7,8),false,(112377/250000)⟩,
    ⟨areaIndex (3,5,6),false,(77307/125000)⟩, ⟨areaIndex (0,1,9),true,(298739/1000000)⟩, ⟨areaIndex (0,1,8),true,(19283/50000)⟩,
    ⟨areaIndex (0,3,8),true,(111803/250000)⟩, ⟨areaIndex (1,8,9),false,(275189/1000000)⟩, ⟨areaIndex (3,7,9),true,(174491/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(22913/125000)⟩, ⟨areaIndex (0,3,9),true,(65303/250000)⟩, ⟨areaIndex (5,7,8),true,(52411/250000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 4,[269, 300, 9],⟨areaIndex (3,1,9),false,(523833/1000000)⟩⟩, ⟨.polynomial 87,[14, 9, 283],⟨areaIndex (3,1,9),true,(430077/1000000)⟩⟩,
    ⟨.polynomial 53,[10, 302, 282],⟨areaIndex (3,7,8),true,(360491/1000000)⟩⟩, ⟨.polynomial 53,[5, 303, 283],⟨areaIndex (3,7,9),false,(65877/250000)⟩⟩,
    ⟨.polynomial 76,[350, 9, 348, 10, 283],⟨areaIndex (0,3,1),true,(13143/100000)⟩⟩, ⟨.polynomial 58,[0, 311, 11, 22, 274],⟨areaIndex (0,3,5),true,(173409/1000000)⟩⟩,
    ⟨.polynomial 20,[0, 305, 338, 320, 283],⟨areaIndex (3,5,1),true,(26641/250000)⟩⟩, ⟨.polynomial 21,[0, 293, 313, 296, 10],⟨areaIndex (5,1,8),true,(1881/15625)⟩⟩,
    ⟨.polynomial 23,[21, 17, 8, 290, 7],⟨areaIndex (1,7,8),true,(181339/1000000)⟩⟩, ⟨.polynomial 79,[316, 0, 6, 297, 10],⟨areaIndex (3,1,7),true,(41793/250000)⟩⟩,
    ⟨.polynomial 92,[0, 290, 7, 292, 6],⟨areaIndex (1,7,8),true,(46557/250000)⟩⟩, ⟨.polynomial 30,[317, 0, 8, 3, 280],⟨areaIndex (5,7,8),true,(107881/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(107881/500000)⟩, ⟨areaIndex (1,7,8),true,(46557/250000)⟩, ⟨areaIndex (3,1,7),true,(41793/250000)⟩,
    ⟨areaIndex (1,7,8),true,(181339/1000000)⟩, ⟨areaIndex (5,1,8),true,(1881/15625)⟩, ⟨areaIndex (3,5,1),true,(26641/250000)⟩,
    ⟨areaIndex (0,3,5),true,(173409/1000000)⟩, ⟨areaIndex (0,3,1),true,(13143/100000)⟩, ⟨areaIndex (3,7,9),false,(65877/250000)⟩,
    ⟨areaIndex (3,7,8),true,(360491/1000000)⟩, ⟨areaIndex (3,1,9),true,(430077/1000000)⟩, ⟨areaIndex (3,1,9),false,(523833/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 34,[16, 312, 334, 10, 274],⟨areaIndex (1,8,9),true,(92737/500000)⟩⟩, ⟨.polynomial 91,[11, 293, 313, 295, 20],⟨areaIndex (3,7,9),true,(176773/1000000)⟩⟩,
    ⟨.polynomial 75,[284, 321, 2],⟨areaIndex (3,7,8),false,(44339/100000)⟩⟩, ⟨.polynomial 75,[285, 322, 12],⟨areaIndex (5,7,8),false,(298661/1000000)⟩⟩,
    ⟨.polynomial 86,[6, 13, 5],⟨areaIndex (3,1,8),true,(713891/1000000)⟩⟩, ⟨.polynomial 86,[286, 7, 14],⟨areaIndex (1,7,8),false,(136237/500000)⟩⟩,
    ⟨.polynomial 4,[287, 318, 5],⟨areaIndex (3,1,9),false,(521663/1000000)⟩⟩, ⟨.polynomial 87,[9, 5, 301],⟨areaIndex (3,1,9),true,(87389/200000)⟩⟩,
    ⟨.polynomial 53,[6, 320, 300],⟨areaIndex (3,7,8),true,(362773/1000000)⟩⟩, ⟨.polynomial 53,[6, 321, 301],⟨areaIndex (3,7,9),false,(25739/100000)⟩⟩,
    ⟨.polynomial 23,[12, 9, 5, 304, 3],⟨areaIndex (1,7,8),true,(93353/500000)⟩⟩, ⟨.polynomial 79,[330, 0, 2, 311, 7],⟨areaIndex (3,1,7),true,(85551/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,1,7),true,(85551/500000)⟩, ⟨areaIndex (1,7,8),true,(93353/500000)⟩, ⟨areaIndex (3,7,9),false,(25739/100000)⟩,
    ⟨areaIndex (3,7,8),true,(362773/1000000)⟩, ⟨areaIndex (3,1,9),true,(87389/200000)⟩, ⟨areaIndex (3,1,9),false,(521663/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(136237/500000)⟩, ⟨areaIndex (3,1,8),true,(713891/1000000)⟩, ⟨areaIndex (5,7,8),false,(298661/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(44339/100000)⟩, ⟨areaIndex (3,7,9),true,(176773/1000000)⟩, ⟨areaIndex (1,8,9),true,(92737/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 92,[0, 304, 3, 306, 6],⟨areaIndex (3,7,9),true,(9111/50000)⟩⟩, ⟨.polynomial 92,[1, 305, 4, 307, 3],⟨areaIndex (1,7,8),true,(192899/1000000)⟩⟩,
    ⟨.polynomial 91,[6, 306, 326, 308, 4],⟨areaIndex (1,8,9),true,(191479/1000000)⟩⟩, ⟨.polynomial 75,[297, 334, 6],⟨areaIndex (5,7,8),false,(296379/1000000)⟩⟩,
    ⟨.polynomial 86,[4, 7, 2],⟨areaIndex (3,1,8),true,(363387/500000)⟩⟩, ⟨.polynomial 86,[298, 5, 3],⟨areaIndex (3,7,8),false,(54517/125000)⟩⟩,
    ⟨.polynomial 86,[299, 6, 9],⟨areaIndex (1,7,8),false,(133131/500000)⟩⟩, ⟨.polynomial 4,[300, 331, 4],⟨areaIndex (3,1,9),false,(257829/500000)⟩⟩,
    ⟨.polynomial 87,[8, 7, 314],⟨areaIndex (3,1,9),true,(223161/500000)⟩⟩, ⟨.polynomial 53,[8, 333, 313],⟨areaIndex (3,7,8),true,(18411/50000)⟩⟩,
    ⟨.polynomial 53,[4, 334, 314],⟨areaIndex (3,7,9),false,(31267/125000)⟩⟩, ⟨.polynomial 23,[11, 8, 6, 317, 3],⟨areaIndex (1,7,8),true,(19461/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(19461/100000)⟩, ⟨areaIndex (3,7,9),false,(31267/125000)⟩, ⟨areaIndex (3,7,8),true,(18411/50000)⟩,
    ⟨areaIndex (3,1,9),true,(223161/500000)⟩, ⟨areaIndex (3,1,9),false,(257829/500000)⟩, ⟨areaIndex (1,7,8),false,(133131/500000)⟩,
    ⟨areaIndex (3,7,8),false,(54517/125000)⟩, ⟨areaIndex (3,1,8),true,(363387/500000)⟩, ⟨areaIndex (5,7,8),false,(296379/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(191479/1000000)⟩, ⟨areaIndex (1,7,8),true,(192899/1000000)⟩, ⟨areaIndex (3,7,9),true,(9111/50000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 79,[343, 0, 2, 324, 8],⟨areaIndex (3,1,7),true,(5519/31250)⟩⟩, ⟨.polynomial 92,[0, 317, 3, 319, 6],⟨areaIndex (3,7,9),true,(190297/1000000)⟩⟩,
    ⟨.polynomial 92,[1, 318, 4, 320, 3],⟨areaIndex (1,7,8),true,(40513/200000)⟩⟩, ⟨.polynomial 91,[6, 319, 339, 321, 4],⟨areaIndex (1,8,9),true,(100259/500000)⟩⟩,
    ⟨.polynomial 93,[314, 355, 0],⟨areaIndex (2,1,9),false,(40673/62500)⟩⟩, ⟨.polynomial 75,[311, 348, 7],⟨areaIndex (5,7,8),false,(72733/250000)⟩⟩,
    ⟨.polynomial 86,[5, 8, 3],⟨areaIndex (3,1,8),true,(747393/1000000)⟩⟩, ⟨.polynomial 86,[312, 6, 4],⟨areaIndex (3,7,8),false,(105241/250000)⟩⟩,
    ⟨.polynomial 86,[313, 7, 10],⟨areaIndex (1,7,8),false,(255309/1000000)⟩⟩, ⟨.polynomial 4,[314, 345, 5],⟨areaIndex (3,1,9),false,(506619/1000000)⟩⟩,
    ⟨.polynomial 87,[9, 8, 328],⟨areaIndex (3,1,9),true,(91981/200000)⟩⟩, ⟨.polynomial 53,[9, 347, 327],⟨areaIndex (3,7,8),true,(376297/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(376297/1000000)⟩, ⟨areaIndex (3,1,9),true,(91981/200000)⟩, ⟨areaIndex (3,1,9),false,(506619/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(255309/1000000)⟩, ⟨areaIndex (3,7,8),false,(105241/250000)⟩, ⟨areaIndex (3,1,8),true,(747393/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(72733/250000)⟩, ⟨areaIndex (2,1,9),false,(40673/62500)⟩, ⟨areaIndex (1,8,9),true,(100259/500000)⟩,
    ⟨areaIndex (1,7,8),true,(40513/200000)⟩, ⟨areaIndex (3,7,9),true,(190297/1000000)⟩, ⟨areaIndex (3,1,7),true,(5519/31250)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 53,[4, 348, 328],⟨areaIndex (3,7,9),false,(58741/250000)⟩⟩, ⟨.polynomial 23,[12, 9, 6, 331, 3],⟨areaIndex (1,7,8),true,(207099/1000000)⟩⟩,
    ⟨.polynomial 79,[357, 0, 2, 338, 8],⟨areaIndex (3,1,7),true,(186489/1000000)⟩⟩, ⟨.polynomial 92,[0, 331, 3, 333, 6],⟨areaIndex (3,7,9),true,(102501/500000)⟩⟩,
    ⟨.polynomial 92,[1, 332, 4, 334, 3],⟨areaIndex (1,7,8),true,(222753/1000000)⟩⟩, ⟨.polynomial 94,[374, 13, 368, 10, 327],⟨areaIndex (3,8,9),true,(93357/1000000)⟩⟩,
    ⟨.polynomial 95,[11, 334, 0, 1, 10],⟨areaIndex (1,8,9),true,(42903/200000)⟩⟩, ⟨.polynomial 96,[375, 0, 370, 8, 14],⟨areaIndex (3,8,9),true,(4819/50000)⟩⟩,
    ⟨.polynomial 91,[9, 336, 0, 338, 7],⟨areaIndex (1,8,9),true,(11009/50000)⟩⟩, ⟨.polynomial 4,[326, 1, 0],⟨areaIndex (3,1,9),false,(483577/1000000)⟩⟩,
    ⟨.polynomial 87,[7, 6, 340],⟨areaIndex (3,1,9),true,(484491/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(484491/1000000)⟩, ⟨areaIndex (3,1,9),false,(483577/1000000)⟩, ⟨areaIndex (1,8,9),true,(11009/50000)⟩,
    ⟨areaIndex (3,8,9),true,(4819/50000)⟩, ⟨areaIndex (1,8,9),true,(42903/200000)⟩, ⟨areaIndex (3,8,9),true,(93357/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(222753/1000000)⟩, ⟨areaIndex (3,7,9),true,(102501/500000)⟩, ⟨areaIndex (3,1,7),true,(186489/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(207099/1000000)⟩, ⟨areaIndex (3,7,9),false,(58741/250000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,1,9)) (low := (484491/1000000)) (high := (483577/1000000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpmmmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
