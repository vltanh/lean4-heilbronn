module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmppmppm

/-! Scalar-area row `rmmpmpmmppmppm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmppmppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,9),false,(32733382129/63136492375)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩,
    ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(279/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩,
    ⟨areaIndex (5,1,8),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(279/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,9) true ((32733382129/63136492375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC039 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,5,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,1,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,0,2,7,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨5,3,1,6,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨5,3,6,8,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,0,2,3,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,0,3,5,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,0,5,1,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,0,3,1,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,3,5,1,6⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.quad (0,9,8,4) [6] true)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,4,6) [9] false)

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

def terms38 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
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
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel39 : Relation := (.fan (0,4,1) 7)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (0,4,8) 6)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (0,1,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,5,1) 7)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (3,5,9) 6)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (3,1,8) 7)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (3,1,9) 7)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (3,6,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (3,7,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (5,1,8) 6)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.fan (5,1,9) 6)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.fan (5,7,8) 6)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨3,0,1,8,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨4,3,5,1,7⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨5,3,4,6,9⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨1,3,6,8,9⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨6,0,5,1,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨6,4,5,1,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨7,3,5,1,9⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨8,3,1,6,7⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (0,1,8) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (2,4,8) 9)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.fan (3,1,6) 7)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨1,0,2,3,5⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨1,3,5,7,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.fan (3,4,8) 9)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨6,4,5,7,8⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,0,5,1,6⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.plucker ⟨3,5,1,7,9⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨7,3,1,8,9⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨8,0,3,1,7⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [6] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    clause38_holds p hs,
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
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
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 62, 44],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[19, 67, 65],⟨areaIndex (5,1,7),false,(12727/40000)⟩⟩,
    ⟨.polynomial 2,[12, 46, 32],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 3,[12, 47, 28],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 4,[79, 60, 78, 61, 18],⟨areaIndex (0,2,5),true,(150783/1000000)⟩⟩, ⟨.polynomial 5,[81, 51, 78, 66, 24],⟨areaIndex (2,3,1),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 6,[79, 55, 78, 57, 15],⟨areaIndex (0,3,5),true,(44487/250000)⟩⟩, ⟨.polynomial 7,[1, 56, 68, 58, 16],⟨areaIndex (2,3,5),true,(147549/1000000)⟩⟩,
    ⟨.polynomial 8,[62, 57, 20, 19, 17],⟨areaIndex (3,4,5),true,(339417/1000000)⟩⟩, ⟨.polynomial 9,[0, 53, 61, 58, 21],⟨areaIndex (3,5,9),true,(281841/1000000)⟩⟩,
    ⟨.polynomial 10,[64, 54, 62, 56, 22],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 11,[6, 43, 77, 67, 28],⟨areaIndex (2,5,7),true,(8141/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(8141/62500)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩, ⟨areaIndex (3,5,9),true,(281841/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(339417/1000000)⟩, ⟨areaIndex (2,3,5),true,(147549/1000000)⟩, ⟨areaIndex (0,3,5),true,(44487/250000)⟩,
    ⟨areaIndex (2,3,1),true,(132727/1000000)⟩, ⟨areaIndex (0,2,5),true,(150783/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (5,1,7),false,(12727/40000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[5, 55, 79, 3, 23],⟨areaIndex (0,4,5),true,(90297/500000)⟩⟩, ⟨.polynomial 13,[6, 49, 80, 62, 30],⟨areaIndex (3,5,1),true,(297231/1000000)⟩⟩,
    ⟨.polynomial 14,[6, 46, 2, 63, 29],⟨areaIndex (3,5,7),true,(29357/200000)⟩⟩, ⟨.polynomial 15,[1, 48, 65, 50, 12],⟨areaIndex (5,1,6),true,(18931/200000)⟩⟩,
    ⟨.polynomial 16,[66, 46, 65, 49, 13],⟨areaIndex (5,6,8),true,(64639/500000)⟩⟩, ⟨.polynomial 17,[92, 63, 80, 11, 31],⟨areaIndex (0,3,1),true,(21513/200000)⟩⟩,
    ⟨.polynomial 18,[0, 54, 85, 64, 29],⟨areaIndex (0,1,8),true,(181523/500000)⟩⟩, ⟨.polynomial 19,[73, 45, 66, 60, 15],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩,
    ⟨.polynomial 20,[67, 45, 66, 46, 16],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩, ⟨.polynomial 21,[87, 47, 85, 52, 19],⟨areaIndex (0,7,9),true,(27183/250000)⟩⟩,
    ⟨.polynomial 22,[91, 66, 84, 75, 28],⟨areaIndex (0,3,8),true,(837/2500)⟩⟩, ⟨.polynomial 23,[0, 59, 4, 72, 32],⟨areaIndex (0,5,8),true,(43163/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(43163/100000)⟩, ⟨areaIndex (0,3,8),true,(837/2500)⟩, ⟨areaIndex (0,7,9),true,(27183/250000)⟩,
    ⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (0,1,8),true,(181523/500000)⟩,
    ⟨areaIndex (0,3,1),true,(21513/200000)⟩, ⟨areaIndex (5,6,8),true,(64639/500000)⟩, ⟨areaIndex (5,1,6),true,(18931/200000)⟩,
    ⟨areaIndex (3,5,7),true,(29357/200000)⟩, ⟨areaIndex (3,5,1),true,(297231/1000000)⟩, ⟨areaIndex (0,4,5),true,(90297/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[0, 68, 86, 73, 43],⟨areaIndex (5,8,9),true,(47459/250000)⟩⟩, ⟨.polynomial 25,[2, 53, 6, 70, 34],⟨areaIndex (0,6,8),true,(2586/15625)⟩⟩,
    ⟨.polynomial 26,[7, 70, 88, 72, 45],⟨areaIndex (1,8,9),true,(17827/100000)⟩⟩, ⟨.polynomial 27,[95, 71, 89, 79, 26],⟨areaIndex (4,8,9),true,(94669/1000000)⟩⟩,
    ⟨.polynomial 28,[88, 0, 83, 80, 36],⟨areaIndex (2,4,9),true,(112601/1000000)⟩⟩, ⟨.polynomial 29,[0, 51, 84, 67, 35],⟨areaIndex (2,7,9),true,(2937/12500)⟩⟩,
    ⟨.polynomial 30,[20, 57, 19, 63, 34],⟨areaIndex (3,6,9),true,(118459/1000000)⟩⟩, ⟨.polynomial 31,[37],⟨areaIndex (0,4,9),true,(147/500)⟩⟩,
    ⟨.polynomial 32,[44],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 33,[45],⟨areaIndex (3,4,6),true,(27/250)⟩⟩,
    ⟨.polynomial 34,[46],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 35,[41],⟨areaIndex (4,7,9),true,(147/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩, ⟨areaIndex (3,4,6),true,(27/250)⟩,
    ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (0,4,9),true,(147/500)⟩, ⟨areaIndex (3,6,9),true,(118459/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(2937/12500)⟩, ⟨areaIndex (2,4,9),true,(112601/1000000)⟩, ⟨areaIndex (4,8,9),true,(94669/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(17827/100000)⟩, ⟨areaIndex (0,6,8),true,(2586/15625)⟩, ⟨areaIndex (5,8,9),true,(47459/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 36,[55, 98],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩, ⟨.polynomial 37,[5, 99],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, true⟩,[49, 45, 43, 41, 40, 39, 38],⟨areaIndex (5,1,9),false,(62837/125000)⟩⟩, ⟨.polynomial 38,[3, 61],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩,
    ⟨.polynomial 0,[2, 102, 84],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩, ⟨.polynomial 39,[111, 105, 21],⟨areaIndex (0,4,1),true,(333343/1000000)⟩⟩,
    ⟨.polynomial 40,[5, 113, 81],⟨areaIndex (0,6,8),false,(392067/1000000)⟩⟩, ⟨.polynomial 40,[6, 114, 17],⟨areaIndex (4,6,8),false,(319563/1000000)⟩⟩,
    ⟨.polynomial 41,[108, 22, 70],⟨areaIndex (0,1,9),true,(73683/250000)⟩⟩, ⟨.polynomial 42,[30, 92, 82],⟨areaIndex (3,5,1),true,(66557/200000)⟩⟩,
    ⟨.polynomial 2,[56, 90, 21],⟨areaIndex (3,5,9),false,(117329/250000)⟩⟩, ⟨.polynomial 43,[97, 16, 80],⟨areaIndex (3,5,9),true,(304459/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(304459/1000000)⟩, ⟨areaIndex (3,5,9),false,(117329/250000)⟩, ⟨areaIndex (3,5,1),true,(66557/200000)⟩,
    ⟨areaIndex (0,1,9),true,(73683/250000)⟩, ⟨areaIndex (4,6,8),false,(319563/1000000)⟩, ⟨areaIndex (0,6,8),false,(392067/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(333343/1000000)⟩, ⟨areaIndex (0,3,8),true,(2091/5000)⟩, ⟨areaIndex (3,7,9),true,(1161/5000)⟩,
    ⟨areaIndex (5,1,9),false,(62837/125000)⟩, ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 44,[57, 95, 27],⟨areaIndex (3,7,8),false,(587961/1000000)⟩⟩, ⟨.polynomial 3,[58, 93, 22],⟨areaIndex (3,1,9),false,(528867/1000000)⟩⟩,
    ⟨.polynomial 45,[97, 10, 76],⟨areaIndex (3,1,9),true,(2091/5000)⟩⟩, ⟨.polynomial 45,[1, 98, 77],⟨areaIndex (3,7,9),false,(342867/1000000)⟩⟩,
    ⟨.polynomial 46,[21, 96, 75],⟨areaIndex (3,6,8),true,(304459/1000000)⟩⟩, ⟨.polynomial 47,[13, 97, 75],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 48,[38, 37, 82],⟨areaIndex (5,1,8),true,(316933/1000000)⟩⟩, ⟨.polynomial 49,[16, 88, 82],⟨areaIndex (5,1,6),false,(39587/125000)⟩⟩,
    ⟨.polynomial 50,[90, 39, 80],⟨areaIndex (5,7,8),true,(157639/500000)⟩⟩, ⟨.polynomial 51,[133, 38, 132, 16, 77],⟨areaIndex (0,3,1),true,(123283/1000000)⟩⟩,
    ⟨.polynomial 52,[45, 32, 129, 34, 21],⟨areaIndex (0,5,6),true,(60573/500000)⟩⟩, ⟨.polynomial 6,[1, 108, 18, 13, 68],⟨areaIndex (0,3,5),true,(280863/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(280863/1000000)⟩, ⟨areaIndex (0,5,6),true,(60573/500000)⟩, ⟨areaIndex (0,3,1),true,(123283/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(157639/500000)⟩, ⟨areaIndex (5,1,6),false,(39587/125000)⟩, ⟨areaIndex (5,1,8),true,(316933/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (3,6,8),true,(304459/1000000)⟩, ⟨areaIndex (3,7,9),false,(342867/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(2091/5000)⟩, ⟨areaIndex (3,1,9),false,(528867/1000000)⟩, ⟨areaIndex (3,7,8),false,(587961/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 53,[2, 6, 19, 107, 69],⟨areaIndex (0,3,7),true,(56521/500000)⟩⟩, ⟨.polynomial 54,[3, 105, 20, 10, 70],⟨areaIndex (0,3,9),true,(46581/200000)⟩⟩,
    ⟨.polynomial 55,[73, 13, 111, 109, 108],⟨areaIndex (3,5,7),false,(428879/1000000)⟩⟩, ⟨.polynomial 56,[21, 121, 134, 122, 84],⟨areaIndex (4,1,6),true,(70757/500000)⟩⟩,
    ⟨.polynomial 57,[31, 44, 29, 107, 77],⟨areaIndex (4,5,7),true,(100329/1000000)⟩⟩, ⟨.polynomial 58,[32, 37, 117, 107, 77],⟨areaIndex (4,5,9),true,(27449/200000)⟩⟩,
    ⟨.polynomial 12,[6, 109, 133, 33, 77],⟨areaIndex (0,4,5),true,(22493/100000)⟩⟩, ⟨.polynomial 59,[7, 10, 133, 116, 84],⟨areaIndex (3,5,7),true,(187047/1000000)⟩⟩,
    ⟨.polynomial 60,[35, 101, 118, 2, 21],⟨areaIndex (4,5,6),true,(21411/200000)⟩⟩, ⟨.polynomial 16,[119, 44, 118, 102, 22],⟨areaIndex (5,6,8),true,(175141/1000000)⟩⟩,
    ⟨.polynomial 18,[12, 15, 137, 116, 81],⟨areaIndex (0,1,8),true,(377757/1000000)⟩⟩, ⟨.polynomial 61,[119, 44, 20, 99, 80],⟨areaIndex (1,6,9),true,(6923/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(6923/62500)⟩, ⟨areaIndex (0,1,8),true,(377757/1000000)⟩, ⟨areaIndex (5,6,8),true,(175141/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(21411/200000)⟩, ⟨areaIndex (3,5,7),true,(187047/1000000)⟩, ⟨areaIndex (0,4,5),true,(22493/100000)⟩,
    ⟨areaIndex (4,5,9),true,(27449/200000)⟩, ⟨areaIndex (4,5,7),true,(100329/1000000)⟩, ⟨areaIndex (4,1,6),true,(70757/500000)⟩,
    ⟨areaIndex (3,5,7),false,(428879/1000000)⟩, ⟨areaIndex (0,3,9),true,(46581/200000)⟩, ⟨areaIndex (0,3,7),true,(56521/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 20,[119, 45, 118, 98, 22],⟨areaIndex (1,7,8),true,(76693/500000)⟩⟩, ⟨.polynomial 62,[14, 101, 138, 3, 30],⟨areaIndex (5,1,6),true,(19171/125000)⟩⟩,
    ⟨.polynomial 63,[40, 98, 21, 114, 30],⟨areaIndex (3,6,7),true,(60017/500000)⟩⟩, ⟨.polynomial 64,[6, 103, 11, 5, 19],⟨areaIndex (4,6,8),true,(54849/500000)⟩⟩,
    ⟨.polynomial 65,[15, 11, 142, 41, 13],⟨areaIndex (0,4,7),true,(14229/125000)⟩⟩, ⟨.polynomial 66,[16, 20, 143, 23, 14],⟨areaIndex (0,7,8),true,(173783/1000000)⟩⟩,
    ⟨.polynomial 67,[43, 104, 125, 42, 26],⟨areaIndex (4,1,7),true,(37811/200000)⟩⟩, ⟨.polynomial 68,[11, 105, 126, 110, 27],⟨areaIndex (5,1,7),true,(126411/1000000)⟩⟩,
    ⟨.polynomial 23,[39, 25, 9, 129, 89],⟨areaIndex (0,5,8),true,(30831/62500)⟩⟩, ⟨.polynomial 24,[0, 125, 143, 130, 100],⟨areaIndex (5,8,9),true,(50059/250000)⟩⟩,
    ⟨.polynomial 25,[41, 110, 11, 29, 91],⟨areaIndex (0,6,8),true,(192347/1000000)⟩⟩, ⟨.polynomial 69,[5, 127, 145, 29, 102],⟨areaIndex (7,8,9),true,(99837/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(99837/1000000)⟩, ⟨areaIndex (0,6,8),true,(192347/1000000)⟩, ⟨areaIndex (5,8,9),true,(50059/250000)⟩,
    ⟨areaIndex (0,5,8),true,(30831/62500)⟩, ⟨areaIndex (5,1,7),true,(126411/1000000)⟩, ⟨areaIndex (4,1,7),true,(37811/200000)⟩,
    ⟨areaIndex (0,7,8),true,(173783/1000000)⟩, ⟨areaIndex (0,4,7),true,(14229/125000)⟩, ⟨areaIndex (4,6,8),true,(54849/500000)⟩,
    ⟨areaIndex (3,6,7),true,(60017/500000)⟩, ⟨areaIndex (5,1,6),true,(19171/125000)⟩, ⟨areaIndex (1,7,8),true,(76693/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 70,[133, 112, 130, 14, 89],⟨areaIndex (3,6,8),true,(157477/500000)⟩⟩, ⟨.polynomial 71,[0, 12, 31, 113, 94],⟨areaIndex (6,7,8),true,(13623/125000)⟩⟩,
    ⟨.polynomial 72,[41, 130, 148, 35, 85],⟨areaIndex (1,8,9),true,(22679/125000)⟩⟩, ⟨.polynomial 73,[147, 51, 57, 139, 35],⟨areaIndex (2,4,9),true,(35869/250000)⟩⟩,
    ⟨.polynomial 74,[140, 4, 132, 52, 94],⟨areaIndex (3,7,9),true,(118151/500000)⟩⟩, ⟨.polynomial 74,[141, 5, 133, 53, 37],⟨areaIndex (4,8,9),true,(4273/40000)⟩⟩,
    ⟨.polynomial 30,[42, 18, 39, 123, 51],⟨areaIndex (3,6,9),true,(72227/500000)⟩⟩, ⟨.polynomial 0,[29, 153, 135],⟨areaIndex (0,3,8),true,(83781/200000)⟩⟩,
    ⟨.polynomial 39,[15, 156, 13],⟨areaIndex (0,4,1),true,(395887/1000000)⟩⟩, ⟨.polynomial 40,[164, 10, 17],⟨areaIndex (0,4,8),true,(79009/200000)⟩⟩,
    ⟨.polynomial 40,[57, 165, 18],⟨areaIndex (0,6,8),false,(375369/1000000)⟩⟩, ⟨.polynomial 40,[58, 166, 12],⟨areaIndex (4,6,8),false,(3659/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(3659/12500)⟩, ⟨areaIndex (0,6,8),false,(375369/1000000)⟩, ⟨areaIndex (0,4,8),true,(79009/200000)⟩,
    ⟨areaIndex (0,4,1),true,(395887/1000000)⟩, ⟨areaIndex (0,3,8),true,(83781/200000)⟩, ⟨areaIndex (3,6,9),true,(72227/500000)⟩,
    ⟨areaIndex (4,8,9),true,(4273/40000)⟩, ⟨areaIndex (3,7,9),true,(118151/500000)⟩, ⟨areaIndex (2,4,9),true,(35869/250000)⟩,
    ⟨areaIndex (1,8,9),true,(22679/125000)⟩, ⟨areaIndex (6,7,8),true,(13623/125000)⟩, ⟨areaIndex (3,6,8),true,(157477/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 1,[162, 160, 16],⟨areaIndex (0,5,1),true,(312411/1000000)⟩⟩, ⟨.polynomial 75,[161, 19, 24],⟨areaIndex (0,1,8),true,(420169/1000000)⟩⟩,
    ⟨.polynomial 76,[10, 153, 8],⟨areaIndex (2,4,8),true,(343301/1000000)⟩⟩, ⟨.polynomial 42,[31, 146, 19],⟨areaIndex (3,5,1),true,(203229/500000)⟩⟩,
    ⟨.polynomial 42,[111, 147, 20],⟨areaIndex (3,5,7),false,(396589/1000000)⟩⟩, ⟨.polynomial 2,[111, 145, 19],⟨areaIndex (3,5,9),false,(114729/250000)⟩⟩,
    ⟨.polynomial 43,[152, 11, 135],⟨areaIndex (3,5,9),true,(165227/500000)⟩⟩, ⟨.polynomial 77,[150, 28, 132],⟨areaIndex (3,1,6),true,(153017/500000)⟩⟩,
    ⟨.polynomial 3,[113, 148, 17],⟨areaIndex (3,1,9),false,(105141/200000)⟩⟩, ⟨.polynomial 45,[152, 16, 131],⟨areaIndex (3,1,9),true,(211151/500000)⟩⟩,
    ⟨.polynomial 45,[1, 153, 132],⟨areaIndex (3,7,9),false,(67941/200000)⟩⟩, ⟨.polynomial 46,[16, 151, 130],⟨areaIndex (3,6,8),true,(165227/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(165227/500000)⟩, ⟨areaIndex (3,7,9),false,(67941/200000)⟩, ⟨areaIndex (3,1,9),true,(211151/500000)⟩,
    ⟨areaIndex (3,1,9),false,(105141/200000)⟩, ⟨areaIndex (3,1,6),true,(153017/500000)⟩, ⟨areaIndex (3,5,9),true,(165227/500000)⟩,
    ⟨areaIndex (3,5,9),false,(114729/250000)⟩, ⟨areaIndex (3,5,7),false,(396589/1000000)⟩, ⟨areaIndex (3,5,1),true,(203229/500000)⟩,
    ⟨areaIndex (2,4,8),true,(343301/1000000)⟩, ⟨areaIndex (0,1,8),true,(420169/1000000)⟩, ⟨areaIndex (0,5,1),true,(312411/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 47,[19, 152, 24],⟨areaIndex (3,7,8),true,(429139/1000000)⟩⟩, ⟨.polynomial 48,[35, 39, 137],⟨areaIndex (5,1,8),true,(421509/1000000)⟩⟩,
    ⟨.polynomial 49,[36, 143, 38],⟨areaIndex (5,1,9),true,(22321/62500)⟩⟩, ⟨.polynomial 49,[72, 144, 39],⟨areaIndex (5,1,6),false,(18683/62500)⟩⟩,
    ⟨.polynomial 50,[146, 42, 26],⟨areaIndex (5,7,8),true,(3017/8000)⟩⟩, ⟨.polynomial 51,[189, 15, 188, 21, 133],⟨areaIndex (0,3,1),true,(132409/1000000)⟩⟩,
    ⟨.polynomial 52,[47, 31, 185, 33, 77],⟨areaIndex (0,5,6),true,(30841/200000)⟩⟩, ⟨.polynomial 78,[191, 9, 1, 175, 114],⟨areaIndex (2,3,1),true,(141167/1000000)⟩⟩,
    ⟨.polynomial 6,[2, 165, 24, 16, 125],⟨areaIndex (0,3,5),true,(327643/1000000)⟩⟩, ⟨.polynomial 53,[3, 8, 25, 164, 126],⟨areaIndex (0,3,7),true,(14963/125000)⟩⟩,
    ⟨.polynomial 56,[25, 176, 189, 177, 139],⟨areaIndex (4,1,6),true,(150129/1000000)⟩⟩, ⟨.polynomial 57,[86, 40, 84, 162, 132],⟨areaIndex (4,5,7),true,(117741/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(117741/1000000)⟩, ⟨areaIndex (4,1,6),true,(150129/1000000)⟩, ⟨areaIndex (0,3,7),true,(14963/125000)⟩,
    ⟨areaIndex (0,3,5),true,(327643/1000000)⟩, ⟨areaIndex (2,3,1),true,(141167/1000000)⟩, ⟨areaIndex (0,5,6),true,(30841/200000)⟩,
    ⟨areaIndex (0,3,1),true,(132409/1000000)⟩, ⟨areaIndex (5,7,8),true,(3017/8000)⟩, ⟨areaIndex (5,1,6),false,(18683/62500)⟩,
    ⟨areaIndex (5,1,9),true,(22321/62500)⟩, ⟨areaIndex (5,1,8),true,(421509/1000000)⟩, ⟨areaIndex (3,7,8),true,(429139/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 58,[87, 30, 172, 162, 132],⟨areaIndex (4,5,9),true,(151611/1000000)⟩⟩, ⟨.polynomial 12,[4, 164, 24, 88, 132],⟨areaIndex (0,4,5),true,(253851/1000000)⟩⟩,
    ⟨.polynomial 13,[5, 12, 25, 171, 139],⟨areaIndex (3,5,1),true,(433637/1000000)⟩⟩, ⟨.polynomial 59,[6, 10, 189, 172, 140],⟨areaIndex (3,5,7),true,(9193/40000)⟩⟩,
    ⟨.polynomial 60,[91, 157, 174, 3, 22],⟨areaIndex (4,5,6),true,(14049/125000)⟩⟩, ⟨.polynomial 79,[175, 156, 1, 158, 23],⟨areaIndex (5,6,7),true,(51557/500000)⟩⟩,
    ⟨.polynomial 16,[176, 44, 175, 159, 24],⟨areaIndex (5,6,8),true,(90609/500000)⟩⟩, ⟨.polynomial 80,[202, 4, 30, 11, 143],⟨areaIndex (0,3,1),true,(68531/500000)⟩⟩,
    ⟨.polynomial 18,[0, 18, 31, 174, 139],⟨areaIndex (0,1,8),true,(111439/250000)⟩⟩, ⟨.polynomial 81,[6, 155, 176, 18, 24],⟨areaIndex (5,1,7),true,(139891/1000000)⟩⟩,
    ⟨.polynomial 61,[26, 43, 24, 158, 139],⟨areaIndex (1,6,9),true,(118477/1000000)⟩⟩, ⟨.polynomial 20,[178, 44, 177, 157, 26],⟨areaIndex (1,7,8),true,(38717/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(38717/250000)⟩, ⟨areaIndex (1,6,9),true,(118477/1000000)⟩, ⟨areaIndex (5,1,7),true,(139891/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(111439/250000)⟩, ⟨areaIndex (0,3,1),true,(68531/500000)⟩, ⟨areaIndex (5,6,8),true,(90609/500000)⟩,
    ⟨areaIndex (5,6,7),true,(51557/500000)⟩, ⟨areaIndex (4,5,6),true,(14049/125000)⟩, ⟨areaIndex (3,5,7),true,(9193/40000)⟩,
    ⟨areaIndex (3,5,1),true,(433637/1000000)⟩, ⟨areaIndex (0,4,5),true,(253851/1000000)⟩, ⟨areaIndex (4,5,9),true,(151611/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 62,[17, 160, 197, 5, 37],⟨areaIndex (5,1,6),true,(86449/500000)⟩⟩, ⟨.polynomial 63,[99, 47, 25, 173, 37],⟨areaIndex (3,6,7),true,(72599/500000)⟩⟩,
    ⟨.polynomial 64,[9, 162, 15, 7, 22],⟨areaIndex (4,6,8),true,(62989/500000)⟩⟩, ⟨.polynomial 65,[17, 15, 201, 100, 34],⟨areaIndex (0,4,7),true,(130041/1000000)⟩⟩,
    ⟨.polynomial 66,[18, 23, 202, 27, 35],⟨areaIndex (0,7,8),true,(107231/500000)⟩⟩, ⟨.polynomial 67,[102, 163, 184, 101, 30],⟨areaIndex (4,1,7),true,(38163/200000)⟩⟩,
    ⟨.polynomial 82,[44, 193, 200, 39, 158],⟨areaIndex (4,8,9),true,(58257/500000)⟩⟩, ⟨.polynomial 23,[47, 29, 10, 188, 148],⟨areaIndex (0,5,8),true,(121461/200000)⟩⟩,
    ⟨.polynomial 24,[0, 184, 202, 189, 159],⟨areaIndex (5,8,9),true,(27433/125000)⟩⟩, ⟨.polynomial 25,[49, 169, 12, 33, 150],⟨areaIndex (0,6,8),true,(46557/200000)⟩⟩,
    ⟨.polynomial 26,[13, 186, 204, 188, 161],⟨areaIndex (1,8,9),true,(192219/1000000)⟩⟩, ⟨.polynomial 83,[1, 187, 205, 35, 162],⟨areaIndex (6,8,9),true,(94989/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(94989/1000000)⟩, ⟨areaIndex (1,8,9),true,(192219/1000000)⟩, ⟨areaIndex (0,6,8),true,(46557/200000)⟩,
    ⟨areaIndex (5,8,9),true,(27433/125000)⟩, ⟨areaIndex (0,5,8),true,(121461/200000)⟩, ⟨areaIndex (4,8,9),true,(58257/500000)⟩,
    ⟨areaIndex (4,1,7),true,(38163/200000)⟩, ⟨areaIndex (0,7,8),true,(107231/500000)⟩, ⟨areaIndex (0,4,7),true,(130041/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(62989/500000)⟩, ⟨areaIndex (3,6,7),true,(72599/500000)⟩, ⟨areaIndex (5,1,6),true,(86449/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 69,[7, 188, 206, 35, 163],⟨areaIndex (7,8,9),true,(54271/500000)⟩⟩, ⟨.polynomial 84,[206, 4, 200, 194, 160],⟨areaIndex (3,8,9),true,(4739/50000)⟩⟩,
    ⟨.polynomial 71,[38, 14, 37, 174, 155],⟨areaIndex (6,7,8),true,(56919/500000)⟩⟩, ⟨.polynomial 74,[199, 2, 1, 111, 153],⟨areaIndex (3,7,9),true,(244901/1000000)⟩⟩,
    ⟨.polynomial 30,[45, 17, 42, 181, 109],⟨areaIndex (3,6,9),true,(156009/1000000)⟩⟩, ⟨.polynomial 36,[55, 211],⟨areaIndex (0,3,8),true,(441627/1000000)⟩⟩,
    ⟨.polynomial 0,[169, 212, 4],⟨areaIndex (0,3,9),false,(18183/50000)⟩⟩, ⟨.polynomial 39,[15, 215, 13],⟨areaIndex (0,4,1),true,(12933/31250)⟩⟩,
    ⟨.polynomial 40,[223, 10, 17],⟨areaIndex (0,4,8),true,(451763/1000000)⟩⟩, ⟨.polynomial 40,[116, 224, 18],⟨areaIndex (0,6,8),false,(359089/1000000)⟩⟩,
    ⟨.polynomial 40,[117, 225, 12],⟨areaIndex (4,6,8),false,(126141/500000)⟩⟩, ⟨.polynomial 1,[221, 219, 25],⟨areaIndex (0,5,1),true,(325891/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(325891/1000000)⟩, ⟨areaIndex (4,6,8),false,(126141/500000)⟩, ⟨areaIndex (0,6,8),false,(359089/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(451763/1000000)⟩, ⟨areaIndex (0,4,1),true,(12933/31250)⟩, ⟨areaIndex (0,3,9),false,(18183/50000)⟩,
    ⟨areaIndex (0,3,8),true,(441627/1000000)⟩, ⟨areaIndex (3,6,9),true,(156009/1000000)⟩, ⟨areaIndex (3,7,9),true,(244901/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(56919/500000)⟩, ⟨areaIndex (3,8,9),true,(4739/50000)⟩, ⟨areaIndex (7,8,9),true,(54271/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 75,[220, 19, 24],⟨areaIndex (0,1,8),true,(46233/100000)⟩⟩, ⟨.polynomial 85,[209, 11, 18],⟨areaIndex (3,4,8),true,(152147/500000)⟩⟩,
    ⟨.polynomial 85,[170, 210, 12],⟨areaIndex (4,8,9),false,(7661/50000)⟩⟩, ⟨.polynomial 42,[35, 206, 29],⟨areaIndex (3,5,1),true,(115679/250000)⟩⟩,
    ⟨.polynomial 42,[171, 207, 30],⟨areaIndex (3,5,7),false,(383109/1000000)⟩⟩, ⟨.polynomial 2,[171, 15, 20],⟨areaIndex (3,5,9),false,(109477/250000)⟩⟩,
    ⟨.polynomial 43,[212, 13, 195],⟨areaIndex (3,5,9),true,(342009/1000000)⟩⟩, ⟨.polynomial 77,[210, 29, 192],⟨areaIndex (3,1,6),true,(165599/500000)⟩⟩,
    ⟨.polynomial 3,[58, 18, 21],⟨areaIndex (3,1,8),true,(709301/1000000)⟩⟩, ⟨.polynomial 3,[174, 19, 22],⟨areaIndex (3,1,9),false,(256569/500000)⟩⟩,
    ⟨.polynomial 45,[213, 18, 192],⟨areaIndex (3,1,9),true,(430901/1000000)⟩⟩, ⟨.polynomial 46,[18, 21, 23],⟨areaIndex (3,6,8),true,(172889/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(172889/500000)⟩, ⟨areaIndex (3,1,9),true,(430901/1000000)⟩, ⟨areaIndex (3,1,9),false,(256569/500000)⟩,
    ⟨areaIndex (3,1,8),true,(709301/1000000)⟩, ⟨areaIndex (3,1,6),true,(165599/500000)⟩, ⟨areaIndex (3,5,9),true,(342009/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(109477/250000)⟩, ⟨areaIndex (3,5,7),false,(383109/1000000)⟩, ⟨areaIndex (3,5,1),true,(115679/250000)⟩,
    ⟨areaIndex (4,8,9),false,(7661/50000)⟩, ⟨areaIndex (3,4,8),true,(152147/500000)⟩, ⟨areaIndex (0,1,8),true,(46233/100000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 47,[20, 22, 23],⟨areaIndex (3,7,8),true,(448223/1000000)⟩⟩, ⟨.polynomial 48,[36, 42, 197],⟨areaIndex (5,1,8),true,(111779/250000)⟩⟩,
    ⟨.polynomial 49,[37, 203, 39],⟨areaIndex (5,1,9),true,(123/320)⟩⟩, ⟨.polynomial 49,[132, 204, 40],⟨areaIndex (5,1,6),false,(291219/1000000)⟩⟩,
    ⟨.polynomial 50,[46, 45, 25],⟨areaIndex (5,7,8),true,(39817/100000)⟩⟩, ⟨.polynomial 51,[249, 16, 248, 23, 193],⟨areaIndex (0,3,1),true,(17831/125000)⟩⟩,
    ⟨.polynomial 52,[52, 32, 245, 34, 137],⟨areaIndex (0,5,6),true,(24991/125000)⟩⟩, ⟨.polynomial 78,[251, 8, 1, 235, 24],⟨areaIndex (2,3,1),true,(5867/40000)⟩⟩,
    ⟨.polynomial 6,[2, 225, 26, 16, 185],⟨areaIndex (0,3,5),true,(379117/1000000)⟩⟩, ⟨.polynomial 53,[3, 8, 27, 224, 186],⟨areaIndex (0,3,7),true,(131239/1000000)⟩⟩,
    ⟨.polynomial 56,[26, 236, 249, 237, 199],⟨areaIndex (4,1,6),true,(38151/250000)⟩⟩, ⟨.polynomial 58,[146, 40, 231, 221, 191],⟨areaIndex (4,5,9),true,(81531/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(81531/500000)⟩, ⟨areaIndex (4,1,6),true,(38151/250000)⟩, ⟨areaIndex (0,3,7),true,(131239/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(379117/1000000)⟩, ⟨areaIndex (2,3,1),true,(5867/40000)⟩, ⟨areaIndex (0,5,6),true,(24991/125000)⟩,
    ⟨areaIndex (0,3,1),true,(17831/125000)⟩, ⟨areaIndex (5,7,8),true,(39817/100000)⟩, ⟨areaIndex (5,1,6),false,(291219/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(123/320)⟩, ⟨areaIndex (5,1,8),true,(111779/250000)⟩, ⟨areaIndex (3,7,8),true,(448223/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 13,[3, 10, 24, 229, 197],⟨areaIndex (3,5,1),true,(241719/500000)⟩⟩, ⟨.polynomial 59,[4, 8, 247, 230, 198],⟨areaIndex (3,5,7),true,(263291/1000000)⟩⟩,
    ⟨.polynomial 60,[149, 215, 232, 2, 20],⟨areaIndex (4,5,6),true,(15027/125000)⟩⟩, ⟨.polynomial 16,[233, 42, 232, 216, 21],⟨areaIndex (5,6,8),true,(38799/200000)⟩⟩,
    ⟨.polynomial 80,[259, 3, 28, 8, 200],⟨areaIndex (0,3,1),true,(18823/125000)⟩⟩, ⟨.polynomial 18,[0, 15, 29, 20, 196],⟨areaIndex (0,1,8),true,(9691/20000)⟩⟩,
    ⟨.polynomial 81,[5, 212, 233, 15, 20],⟨areaIndex (5,1,7),true,(983/6250)⟩⟩, ⟨.polynomial 61,[23, 44, 20, 215, 196],⟨areaIndex (1,6,9),true,(8103/62500)⟩⟩,
    ⟨.polynomial 20,[235, 45, 23, 214, 22],⟨areaIndex (1,7,8),true,(163389/1000000)⟩⟩, ⟨.polynomial 62,[14, 217, 254, 5, 35],⟨areaIndex (5,1,6),true,(101253/500000)⟩⟩,
    ⟨.polynomial 64,[7, 218, 11, 6, 18],⟨areaIndex (4,6,8),true,(140047/1000000)⟩⟩, ⟨.polynomial 86,[8, 44, 231, 7, 36],⟨areaIndex (5,6,7),true,(62879/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(62879/500000)⟩, ⟨areaIndex (4,6,8),true,(140047/1000000)⟩, ⟨areaIndex (5,1,6),true,(101253/500000)⟩,
    ⟨areaIndex (1,7,8),true,(163389/1000000)⟩, ⟨areaIndex (1,6,9),true,(8103/62500)⟩, ⟨areaIndex (5,1,7),true,(983/6250)⟩,
    ⟨areaIndex (0,1,8),true,(9691/20000)⟩, ⟨areaIndex (0,3,1),true,(18823/125000)⟩, ⟨areaIndex (5,6,8),true,(38799/200000)⟩,
    ⟨areaIndex (4,5,6),true,(15027/125000)⟩, ⟨areaIndex (3,5,7),true,(263291/1000000)⟩, ⟨areaIndex (3,5,1),true,(241719/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 66,[14, 19, 258, 23, 31],⟨areaIndex (0,7,8),true,(61301/250000)⟩⟩, ⟨.polynomial 22,[40, 47, 255, 35, 34],⟨areaIndex (0,3,8),true,(58019/125000)⟩⟩,
    ⟨.polynomial 22,[41, 48, 256, 36, 213],⟨areaIndex (4,8,9),true,(64483/500000)⟩⟩, ⟨.polynomial 23,[1, 25, 9, 244, 204],⟨areaIndex (0,5,8),true,(679643/1000000)⟩⟩,
    ⟨.polynomial 24,[0, 50, 258, 245, 215],⟨areaIndex (5,8,9),true,(233857/1000000)⟩⟩, ⟨.polynomial 26,[11, 51, 259, 32, 216],⟨areaIndex (1,8,9),true,(101453/500000)⟩⟩,
    ⟨.polynomial 69,[5, 52, 260, 29, 217],⟨areaIndex (7,8,9),true,(117737/1000000)⟩⟩, ⟨.polynomial 87,[3, 227, 13, 15, 204],⟨areaIndex (0,6,8),true,(266071/1000000)⟩⟩,
    ⟨.polynomial 84,[261, 3, 255, 249, 215],⟨areaIndex (3,8,9),true,(48137/500000)⟩⟩, ⟨.polynomial 71,[33, 12, 32, 229, 210],⟨areaIndex (6,7,8),true,(24541/200000)⟩⟩,
    ⟨.polynomial 74,[254, 3, 1, 166, 43],⟨areaIndex (3,7,9),true,(128097/500000)⟩⟩, ⟨.polynomial 30,[40, 15, 36, 236, 164],⟨areaIndex (3,6,9),true,(167923/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(167923/1000000)⟩, ⟨areaIndex (3,7,9),true,(128097/500000)⟩, ⟨areaIndex (6,7,8),true,(24541/200000)⟩,
    ⟨areaIndex (3,8,9),true,(48137/500000)⟩, ⟨areaIndex (0,6,8),true,(266071/1000000)⟩, ⟨areaIndex (7,8,9),true,(117737/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(101453/500000)⟩, ⟨areaIndex (5,8,9),true,(233857/1000000)⟩, ⟨areaIndex (0,5,8),true,(679643/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(64483/500000)⟩, ⟨areaIndex (0,3,8),true,(58019/125000)⟩, ⟨areaIndex (0,7,8),true,(61301/250000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 36,[51, 266],⟨areaIndex (0,3,8),true,(475657/1000000)⟩⟩, ⟨.polynomial 0,[224, 267, 4],⟨areaIndex (0,3,9),false,(181083/500000)⟩⟩,
    ⟨.polynomial 40,[277, 6, 15],⟨areaIndex (0,4,8),true,(249559/500000)⟩⟩, ⟨.polynomial 40,[170, 278, 16],⟨areaIndex (0,6,8),false,(17251/50000)⟩⟩,
    ⟨.polynomial 1,[274, 272, 21],⟨areaIndex (0,5,1),true,(4291/12500)⟩⟩, ⟨.polynomial 75,[273, 16, 20],⟨areaIndex (0,1,8),true,(501593/1000000)⟩⟩,
    ⟨.polynomial 85,[262, 9, 15],⟨areaIndex (3,4,8),true,(1989/6250)⟩⟩, ⟨.polynomial 85,[223, 263, 10],⟨areaIndex (4,8,9),false,(75863/500000)⟩⟩,
    ⟨.polynomial 42,[30, 259, 25],⟨areaIndex (3,5,1),true,(513571/1000000)⟩⟩, ⟨.polynomial 2,[223, 12, 16],⟨areaIndex (3,5,9),false,(422021/1000000)⟩⟩,
    ⟨.polynomial 43,[264, 10, 247],⟨areaIndex (3,5,9),true,(353923/1000000)⟩⟩, ⟨.polynomial 44,[224, 262, 26],⟨areaIndex (3,7,8),false,(135937/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(135937/250000)⟩, ⟨areaIndex (3,5,9),true,(353923/1000000)⟩, ⟨areaIndex (3,5,9),false,(422021/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(513571/1000000)⟩, ⟨areaIndex (4,8,9),false,(75863/500000)⟩, ⟨areaIndex (3,4,8),true,(1989/6250)⟩,
    ⟨areaIndex (0,1,8),true,(501593/1000000)⟩, ⟨areaIndex (0,5,1),true,(4291/12500)⟩, ⟨areaIndex (0,6,8),false,(17251/50000)⟩,
    ⟨areaIndex (0,4,8),true,(249559/500000)⟩, ⟨areaIndex (0,3,9),false,(181083/500000)⟩, ⟨areaIndex (0,3,8),true,(475657/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 3,[49, 15, 18],⟨areaIndex (3,1,8),true,(730081/1000000)⟩⟩, ⟨.polynomial 3,[226, 16, 19],⟨areaIndex (3,1,9),false,(500957/1000000)⟩⟩,
    ⟨.polynomial 45,[265, 15, 244],⟨areaIndex (3,1,9),true,(221097/500000)⟩⟩, ⟨.polynomial 45,[1, 266, 245],⟨areaIndex (3,7,9),false,(314957/1000000)⟩⟩,
    ⟨.polynomial 47,[17, 19, 21],⟨areaIndex (3,7,8),true,(94041/200000)⟩⟩, ⟨.polynomial 48,[31, 37, 249],⟨areaIndex (5,1,8),true,(489501/1000000)⟩⟩,
    ⟨.polynomial 50,[30, 38, 20],⟨areaIndex (5,7,8),true,(221229/500000)⟩⟩, ⟨.polynomial 51,[299, 13, 298, 18, 243],⟨areaIndex (0,3,1),true,(77107/500000)⟩⟩,
    ⟨.polynomial 78,[300, 5, 0, 284, 18],⟨areaIndex (2,3,1),true,(3063/20000)⟩⟩, ⟨.polynomial 6,[1, 274, 20, 12, 234],⟨areaIndex (0,3,5),true,(21953/50000)⟩⟩,
    ⟨.polynomial 53,[2, 5, 21, 273, 235],⟨areaIndex (0,3,7),true,(14591/100000)⟩⟩, ⟨.polynomial 88,[238, 7, 12, 274, 8],⟨areaIndex (3,5,7),false,(364317/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(364317/1000000)⟩, ⟨areaIndex (0,3,7),true,(14591/100000)⟩, ⟨areaIndex (0,3,5),true,(21953/50000)⟩,
    ⟨areaIndex (2,3,1),true,(3063/20000)⟩, ⟨areaIndex (0,3,1),true,(77107/500000)⟩, ⟨areaIndex (5,7,8),true,(221229/500000)⟩,
    ⟨areaIndex (5,1,8),true,(489501/1000000)⟩, ⟨areaIndex (3,7,8),true,(94041/200000)⟩, ⟨areaIndex (3,7,9),false,(314957/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(221097/500000)⟩, ⟨areaIndex (3,1,9),false,(500957/1000000)⟩, ⟨areaIndex (3,1,8),true,(730081/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 13,[2, 6, 19, 277, 245],⟨areaIndex (3,5,1),true,(110733/200000)⟩⟩, ⟨.polynomial 16,[279, 32, 278, 262, 15],⟨areaIndex (5,6,8),true,(20447/100000)⟩⟩,
    ⟨.polynomial 80,[305, 1, 21, 5, 246],⟨areaIndex (0,3,1),true,(33787/200000)⟩⟩, ⟨.polynomial 18,[0, 9, 22, 14, 242],⟨areaIndex (0,1,8),true,(541097/1000000)⟩⟩,
    ⟨.polynomial 66,[5, 9, 298, 11, 4],⟨areaIndex (0,7,8),true,(59447/200000)⟩⟩, ⟨.polynomial 89,[280, 34, 12, 259, 13],⟨areaIndex (1,7,8),true,(86803/500000)⟩⟩,
    ⟨.polynomial 22,[27, 33, 296, 23, 22],⟨areaIndex (0,3,8),true,(511767/1000000)⟩⟩, ⟨.polynomial 23,[0, 13, 3, 284, 252],⟨areaIndex (3,1,8),true,(191221/250000)⟩⟩,
    ⟨.polynomial 23,[253, 245, 4, 285, 1],⟨areaIndex (5,1,8),false,(13647/25000)⟩⟩, ⟨.polynomial 90,[2, 14, 4, 286, 21],⟨areaIndex (0,5,8),true,(795803/1000000)⟩⟩,
    ⟨.polynomial 91,[3, 4, 5, 2, 22],⟨areaIndex (0,1,8),true,(72689/125000)⟩⟩, ⟨.polynomial 87,[1, 267, 0, 9, 2],⟨areaIndex (0,6,8),true,(70679/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(70679/200000)⟩, ⟨areaIndex (0,1,8),true,(72689/125000)⟩, ⟨areaIndex (0,5,8),true,(795803/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(13647/25000)⟩, ⟨areaIndex (3,1,8),true,(191221/250000)⟩, ⟨areaIndex (0,3,8),true,(511767/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(86803/500000)⟩, ⟨areaIndex (0,7,8),true,(59447/200000)⟩, ⟨areaIndex (0,1,8),true,(541097/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(33787/200000)⟩, ⟨areaIndex (5,6,8),true,(20447/100000)⟩, ⟨areaIndex (3,5,1),true,(110733/200000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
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
  exact false_of_endpoints (l := 0) (u := 32)
    (index := areaIndex (0,6,8)) (low := (70679/200000)) (high := (17251/50000)) hb19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmppmppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
