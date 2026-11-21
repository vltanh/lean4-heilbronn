module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpppppm

/-! Scalar-area row `rmmpmpmmpppppm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpppppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,9),false,(32733382129/63136492375)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩,
    ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
    ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,1),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,5,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,1,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,4,1⟩)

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

def rel11 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨5,0,2,7,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨5,3,1,6,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨5,3,6,8,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨9,3,5,1,6⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (4,7,9,8) [6] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def terms33 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply signed_clause hs terms33 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms34 : SignedPoly := [(-5,[(1,8,3)]), (-3,[(1,8,4)]), (11,[(1,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply signed_clause hs terms34 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).1
  change min (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + min (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + min (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) ≤ 11*sarea (W 1) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms35 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply signed_clause hs terms35 _ (by decide +kernel)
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
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel36 : Relation := (.fan (0,3,8) 9)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.fan (3,4,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (3,5,1) 7)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.fan (3,5,8) 6)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,5,9) 6)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,1,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,7,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (4,1,8) 6)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (5,1,8) 6)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (5,1,9) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (5,7,8) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨3,4,1,7,9⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨5,3,4,6,9⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨1,0,3,7,9⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨1,2,3,7,9⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨1,3,4,6,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨1,3,6,8,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨6,3,5,1,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨6,4,5,1,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨8,3,5,1,9⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,3,1,6,7⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨8,5,1,6,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨9,0,1,6,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (2,1,9) 7)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (3,4,1) 7)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.fan (3,1,8) 7)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (4,7,8) 6)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.fan (4,7,9) 6)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨3,5,1,7,9⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨6,0,4,7,9⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨8,0,3,5,6⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨8,0,5,1,6⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def terms90 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply signed_clause hs terms90 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel91 : Relation := (.fan (0,2,8) 9)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.fan (0,4,7) 6)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.fan (2,4,1) 7)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.fan (2,4,8) 9)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.fan (3,6,8) 9)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨0,4,1,8,9⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨3,4,6,8,9⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨3,4,7,8,9⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.plucker ⟨4,0,2,7,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause103 : Clause := [(rel103.index facts false).getD []]

def rel104 : Relation := (.plucker ⟨4,0,3,6,7⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨4,0,3,6,8⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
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
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause33_holds p hs,
    clause34_holds p hs,
    clause35_holds p hs,
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    clause90_holds p hs,
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 false (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[18, 61, 42],⟨areaIndex (0,4,7),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[11, 45, 29],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩,
    ⟨.polynomial 2,[11, 46, 26],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 3,[74, 69, 73, 71, 23],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 4,[74, 59, 73, 60, 18],⟨areaIndex (0,2,5),true,(150783/1000000)⟩⟩, ⟨.polynomial 5,[76, 50, 1, 64, 24],⟨areaIndex (2,3,1),true,(5413/40000)⟩⟩,
    ⟨.polynomial 6,[2, 53, 73, 55, 15],⟨areaIndex (0,3,5),true,(191311/1000000)⟩⟩, ⟨.polynomial 7,[1, 54, 66, 56, 16],⟨areaIndex (2,3,5),true,(74901/500000)⟩⟩,
    ⟨.polynomial 8,[60, 55, 20, 19, 17],⟨areaIndex (3,4,5),true,(339417/1000000)⟩⟩, ⟨.polynomial 9,[0, 53, 59, 56, 21],⟨areaIndex (3,5,9),true,(281841/1000000)⟩⟩,
    ⟨.polynomial 10,[62, 54, 60, 55, 22],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 11,[77, 50, 76, 53, 10],⟨areaIndex (4,1,6),true,(115723/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(115723/1000000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩, ⟨areaIndex (3,5,9),true,(281841/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(339417/1000000)⟩, ⟨areaIndex (2,3,5),true,(74901/500000)⟩, ⟨areaIndex (0,3,5),true,(191311/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(5413/40000)⟩, ⟨areaIndex (0,2,5),true,(150783/1000000)⟩, ⟨areaIndex (0,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (0,4,7),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[7, 42, 74, 67, 29],⟨areaIndex (2,5,7),true,(8141/62500)⟩⟩, ⟨.polynomial 13,[6, 47, 76, 60, 30],⟨areaIndex (3,5,1),true,(150893/500000)⟩⟩,
    ⟨.polynomial 14,[6, 44, 1, 61, 29],⟨areaIndex (3,5,7),true,(73743/500000)⟩⟩, ⟨.polynomial 15,[1, 46, 63, 48, 13],⟨areaIndex (5,1,6),true,(95403/1000000)⟩⟩,
    ⟨.polynomial 16,[64, 44, 63, 47, 14],⟨areaIndex (5,6,8),true,(64639/500000)⟩⟩, ⟨.polynomial 17,[87, 69, 83, 11, 33],⟨areaIndex (0,3,1),true,(4/25)⟩⟩,
    ⟨.polynomial 18,[0, 59, 84, 63, 31],⟨areaIndex (0,1,8),true,(109027/200000)⟩⟩, ⟨.polynomial 19,[71, 44, 65, 59, 16],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩,
    ⟨.polynomial 20,[87, 61, 1, 71, 29],⟨areaIndex (0,4,8),true,(35921/125000)⟩⟩, ⟨.polynomial 21,[0, 65, 81, 72, 27],⟨areaIndex (0,3,8),true,(16991/50000)⟩⟩,
    ⟨.polynomial 22,[0, 56, 3, 69, 31],⟨areaIndex (0,5,8),true,(118263/200000)⟩⟩, ⟨.polynomial 23,[0, 67, 83, 70, 42],⟨areaIndex (5,8,9),true,(216767/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(216767/1000000)⟩, ⟨areaIndex (0,5,8),true,(118263/200000)⟩, ⟨areaIndex (0,3,8),true,(16991/50000)⟩,
    ⟨areaIndex (0,4,8),true,(35921/125000)⟩, ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (0,1,8),true,(109027/200000)⟩,
    ⟨areaIndex (0,3,1),true,(4/25)⟩, ⟨areaIndex (5,6,8),true,(64639/500000)⟩, ⟨areaIndex (5,1,6),true,(95403/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(73743/500000)⟩, ⟨areaIndex (3,5,1),true,(150893/500000)⟩, ⟨areaIndex (2,5,7),true,(8141/62500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[5, 68, 84, 69, 43],⟨areaIndex (1,8,9),true,(208979/1000000)⟩⟩, ⟨.polynomial 25,[84, 1, 78, 72, 40],⟨areaIndex (3,8,9),true,(94501/1000000)⟩⟩,
    ⟨.polynomial 26,[77, 1, 0, 67, 35],⟨areaIndex (4,8,9),true,(5291/50000)⟩⟩, ⟨.polynomial 27,[85, 0, 80, 77, 35],⟨areaIndex (2,4,9),true,(29823/250000)⟩⟩,
    ⟨.polynomial 28,[0, 49, 81, 64, 34],⟨areaIndex (2,7,9),true,(9559/40000)⟩⟩, ⟨.polynomial 29,[19, 55, 18, 60, 33],⟨areaIndex (3,6,9),true,(118459/1000000)⟩⟩,
    ⟨.polynomial 30,[42],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 31,[43],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩,
    ⟨.polynomial 32,[38],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[15, 99, 14, 36, 35, 34, 33],⟨areaIndex (0,1,9),true,(410673/1000000)⟩⟩,
    ⟨.polynomial 33,[13, 94],⟨areaIndex (0,3,8),true,(18851/50000)⟩⟩, ⟨.polynomial 33,[54, 95],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(578067/1000000)⟩, ⟨areaIndex (0,3,8),true,(18851/50000)⟩, ⟨areaIndex (0,1,9),true,(410673/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩,
    ⟨areaIndex (3,6,9),true,(118459/1000000)⟩, ⟨areaIndex (2,7,9),true,(9559/40000)⟩, ⟨areaIndex (2,4,9),true,(29823/250000)⟩,
    ⟨areaIndex (4,8,9),true,(5291/50000)⟩, ⟨areaIndex (3,8,9),true,(94501/1000000)⟩, ⟨areaIndex (1,8,9),true,(208979/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[30, 93, 90, 39, 38, 37, 36],⟨areaIndex (2,1,9),true,(55007/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, true⟩,[48, 44, 42, 40, 39, 38, 37],⟨areaIndex (5,1,9),false,(62837/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[47, 79, 41, 40, 39, 38],⟨areaIndex (1,8,9),false,(35951/125000)⟩⟩, ⟨.polynomial 34,[48, 14],⟨areaIndex (4,1,8),false,(113461/200000)⟩⟩,
    ⟨.polynomial 35,[7, 61],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 36,[60, 101, 15],⟨areaIndex (0,3,9),false,(363939/1000000)⟩⟩,
    ⟨.polynomial 0,[60, 103, 22],⟨areaIndex (0,4,7),false,(578123/1000000)⟩⟩, ⟨.polynomial 37,[93, 17, 16],⟨areaIndex (3,4,8),true,(293321/1000000)⟩⟩,
    ⟨.polynomial 37,[56, 94, 18],⟨areaIndex (4,8,9),false,(153499/1000000)⟩⟩, ⟨.polynomial 38,[30, 91, 80],⟨areaIndex (3,5,1),true,(166743/500000)⟩⟩,
    ⟨.polynomial 39,[56, 94, 29],⟨areaIndex (3,6,8),false,(264937/500000)⟩⟩, ⟨.polynomial 1,[57, 21, 23],⟨areaIndex (3,5,9),false,(110221/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(110221/250000)⟩, ⟨areaIndex (3,6,8),false,(264937/500000)⟩, ⟨areaIndex (3,5,1),true,(166743/500000)⟩,
    ⟨areaIndex (4,8,9),false,(153499/1000000)⟩, ⟨areaIndex (3,4,8),true,(293321/1000000)⟩, ⟨areaIndex (0,4,7),false,(578123/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(363939/1000000)⟩, ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (4,1,8),false,(113461/200000)⟩,
    ⟨areaIndex (1,8,9),false,(35951/125000)⟩, ⟨areaIndex (5,1,9),false,(62837/125000)⟩, ⟨areaIndex (2,1,9),true,(55007/125000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 40,[96, 18, 79],⟨areaIndex (3,5,9),true,(304459/1000000)⟩⟩, ⟨.polynomial 40,[1, 97, 80],⟨areaIndex (3,6,9),false,(63721/250000)⟩⟩,
    ⟨.polynomial 2,[59, 24, 25],⟨areaIndex (3,1,9),false,(496657/1000000)⟩⟩, ⟨.polynomial 41,[97, 10, 76],⟨areaIndex (3,1,9),true,(2091/5000)⟩⟩,
    ⟨.polynomial 41,[1, 98, 77],⟨areaIndex (3,7,9),false,(310657/1000000)⟩⟩, ⟨.polynomial 42,[12, 27, 74],⟨areaIndex (3,7,8),true,(419701/1000000)⟩⟩,
    ⟨.polynomial 43,[42, 92, 81],⟨areaIndex (4,1,8),true,(301723/1000000)⟩⟩, ⟨.polynomial 44,[39, 38, 82],⟨areaIndex (5,1,8),true,(317681/1000000)⟩⟩,
    ⟨.polynomial 45,[18, 87, 82],⟨areaIndex (5,1,6),false,(39587/125000)⟩⟩, ⟨.polynomial 46,[89, 40, 80],⟨areaIndex (5,7,8),true,(157639/500000)⟩⟩,
    ⟨.polynomial 47,[129, 6, 40, 116, 16],⟨areaIndex (2,3,1),true,(147751/1000000)⟩⟩, ⟨.polynomial 6,[41, 106, 24, 13, 68],⟨areaIndex (0,3,5),true,(295913/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(295913/1000000)⟩, ⟨areaIndex (2,3,1),true,(147751/1000000)⟩, ⟨areaIndex (5,7,8),true,(157639/500000)⟩,
    ⟨areaIndex (5,1,6),false,(39587/125000)⟩, ⟨areaIndex (5,1,8),true,(317681/1000000)⟩, ⟨areaIndex (4,1,8),true,(301723/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(419701/1000000)⟩, ⟨areaIndex (3,7,9),false,(310657/1000000)⟩, ⟨areaIndex (3,1,9),true,(2091/5000)⟩,
    ⟨areaIndex (3,1,9),false,(496657/1000000)⟩, ⟨areaIndex (3,6,9),false,(63721/250000)⟩, ⟨areaIndex (3,5,9),true,(304459/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 48,[42, 6, 25, 106, 69],⟨areaIndex (0,3,7),true,(63873/500000)⟩⟩, ⟨.polynomial 49,[74, 8, 111, 107, 9],⟨areaIndex (3,4,7),false,(696463/1000000)⟩⟩,
    ⟨.polynomial 11,[128, 101, 127, 42, 19],⟨areaIndex (4,1,6),true,(67671/500000)⟩⟩, ⟨.polynomial 50,[32, 36, 113, 106, 75],⟨areaIndex (4,5,9),true,(150423/1000000)⟩⟩,
    ⟨.polynomial 51,[4, 6, 126, 111, 81],⟨areaIndex (3,5,7),true,(48211/250000)⟩⟩, ⟨.polynomial 52,[34, 96, 113, 1, 17],⟨areaIndex (4,5,6),true,(58369/500000)⟩⟩,
    ⟨.polynomial 53,[114, 95, 1, 97, 18],⟨areaIndex (5,6,7),true,(9953/100000)⟩⟩, ⟨.polynomial 16,[115, 43, 114, 98, 19],⟨areaIndex (5,6,8),true,(192117/1000000)⟩⟩,
    ⟨.polynomial 17,[138, 120, 134, 9, 84],⟨areaIndex (0,3,1),true,(42177/250000)⟩⟩, ⟨.polynomial 18,[0, 14, 135, 114, 82],⟨areaIndex (0,1,8),true,(551623/1000000)⟩⟩,
    ⟨.polynomial 54,[1, 95, 36, 116, 19],⟨areaIndex (0,1,7),true,(10849/100000)⟩⟩, ⟨.polynomial 55,[12, 96, 34, 117, 20],⟨areaIndex (2,1,7),true,(27517/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(27517/250000)⟩, ⟨areaIndex (0,1,7),true,(10849/100000)⟩, ⟨areaIndex (0,1,8),true,(551623/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(42177/250000)⟩, ⟨areaIndex (5,6,8),true,(192117/1000000)⟩, ⟨areaIndex (5,6,7),true,(9953/100000)⟩,
    ⟨areaIndex (4,5,6),true,(58369/500000)⟩, ⟨areaIndex (3,5,7),true,(48211/250000)⟩, ⟨areaIndex (4,5,9),true,(150423/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(67671/500000)⟩, ⟨areaIndex (3,4,7),false,(696463/1000000)⟩, ⟨areaIndex (0,3,7),true,(63873/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 56,[124, 99, 117, 9, 32],⟨areaIndex (3,1,6),true,(279337/1000000)⟩⟩, ⟨.polynomial 57,[0, 48, 21, 100, 82],⟨areaIndex (1,6,9),true,(30391/250000)⟩⟩,
    ⟨.polynomial 58,[120, 49, 119, 99, 23],⟨areaIndex (1,7,8),true,(42271/250000)⟩⟩, ⟨.polynomial 59,[123, 1, 2, 106, 25],⟨areaIndex (5,1,6),true,(146277/1000000)⟩⟩,
    ⟨.polynomial 60,[10, 103, 13, 8, 19],⟨areaIndex (4,6,8),true,(116383/1000000)⟩⟩, ⟨.polynomial 61,[16, 114, 141, 23, 15],⟨areaIndex (0,7,8),true,(27413/125000)⟩⟩,
    ⟨.polynomial 62,[46, 103, 124, 45, 25],⟨areaIndex (4,1,7),true,(208657/1000000)⟩⟩, ⟨.polynomial 20,[44, 24, 9, 35, 88],⟨areaIndex (0,4,8),true,(344389/1000000)⟩⟩,
    ⟨.polynomial 21,[0, 54, 140, 36, 35],⟨areaIndex (0,3,8),true,(77947/200000)⟩⟩, ⟨.polynomial 22,[0, 25, 11, 128, 90],⟨areaIndex (0,5,8),true,(633189/1000000)⟩⟩,
    ⟨.polynomial 22,[99, 91, 1, 26, 129],⟨areaIndex (0,1,8),false,(153047/200000)⟩⟩, ⟨.polynomial 23,[1, 57, 143, 130, 102],⟨areaIndex (5,8,9),true,(225553/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(225553/1000000)⟩, ⟨areaIndex (0,1,8),false,(153047/200000)⟩, ⟨areaIndex (0,5,8),true,(633189/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(77947/200000)⟩, ⟨areaIndex (0,4,8),true,(344389/1000000)⟩, ⟨areaIndex (4,1,7),true,(208657/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(27413/125000)⟩, ⟨areaIndex (4,6,8),true,(116383/1000000)⟩, ⟨areaIndex (5,1,6),true,(146277/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(42271/250000)⟩, ⟨areaIndex (1,6,9),true,(30391/250000)⟩, ⟨areaIndex (3,1,6),true,(279337/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 24,[14, 58, 144, 129, 103],⟨areaIndex (1,8,9),true,(8463/40000)⟩⟩, ⟨.polynomial 63,[7, 59, 145, 31, 104],⟨areaIndex (7,8,9),true,(27091/250000)⟩⟩,
    ⟨.polynomial 25,[145, 2, 139, 133, 101],⟨areaIndex (3,8,9),true,(23853/250000)⟩⟩, ⟨.polynomial 64,[134, 114, 132, 19, 92],⟨areaIndex (3,6,8),true,(167447/500000)⟩⟩,
    ⟨.polynomial 64,[135, 115, 133, 20, 41],⟨areaIndex (5,1,8),true,(37343/100000)⟩⟩, ⟨.polynomial 65,[136, 4, 2, 0, 98],⟨areaIndex (5,8,9),true,(228039/1000000)⟩⟩,
    ⟨.polynomial 66,[2, 15, 36, 117, 99],⟨areaIndex (6,7,8),true,(119551/1000000)⟩⟩, ⟨.polynomial 67,[23, 6, 1, 118, 96],⟨areaIndex (6,8,9),true,(6543/62500)⟩⟩,
    ⟨.polynomial 68,[58, 5, 152, 40, 53],⟨areaIndex (0,3,9),true,(54293/200000)⟩⟩, ⟨.polynomial 68,[59, 6, 153, 41, 51],⟨areaIndex (1,8,9),true,(214529/1000000)⟩⟩,
    ⟨.polynomial 69,[60, 2, 154, 20, 55],⟨areaIndex (0,6,9),true,(188791/1000000)⟩⟩, ⟨.polynomial 70,[153, 62, 66, 145, 42],⟨areaIndex (2,4,9),true,(79777/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(79777/500000)⟩, ⟨areaIndex (0,6,9),true,(188791/1000000)⟩, ⟨areaIndex (1,8,9),true,(214529/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(54293/200000)⟩, ⟨areaIndex (6,8,9),true,(6543/62500)⟩, ⟨areaIndex (6,7,8),true,(119551/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(228039/1000000)⟩, ⟨areaIndex (5,1,8),true,(37343/100000)⟩, ⟨areaIndex (3,6,8),true,(167447/500000)⟩,
    ⟨areaIndex (3,8,9),true,(23853/250000)⟩, ⟨areaIndex (7,8,9),true,(27091/250000)⟩, ⟨areaIndex (1,8,9),true,(8463/40000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 28,[0, 10, 149, 63, 51],⟨areaIndex (2,7,9),true,(290763/1000000)⟩⟩, ⟨.polynomial 71,[147, 11, 10, 64, 52],⟨areaIndex (3,7,9),true,(124199/500000)⟩⟩,
    ⟨.polynomial 71,[148, 12, 11, 65, 45],⟨areaIndex (4,8,9),true,(7671/62500)⟩⟩, ⟨.polynomial 71,[46, 54, 149, 13, 12],⟨areaIndex (4,7,9),false,(394161/1000000)⟩⟩,
    ⟨.polynomial 29,[51, 26, 48, 131, 62],⟨areaIndex (3,6,9),true,(150993/1000000)⟩⟩, ⟨.polynomial 32,[56],⟨areaIndex (4,7,9),true,(295501/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[33, 168, 32, 105, 104, 103, 102],⟨areaIndex (0,1,9),true,(1041/2500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[112, 48, 106, 105, 104, 103],⟨areaIndex (1,8,9),false,(281411/1000000)⟩⟩,
    ⟨.polynomial 34,[113, 10],⟨areaIndex (4,1,8),false,(109391/200000)⟩⟩, ⟨.polynomial 36,[12, 165, 18],⟨areaIndex (0,3,8),true,(459877/1000000)⟩⟩,
    ⟨.polynomial 36,[125, 166, 19],⟨areaIndex (0,3,9),false,(90757/250000)⟩⟩, ⟨.polynomial 0,[125, 36, 28],⟨areaIndex (0,4,7),false,(501319/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(501319/1000000)⟩, ⟨areaIndex (0,3,9),false,(90757/250000)⟩, ⟨areaIndex (0,3,8),true,(459877/1000000)⟩,
    ⟨areaIndex (4,1,8),false,(109391/200000)⟩, ⟨areaIndex (1,8,9),false,(281411/1000000)⟩, ⟨areaIndex (0,1,9),true,(1041/2500)⟩,
    ⟨areaIndex (4,7,9),true,(295501/1000000)⟩, ⟨areaIndex (3,6,9),true,(150993/1000000)⟩, ⟨areaIndex (4,7,9),false,(394161/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(7671/62500)⟩, ⟨areaIndex (3,7,9),true,(124199/500000)⟩, ⟨areaIndex (2,7,9),true,(290763/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 72,[36, 11, 133],⟨areaIndex (2,1,9),true,(493831/1000000)⟩⟩, ⟨.polynomial 73,[77, 155, 30],⟨areaIndex (3,4,1),true,(704657/1000000)⟩⟩,
    ⟨.polynomial 37,[160, 23, 11],⟨areaIndex (3,4,8),true,(77787/250000)⟩⟩, ⟨.polynomial 37,[123, 161, 24],⟨areaIndex (4,8,9),false,(38147/250000)⟩⟩,
    ⟨.polynomial 39,[122, 160, 44],⟨areaIndex (3,6,8),false,(93407/200000)⟩⟩, ⟨.polynomial 1,[123, 26, 23],⟨areaIndex (3,5,9),false,(428701/1000000)⟩⟩,
    ⟨.polynomial 40,[162, 13, 145],⟨areaIndex (3,5,9),true,(336993/1000000)⟩⟩, ⟨.polynomial 74,[124, 161, 40],⟨areaIndex (3,7,8),false,(538053/1000000)⟩⟩,
    ⟨.polynomial 2,[64, 29, 22],⟨areaIndex (3,1,8),true,(728141/1000000)⟩⟩, ⟨.polynomial 2,[126, 30, 23],⟨areaIndex (3,1,9),false,(122549/250000)⟩⟩,
    ⟨.polynomial 41,[164, 20, 143],⟨areaIndex (3,1,9),true,(217199/500000)⟩⟩, ⟨.polynomial 41,[1, 165, 144],⟨areaIndex (3,7,9),false,(76049/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(76049/250000)⟩, ⟨areaIndex (3,1,9),true,(217199/500000)⟩, ⟨areaIndex (3,1,9),false,(122549/250000)⟩,
    ⟨areaIndex (3,1,8),true,(728141/1000000)⟩, ⟨areaIndex (3,7,8),false,(538053/1000000)⟩, ⟨areaIndex (3,5,9),true,(336993/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(428701/1000000)⟩, ⟨areaIndex (3,6,8),false,(93407/200000)⟩, ⟨areaIndex (4,8,9),false,(38147/250000)⟩,
    ⟨areaIndex (3,4,8),true,(77787/250000)⟩, ⟨areaIndex (3,4,1),true,(704657/1000000)⟩, ⟨areaIndex (2,1,9),true,(493831/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 42,[22, 33, 34],⟨areaIndex (3,7,8),true,(226087/500000)⟩⟩, ⟨.polynomial 43,[58, 44, 148],⟨areaIndex (4,1,8),true,(13789/40000)⟩⟩,
    ⟨.polynomial 75,[161, 45, 31],⟨areaIndex (4,7,8),true,(164467/500000)⟩⟩, ⟨.polynomial 76,[23, 162, 145],⟨areaIndex (4,6,9),false,(208161/1000000)⟩⟩,
    ⟨.polynomial 44,[48, 56, 151],⟨areaIndex (5,1,8),true,(215697/500000)⟩⟩, ⟨.polynomial 45,[87, 156, 51],⟨areaIndex (5,1,6),false,(72033/250000)⟩⟩,
    ⟨.polynomial 46,[59, 58, 35],⟨areaIndex (5,7,8),true,(205599/500000)⟩⟩, ⟨.polynomial 77,[58, 47, 21, 193, 44],⟨areaIndex (0,3,4),true,(492993/1000000)⟩⟩,
    ⟨.polynomial 47,[199, 9, 59, 186, 21],⟨areaIndex (2,3,1),true,(77251/500000)⟩⟩, ⟨.polynomial 48,[60, 8, 23, 175, 138],⟨areaIndex (0,3,7),true,(18599/125000)⟩⟩,
    ⟨.polynomial 78,[141, 10, 15, 176, 11],⟨areaIndex (3,5,7),false,(17961/50000)⟩⟩, ⟨.polynomial 79,[3, 8, 195, 20, 95],⟨areaIndex (3,4,7),true,(215349/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(215349/500000)⟩, ⟨areaIndex (3,5,7),false,(17961/50000)⟩, ⟨areaIndex (0,3,7),true,(18599/125000)⟩,
    ⟨areaIndex (2,3,1),true,(77251/500000)⟩, ⟨areaIndex (0,3,4),true,(492993/1000000)⟩, ⟨areaIndex (5,7,8),true,(205599/500000)⟩,
    ⟨areaIndex (5,1,6),false,(72033/250000)⟩, ⟨areaIndex (5,1,8),true,(215697/500000)⟩, ⟨areaIndex (4,6,9),false,(208161/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(164467/500000)⟩, ⟨areaIndex (4,1,8),true,(13789/40000)⟩, ⟨areaIndex (3,7,8),true,(226087/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 11,[198, 171, 197, 53, 24],⟨areaIndex (4,1,6),true,(41863/250000)⟩⟩, ⟨.polynomial 50,[102, 34, 183, 176, 145],⟨areaIndex (4,5,9),true,(34083/200000)⟩⟩,
    ⟨.polynomial 52,[103, 165, 182, 0, 20],⟨areaIndex (4,5,6),true,(124393/1000000)⟩⟩, ⟨.polynomial 16,[183, 45, 182, 166, 21],⟨areaIndex (5,6,8),true,(200021/1000000)⟩⟩,
    ⟨.polynomial 17,[206, 26, 202, 7, 152],⟨areaIndex (0,3,1),true,(174439/1000000)⟩⟩, ⟨.polynomial 18,[0, 15, 203, 20, 150],⟨areaIndex (0,1,8),true,(585727/1000000)⟩⟩,
    ⟨.polynomial 18,[1, 16, 204, 21, 55],⟨areaIndex (3,4,1),true,(36947/50000)⟩⟩, ⟨.polynomial 55,[10, 164, 30, 185, 21],⟨areaIndex (2,1,7),true,(123001/1000000)⟩⟩,
    ⟨.polynomial 56,[1, 167, 23, 7, 35],⟨areaIndex (3,1,6),true,(174283/500000)⟩⟩, ⟨.polynomial 57,[0, 47, 22, 168, 150],⟨areaIndex (1,6,9),true,(71973/500000)⟩⟩,
    ⟨.polynomial 58,[188, 48, 25, 167, 24],⟨areaIndex (1,7,8),true,(178843/1000000)⟩⟩, ⟨.polynomial 80,[208, 165, 48, 182, 19],⟨areaIndex (0,6,7),true,(25179/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(25179/200000)⟩, ⟨areaIndex (1,7,8),true,(178843/1000000)⟩, ⟨areaIndex (1,6,9),true,(71973/500000)⟩,
    ⟨areaIndex (3,1,6),true,(174283/500000)⟩, ⟨areaIndex (2,1,7),true,(123001/1000000)⟩, ⟨areaIndex (3,4,1),true,(36947/50000)⟩,
    ⟨areaIndex (0,1,8),true,(585727/1000000)⟩, ⟨areaIndex (0,3,1),true,(174439/1000000)⟩, ⟨areaIndex (5,6,8),true,(200021/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(124393/1000000)⟩, ⟨areaIndex (4,5,9),true,(34083/200000)⟩, ⟨areaIndex (4,1,6),true,(41863/250000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 60,[9, 171, 11, 8, 18],⟨areaIndex (4,6,8),true,(31279/200000)⟩⟩, ⟨.polynomial 81,[15, 18, 207, 24, 14],⟨areaIndex (0,7,8),true,(143693/500000)⟩⟩,
    ⟨.polynomial 62,[14, 171, 192, 44, 26],⟨areaIndex (4,1,7),true,(3469/15625)⟩⟩, ⟨.polynomial 82,[41, 24, 1, 36, 31],⟨areaIndex (0,4,8),true,(111833/250000)⟩⟩,
    ⟨.polynomial 21,[0, 61, 208, 37, 36],⟨areaIndex (0,3,8),true,(58669/125000)⟩⟩, ⟨.polynomial 22,[0, 24, 11, 196, 158],⟨areaIndex (0,5,8),true,(380541/500000)⟩⟩,
    ⟨.polynomial 22,[1, 25, 12, 197, 167],⟨areaIndex (3,1,8),true,(372019/500000)⟩⟩, ⟨.polynomial 22,[168, 160, 13, 198, 2],⟨areaIndex (5,1,8),false,(529219/1000000)⟩⟩,
    ⟨.polynomial 22,[169, 161, 3, 27, 199],⟨areaIndex (0,1,8),false,(325943/500000)⟩⟩, ⟨.polynomial 83,[170, 40, 4, 17, 200],⟨areaIndex (0,6,8),false,(207761/500000)⟩⟩,
    ⟨.polynomial 23,[4, 67, 214, 201, 173],⟨areaIndex (5,8,9),true,(248727/1000000)⟩⟩, ⟨.polynomial 84,[5, 182, 17, 19, 1],⟨areaIndex (5,1,8),true,(226147/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(226147/500000)⟩, ⟨areaIndex (5,8,9),true,(248727/1000000)⟩, ⟨areaIndex (0,6,8),false,(207761/500000)⟩,
    ⟨areaIndex (0,1,8),false,(325943/500000)⟩, ⟨areaIndex (5,1,8),false,(529219/1000000)⟩, ⟨areaIndex (3,1,8),true,(372019/500000)⟩,
    ⟨areaIndex (0,5,8),true,(380541/500000)⟩, ⟨areaIndex (0,3,8),true,(58669/125000)⟩, ⟨areaIndex (0,4,8),true,(111833/250000)⟩,
    ⟨areaIndex (4,1,7),true,(3469/15625)⟩, ⟨areaIndex (0,7,8),true,(143693/500000)⟩, ⟨areaIndex (4,6,8),true,(31279/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 85,[18, 1, 216, 0, 173],⟨areaIndex (1,8,9),true,(229391/1000000)⟩⟩, ⟨.polynomial 86,[11, 2, 217, 30, 174],⟨areaIndex (7,8,9),true,(67029/500000)⟩⟩,
    ⟨.polynomial 25,[217, 3, 211, 205, 173],⟨areaIndex (3,8,9),true,(97817/1000000)⟩⟩, ⟨.polynomial 87,[48, 1, 0, 36, 47],⟨areaIndex (3,7,8),true,(242113/500000)⟩⟩,
    ⟨.polynomial 87,[49, 2, 1, 37, 44],⟨areaIndex (4,8,9),true,(137323/1000000)⟩⟩, ⟨.polynomial 64,[208, 188, 10, 25, 9],⟨areaIndex (3,6,8),true,(40317/100000)⟩⟩,
    ⟨.polynomial 64,[209, 189, 11, 26, 49],⟨areaIndex (5,1,8),true,(9137/20000)⟩⟩, ⟨.polynomial 65,[210, 6, 4, 0, 172],⟨areaIndex (5,8,9),true,(63703/250000)⟩⟩,
    ⟨.polynomial 66,[2, 21, 4, 191, 173],⟨areaIndex (6,7,8),true,(36599/250000)⟩⟩, ⟨.polynomial 67,[29, 8, 1, 192, 13],⟨areaIndex (6,8,9),true,(131477/1000000)⟩⟩,
    ⟨.polynomial 88,[63, 219, 226, 57, 62],⟨areaIndex (0,2,9),true,(30081/100000)⟩⟩, ⟨.polynomial 89,[60, 55, 227, 217, 8],⟨areaIndex (0,4,9),false,(11947/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(11947/25000)⟩, ⟨areaIndex (0,2,9),true,(30081/100000)⟩, ⟨areaIndex (6,8,9),true,(131477/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(36599/250000)⟩, ⟨areaIndex (5,8,9),true,(63703/250000)⟩, ⟨areaIndex (5,1,8),true,(9137/20000)⟩,
    ⟨areaIndex (3,6,8),true,(40317/100000)⟩, ⟨areaIndex (4,8,9),true,(137323/1000000)⟩, ⟨areaIndex (3,7,8),true,(242113/500000)⟩,
    ⟨areaIndex (3,8,9),true,(97817/1000000)⟩, ⟨areaIndex (7,8,9),true,(67029/500000)⟩, ⟨areaIndex (1,8,9),true,(229391/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 68,[65, 9, 228, 49, 64],⟨areaIndex (0,3,9),true,(288297/1000000)⟩⟩, ⟨.polynomial 70,[227, 67, 72, 219, 49],⟨areaIndex (2,4,9),true,(89617/500000)⟩⟩,
    ⟨.polynomial 71,[220, 12, 11, 68, 58],⟨areaIndex (3,7,9),true,(135569/500000)⟩⟩, ⟨.polynomial 29,[56, 29, 52, 202, 133],⟨areaIndex (3,6,9),true,(176861/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[35, 238, 34, 175, 174, 173, 172],⟨areaIndex (0,1,9),true,(214153/500000)⟩⟩, ⟨.polynomial 90,[57, 15],⟨areaIndex (4,7,8),false,(405209/1000000)⟩⟩,
    ⟨.polynomial 91,[7, 234, 227],⟨areaIndex (0,2,8),true,(48681/100000)⟩⟩, ⟨.polynomial 36,[6, 235, 16],⟨areaIndex (0,3,8),true,(239557/500000)⟩⟩,
    ⟨.polynomial 92,[241, 32, 215],⟨areaIndex (0,4,7),true,(62379/200000)⟩⟩, ⟨.polynomial 93,[193, 37, 30],⟨areaIndex (2,4,7),false,(645339/1000000)⟩⟩,
    ⟨.polynomial 94,[8, 231, 17],⟨areaIndex (2,4,8),true,(409557/1000000)⟩⟩, ⟨.polynomial 73,[47, 225, 32],⟨areaIndex (3,4,1),true,(372857/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(372857/500000)⟩, ⟨areaIndex (2,4,8),true,(409557/1000000)⟩, ⟨areaIndex (2,4,7),false,(645339/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(62379/200000)⟩, ⟨areaIndex (0,3,8),true,(239557/500000)⟩, ⟨areaIndex (0,2,8),true,(48681/100000)⟩,
    ⟨areaIndex (4,7,8),false,(405209/1000000)⟩, ⟨areaIndex (0,1,9),true,(214153/500000)⟩, ⟨areaIndex (3,6,9),true,(176861/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(135569/500000)⟩, ⟨areaIndex (2,4,9),true,(89617/500000)⟩, ⟨areaIndex (0,3,9),true,(288297/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 37,[230, 21, 19],⟨areaIndex (3,4,8),true,(16407/50000)⟩⟩, ⟨.polynomial 1,[191, 22, 17],⟨areaIndex (3,5,9),false,(399523/1000000)⟩⟩,
    ⟨.polynomial 40,[0, 230, 213],⟨areaIndex (3,6,9),false,(213523/1000000)⟩⟩, ⟨.polynomial 2,[192, 24, 26],⟨areaIndex (3,1,9),false,(472929/1000000)⟩⟩,
    ⟨.polynomial 41,[0, 230, 209],⟨areaIndex (3,7,9),false,(286929/1000000)⟩⟩, ⟨.polynomial 95,[13, 26, 19],⟨areaIndex (3,6,8),true,(81231/200000)⟩⟩,
    ⟨.polynomial 42,[15, 27, 28],⟨areaIndex (3,7,8),true,(503013/1000000)⟩⟩, ⟨.polynomial 43,[54, 42, 214],⟨areaIndex (4,1,8),true,(416847/1000000)⟩⟩,
    ⟨.polynomial 75,[227, 43, 23],⟨areaIndex (4,7,8),true,(395791/1000000)⟩⟩, ⟨.polynomial 75,[15, 228, 24],⟨areaIndex (4,6,8),false,(165813/1000000)⟩⟩,
    ⟨.polynomial 96,[260, 42, 15, 256, 37],⟨areaIndex (0,2,4),true,(582077/1000000)⟩⟩, ⟨.polynomial 77,[54, 43, 15, 257, 38],⟨areaIndex (0,3,4),true,(78721/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(78721/125000)⟩, ⟨areaIndex (0,2,4),true,(582077/1000000)⟩, ⟨areaIndex (4,6,8),false,(165813/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(395791/1000000)⟩, ⟨areaIndex (4,1,8),true,(416847/1000000)⟩, ⟨areaIndex (3,7,8),true,(503013/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(81231/200000)⟩, ⟨areaIndex (3,7,9),false,(286929/1000000)⟩, ⟨areaIndex (3,1,9),false,(472929/1000000)⟩,
    ⟨areaIndex (3,6,9),false,(213523/1000000)⟩, ⟨areaIndex (3,5,9),false,(399523/1000000)⟩, ⟨areaIndex (3,4,8),true,(16407/50000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 97,[24, 39, 258, 252, 19],⟨areaIndex (0,4,8),false,(576647/1000000)⟩⟩, ⟨.polynomial 98,[205, 10, 243, 7, 34],⟨areaIndex (3,4,6),false,(358209/1000000)⟩⟩,
    ⟨.polynomial 99,[206, 9, 244, 7, 35],⟨areaIndex (3,4,7),false,(261011/500000)⟩⟩, ⟨.polynomial 100,[2, 211, 4, 7, 16],⟨areaIndex (0,4,1),false,(801961/1000000)⟩⟩,
    ⟨.polynomial 101,[3, 18, 5, 7, 17],⟨areaIndex (0,4,7),false,(346111/1000000)⟩⟩, ⟨.polynomial 102,[5, 50, 20, 17, 2],⟨areaIndex (0,4,1),true,(142677/200000)⟩⟩,
    ⟨.polynomial 102,[6, 51, 21, 18, 2],⟨areaIndex (3,4,7),true,(92873/200000)⟩⟩, ⟨.polynomial 102,[3, 4, 7, 52, 22],⟨areaIndex (3,4,1),false,(223491/250000)⟩⟩,
    ⟨.polynomial 103,[8, 12, 2, 19, 0],⟨areaIndex (0,4,8),true,(555511/1000000)⟩⟩, ⟨.polynomial 103,[8, 1, 3, 20, 13],⟨areaIndex (0,3,4),false,(84387/125000)⟩⟩,
    ⟨.polynomial 104,[10, 241, 267, 3, 5],⟨areaIndex (3,4,6),true,(293993/1000000)⟩⟩, ⟨.polynomial 104,[6, 9, 11, 242, 4],⟨areaIndex (0,4,6),false,(140863/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(140863/1000000)⟩, ⟨areaIndex (3,4,6),true,(293993/1000000)⟩, ⟨areaIndex (0,3,4),false,(84387/125000)⟩,
    ⟨areaIndex (0,4,8),true,(555511/1000000)⟩, ⟨areaIndex (3,4,1),false,(223491/250000)⟩, ⟨areaIndex (3,4,7),true,(92873/200000)⟩,
    ⟨areaIndex (0,4,1),true,(142677/200000)⟩, ⟨areaIndex (0,4,7),false,(346111/1000000)⟩, ⟨areaIndex (0,4,1),false,(801961/1000000)⟩,
    ⟨areaIndex (3,4,7),false,(261011/500000)⟩, ⟨areaIndex (3,4,6),false,(358209/1000000)⟩, ⟨areaIndex (0,4,8),false,(576647/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 105,[2, 14, 0, 216, 1],⟨areaIndex (0,4,8),false,(544143/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(544143/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,4,8)) (low := (555511/1000000)) (high := (544143/1000000)) hb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpppppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
