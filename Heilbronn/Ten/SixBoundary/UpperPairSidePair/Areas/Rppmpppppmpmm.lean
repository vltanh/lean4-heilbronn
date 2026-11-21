module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmpppppmpmm

/-! Scalar-area row `rppmpppppmpmm` of the six-contact IIRR proof. -/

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


namespace rppmpppppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,9),false,(156203803/215875000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩,
    ⟨areaIndex (5,1,7),true,(279/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,1),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,9) false ((156203803/215875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (4,1,8) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (4,1,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (4,1,9) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨0,2,5,1,9⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,5,1,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,0,1,8,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,1,7⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨5,0,3,1,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,2,5,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,3,4,6,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,4,5,7,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,1,7⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,5,1,7,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (0,3,8,9) [7] true)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,7) [9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,9,5) [7] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,9,6) [7] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def terms35 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply signed_clause hs terms35 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).2
  change 11*sarea (W 5) (W 9) (W 9) ≤ max (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + max (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + max (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 5) (W 9) (W 8) ≤ 3*sarea (W 5) (W 9) (W 8) := by
    have hd : sarea (W 5) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms36 : SignedPoly := [(3,[(1,8,3)]), (5,[(1,8,4)]), (-11,[(1,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply signed_clause hs terms36 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).2
  change 11*sarea (W 1) (W 8) (W 9) ≤ max (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + max (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + max (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms37 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 9)).2
  change 11*sarea (W 6) (W 9) (W 9) ≤ max (3*sarea (W 6) (W 9) (W 3)) (5*sarea (W 6) (W 9) (W 3)) + max (3*sarea (W 6) (W 9) (W 4)) (5*sarea (W 6) (W 9) (W 4)) + max (3*sarea (W 6) (W 9) (W 8)) (5*sarea (W 6) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 9) (W 3) ≤ 3*sarea (W 6) (W 9) (W 3) := by
    have hd : sarea (W 6) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 9) (W 4) ≤ 5*sarea (W 6) (W 9) (W 4) := by
    have hd : 0 < sarea (W 6) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (6,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 6) (W 9) (W 8) ≤ 3*sarea (W 6) (W 9) (W 8) := by
    have hd : sarea (W 6) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel38 : Relation := (.fan (3,4,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (3,5,1) 6)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (3,5,9) 7)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,1,8) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,6,8) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (4,5,8) 9)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (4,6,8) 9)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (4,7,8) 9)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (5,1,8) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨4,3,1,6,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨5,0,3,1,6⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨1,0,3,5,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨1,0,4,6,9⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨1,5,6,7,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨6,3,4,5,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨6,3,4,1,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def terms59 : SignedPoly := [(3,[(6,8,3)]), (5,[(6,8,4)]), (-11,[(6,8,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply signed_clause hs terms59 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).2
  change 11*sarea (W 6) (W 8) (W 9) ≤ max (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + max (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + max (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel60 : Relation := (.fan (0,5,1) 6)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.fan (3,4,1) 6)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.fan (3,4,6) 7)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (3,1,9) 7)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.fan (5,1,7) 6)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.fan (5,1,9) 6)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨3,4,1,6,7⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨1,0,2,3,5⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨1,0,3,5,9⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨6,4,7,8,9⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.fan (3,6,9) 7)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (4,1,7) 6)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨6,3,1,7,8⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨3,4,6,7,8⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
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
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,9) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel),
    clause35_holds p hs,
    clause36_holds p hs,
    clause37_holds p hs,
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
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
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    clause59_holds p hs,
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[5, 36, 24],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 1,[6, 33, 22],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 2,[0, 38, 25],⟨areaIndex (4,6,9),false,(361371/1000000)⟩⟩, ⟨.polynomial 3,[72, 63, 70, 65, 20],⟨areaIndex (0,1,9),true,(185977/1000000)⟩⟩,
    ⟨.polynomial 4,[74, 58, 73, 61, 22],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 5,[74, 57, 73, 59, 23],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩,
    ⟨.polynomial 6,[72, 50, 70, 53, 13],⟨areaIndex (0,3,5),true,(28687/200000)⟩⟩, ⟨.polynomial 7,[2, 56, 62, 58, 15],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩,
    ⟨.polynomial 8,[59, 53, 58, 55, 20],⟨areaIndex (3,1,7),true,(103849/1000000)⟩⟩, ⟨.polynomial 9,[25, 7, 72, 41, 43],⟨areaIndex (0,4,9),false,(267401/500000)⟩⟩,
    ⟨.polynomial 10,[2, 45, 63, 61, 24],⟨areaIndex (3,4,7),true,(98543/1000000)⟩⟩, ⟨.polynomial 11,[62, 43, 59, 45, 21],⟨areaIndex (4,1,9),true,(75709/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(75709/200000)⟩, ⟨areaIndex (3,4,7),true,(98543/1000000)⟩, ⟨areaIndex (0,4,9),false,(267401/500000)⟩,
    ⟨areaIndex (3,1,7),true,(103849/1000000)⟩, ⟨areaIndex (2,3,4),true,(1851/15625)⟩, ⟨areaIndex (0,3,5),true,(28687/200000)⟩,
    ⟨areaIndex (2,1,8),true,(325223/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,1,9),true,(185977/1000000)⟩,
    ⟨areaIndex (4,6,9),false,(361371/1000000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,6,8),false,(547371/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[1, 44, 60, 45, 22],⟨areaIndex (4,7,9),true,(51483/500000)⟩⟩, ⟨.polynomial 13,[6, 41, 75, 57, 22],⟨areaIndex (0,5,9),true,(19133/100000)⟩⟩,
    ⟨.polynomial 14,[83, 43, 76, 8, 27],⟨areaIndex (0,1,8),true,(94711/500000)⟩⟩, ⟨.polynomial 15,[77, 49, 0, 52, 19],⟨areaIndex (0,4,1),true,(14301/40000)⟩⟩,
    ⟨.polynomial 16,[67, 39, 59, 52, 14],⟨areaIndex (3,1,6),true,(33063/200000)⟩⟩, ⟨.polynomial 17,[54, 39, 51, 47, 21],⟨areaIndex (4,1,7),true,(85587/250000)⟩⟩,
    ⟨.polynomial 18,[54, 39, 52, 41, 16],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 19,[84, 53, 4, 68, 35],⟨areaIndex (3,1,8),true,(169873/500000)⟩⟩,
    ⟨.polynomial 20,[5, 53, 79, 54, 36],⟨areaIndex (1,7,8),true,(80907/500000)⟩⟩, ⟨.polynomial 21,[27, 26, 1, 53, 70],⟨areaIndex (1,8,9),false,(14709/50000)⟩⟩,
    ⟨.polynomial 22,[71, 42, 63, 54, 28],⟨areaIndex (4,6,8),true,(837/2500)⟩⟩, ⟨.polynomial 23,[0, 2, 56, 4, 28],⟨areaIndex (6,7,8),true,(6237/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(6237/50000)⟩, ⟨areaIndex (4,6,8),true,(837/2500)⟩, ⟨areaIndex (1,8,9),false,(14709/50000)⟩,
    ⟨areaIndex (1,7,8),true,(80907/500000)⟩, ⟨areaIndex (3,1,8),true,(169873/500000)⟩, ⟨areaIndex (1,6,8),true,(133713/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(85587/250000)⟩, ⟨areaIndex (3,1,6),true,(33063/200000)⟩, ⟨areaIndex (0,4,1),true,(14301/40000)⟩,
    ⟨areaIndex (0,1,8),true,(94711/500000)⟩, ⟨areaIndex (0,5,9),true,(19133/100000)⟩, ⟨areaIndex (4,7,9),true,(51483/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[58, 44, 56, 5, 23],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 25,[21, 12, 83, 13, 15],⟨areaIndex (1,7,9),true,(101633/1000000)⟩⟩,
    ⟨.polynomial 26,[74, 46, 66, 58, 23],⟨areaIndex (3,8,9),true,(19147/200000)⟩⟩, ⟨.polynomial 27,[75, 46, 65, 59, 33],⟨areaIndex (4,7,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 28,[56, 47, 53, 2, 6],⟨areaIndex (5,7,9),true,(12033/100000)⟩⟩, ⟨.polynomial 29,[39],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩,
    ⟨.polynomial 30,[36],⟨areaIndex (0,3,9),true,(147/500)⟩⟩, ⟨.polynomial 31,[41],⟨areaIndex (3,4,6),true,(403/1000)⟩⟩,
    ⟨.polynomial 32,[42],⟨areaIndex (3,4,7),true,(27/250)⟩⟩, ⟨.polynomial 33,[39],⟨areaIndex (3,5,9),true,(147/500)⟩⟩,
    ⟨.polynomial 34,[40],⟨areaIndex (3,6,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[46, 43, 38, 37, 36, 35],⟨areaIndex (3,1,9),false,(8213/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(8213/12500)⟩, ⟨areaIndex (3,6,9),true,(147/500)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩,
    ⟨areaIndex (3,4,7),true,(27/250)⟩, ⟨areaIndex (3,4,6),true,(403/1000)⟩, ⟨areaIndex (0,3,9),true,(147/500)⟩,
    ⟨areaIndex (0,3,4),true,(403/1000)⟩, ⟨areaIndex (5,7,9),true,(12033/100000)⟩, ⟨areaIndex (4,7,9),true,(279/2500)⟩,
    ⟨areaIndex (3,8,9),true,(19147/200000)⟩, ⟨areaIndex (1,7,9),true,(101633/1000000)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[2, 61],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[17, 42, 40, 39, 38, 37],⟨areaIndex (1,8,9),false,(240693/1000000)⟩⟩,
    ⟨.polynomial 36,[43, 13],⟨areaIndex (3,1,8),false,(353321/500000)⟩⟩, ⟨.polynomial 37,[4, 59],⟨areaIndex (4,6,9),true,(1161/5000)⟩⟩,
    ⟨.polynomial 38,[88, 13, 72],⟨areaIndex (3,4,8),true,(56347/200000)⟩⟩, ⟨.polynomial 39,[87, 24, 72],⟨areaIndex (3,5,1),true,(70263/200000)⟩⟩,
    ⟨.polynomial 40,[87, 80, 13],⟨areaIndex (3,5,9),true,(30633/100000)⟩⟩, ⟨.polynomial 41,[34, 82, 22],⟨areaIndex (3,1,8),true,(358663/1000000)⟩⟩,
    ⟨.polynomial 42,[86, 83, 20],⟨areaIndex (3,6,8),true,(15537/50000)⟩⟩, ⟨.polynomial 43,[8, 77, 70],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 0,[51, 82, 27],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 1,[52, 79, 22],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,6,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩,
    ⟨areaIndex (3,6,8),true,(15537/50000)⟩, ⟨areaIndex (3,1,8),true,(358663/1000000)⟩, ⟨areaIndex (3,5,9),true,(30633/100000)⟩,
    ⟨areaIndex (3,5,1),true,(70263/200000)⟩, ⟨areaIndex (3,4,8),true,(56347/200000)⟩, ⟨areaIndex (4,6,9),true,(1161/5000)⟩,
    ⟨areaIndex (3,1,8),false,(353321/500000)⟩, ⟨areaIndex (1,8,9),false,(240693/1000000)⟩, ⟨areaIndex (4,5,9),true,(1161/5000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 2,[84, 8, 71],⟨areaIndex (4,1,9),true,(2091/5000)⟩⟩, ⟨.polynomial 2,[1, 85, 72],⟨areaIndex (4,6,9),false,(313741/1000000)⟩⟩,
    ⟨.polynomial 44,[10, 82, 70],⟨areaIndex (4,6,8),true,(2091/5000)⟩⟩, ⟨.polynomial 45,[23, 83, 70],⟨areaIndex (4,7,8),true,(186/625)⟩⟩,
    ⟨.polynomial 46,[83, 78, 33],⟨areaIndex (5,1,8),true,(319713/1000000)⟩⟩, ⟨.polynomial 47,[123, 37, 122, 23, 71],⟨areaIndex (0,3,1),true,(2619/25000)⟩⟩,
    ⟨.polynomial 3,[123, 40, 121, 116, 71],⟨areaIndex (0,1,9),true,(205641/1000000)⟩⟩, ⟨.polynomial 4,[125, 109, 124, 47, 73],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩,
    ⟨.polynomial 6,[2, 13, 25, 14, 20],⟨areaIndex (0,3,5),true,(206041/1000000)⟩⟩, ⟨.polynomial 7,[1, 16, 112, 108, 18],⟨areaIndex (2,3,4),true,(33989/250000)⟩⟩,
    ⟨.polynomial 8,[109, 103, 25, 16, 70],⟨areaIndex (3,1,7),true,(23523/200000)⟩⟩, ⟨.polynomial 10,[1, 41, 112, 110, 73],⟨areaIndex (3,4,7),true,(14021/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14021/125000)⟩, ⟨areaIndex (3,1,7),true,(23523/200000)⟩, ⟨areaIndex (2,3,4),true,(33989/250000)⟩,
    ⟨areaIndex (0,3,5),true,(206041/1000000)⟩, ⟨areaIndex (2,3,1),true,(22383/200000)⟩, ⟨areaIndex (0,1,9),true,(205641/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(2619/25000)⟩, ⟨areaIndex (5,1,8),true,(319713/1000000)⟩, ⟨areaIndex (4,7,8),true,(186/625)⟩,
    ⟨areaIndex (4,6,8),true,(2091/5000)⟩, ⟨areaIndex (4,6,9),false,(313741/1000000)⟩, ⟨areaIndex (4,1,9),true,(2091/5000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 48,[71, 13, 19, 96, 94],⟨areaIndex (3,4,6),false,(166761/250000)⟩⟩, ⟨.polynomial 12,[1, 93, 109, 9, 71],⟨areaIndex (4,7,9),true,(55877/500000)⟩⟩,
    ⟨.polynomial 49,[99, 11, 16, 98, 67],⟨areaIndex (4,5,6),true,(21213/200000)⟩⟩, ⟨.polynomial 50,[6, 94, 124, 21, 78],⟨areaIndex (3,5,6),true,(102809/1000000)⟩⟩,
    ⟨.polynomial 51,[133, 115, 48, 8, 78],⟨areaIndex (0,3,1),true,(26393/250000)⟩⟩, ⟨.polynomial 52,[0, 12, 127, 21, 74],⟨areaIndex (0,1,8),true,(217239/1000000)⟩⟩,
    ⟨.polynomial 15,[128, 100, 0, 103, 70],⟨areaIndex (0,4,1),true,(361903/1000000)⟩⟩, ⟨.polynomial 53,[0, 90, 12, 103, 19],⟨areaIndex (0,1,6),true,(105617/1000000)⟩⟩,
    ⟨.polynomial 17,[105, 47, 102, 98, 72],⟨areaIndex (4,1,7),true,(353179/1000000)⟩⟩, ⟨.polynomial 18,[105, 44, 103, 92, 21],⟨areaIndex (1,6,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 54,[1, 45, 21, 49, 75],⟨areaIndex (1,7,9),true,(79999/500000)⟩⟩, ⟨.polynomial 55,[102, 50, 101, 1, 75],⟨areaIndex (1,6,7),true,(98813/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(98813/1000000)⟩, ⟨areaIndex (1,7,9),true,(79999/500000)⟩, ⟨areaIndex (1,6,8),true,(155321/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(353179/1000000)⟩, ⟨areaIndex (0,1,6),true,(105617/1000000)⟩, ⟨areaIndex (0,4,1),true,(361903/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(217239/1000000)⟩, ⟨areaIndex (0,3,1),true,(26393/250000)⟩, ⟨areaIndex (3,5,6),true,(102809/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(21213/200000)⟩, ⟨areaIndex (4,7,9),true,(55877/500000)⟩, ⟨areaIndex (3,4,6),false,(166761/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 56,[8, 21, 27, 9, 11],⟨areaIndex (5,6,8),true,(22773/200000)⟩⟩, ⟨.polynomial 57,[41, 96, 38, 109, 23],⟨areaIndex (3,1,6),true,(103303/500000)⟩⟩,
    ⟨.polynomial 20,[8, 22, 133, 108, 90],⟨areaIndex (1,7,8),true,(178081/1000000)⟩⟩, ⟨.polynomial 23,[24, 0, 23, 5, 80],⟨areaIndex (6,7,8),true,(82289/500000)⟩⟩,
    ⟨.polynomial 24,[110, 96, 108, 6, 29],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 26,[125, 97, 42, 109, 27],⟨areaIndex (3,8,9),true,(22943/200000)⟩⟩,
    ⟨.polynomial 58,[29, 103, 110, 106, 40],⟨areaIndex (4,5,9),true,(269387/1000000)⟩⟩, ⟨.polynomial 28,[107, 98, 104, 8, 41],⟨areaIndex (5,7,9),true,(169621/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[91, 41, 83, 82, 81, 80],⟨areaIndex (3,1,9),false,(631541/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[17, 18, 8, 84, 83, 82, 81],⟨areaIndex (5,6,9),true,(13339/125000)⟩⟩,
    ⟨.polynomial 59,[35, 102],⟨areaIndex (3,6,8),false,(50343/100000)⟩⟩, ⟨.polynomial 60,[144, 15, 114],⟨areaIndex (0,5,1),true,(291617/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(291617/1000000)⟩, ⟨areaIndex (3,6,8),false,(50343/100000)⟩, ⟨areaIndex (5,6,9),true,(13339/125000)⟩,
    ⟨areaIndex (3,1,9),false,(631541/1000000)⟩, ⟨areaIndex (5,7,9),true,(169621/1000000)⟩, ⟨areaIndex (4,5,9),true,(269387/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(22943/200000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩, ⟨areaIndex (6,7,8),true,(82289/500000)⟩,
    ⟨areaIndex (1,7,8),true,(178081/1000000)⟩, ⟨areaIndex (3,1,6),true,(103303/500000)⟩, ⟨areaIndex (5,6,8),true,(22773/200000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 61,[52, 10, 120],⟨areaIndex (3,4,1),true,(351303/500000)⟩⟩, ⟨.polynomial 61,[96, 11, 121],⟨areaIndex (3,4,6),false,(332899/500000)⟩⟩,
    ⟨.polynomial 62,[0, 26, 128],⟨areaIndex (4,6,7),false,(46063/100000)⟩⟩, ⟨.polynomial 38,[135, 9, 119],⟨areaIndex (3,4,8),true,(60143/200000)⟩⟩,
    ⟨.polynomial 39,[24, 14, 119],⟨areaIndex (3,5,1),true,(80483/200000)⟩⟩, ⟨.polynomial 40,[134, 127, 9],⟨areaIndex (3,5,9),true,(355621/1000000)⟩⟩,
    ⟨.polynomial 41,[31, 129, 15],⟨areaIndex (3,1,8),true,(48587/125000)⟩⟩, ⟨.polynomial 63,[32, 129, 20],⟨areaIndex (3,1,9),true,(370613/1000000)⟩⟩,
    ⟨.polynomial 42,[134, 131, 16],⟨areaIndex (3,6,8),true,(175289/500000)⟩⟩, ⟨.polynomial 42,[10, 135, 17],⟨areaIndex (3,7,8),false,(61463/250000)⟩⟩,
    ⟨.polynomial 43,[15, 126, 119],⟨areaIndex (4,5,8),true,(455387/1000000)⟩⟩, ⟨.polynomial 0,[100, 131, 25],⟨areaIndex (4,6,8),false,(9701/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(9701/20000)⟩, ⟨areaIndex (4,5,8),true,(455387/1000000)⟩, ⟨areaIndex (3,7,8),false,(61463/250000)⟩,
    ⟨areaIndex (3,6,8),true,(175289/500000)⟩, ⟨areaIndex (3,1,9),true,(370613/1000000)⟩, ⟨areaIndex (3,1,8),true,(48587/125000)⟩,
    ⟨areaIndex (3,5,9),true,(355621/1000000)⟩, ⟨areaIndex (3,5,1),true,(80483/200000)⟩, ⟨areaIndex (3,4,8),true,(60143/200000)⟩,
    ⟨areaIndex (4,6,7),false,(46063/100000)⟩, ⟨areaIndex (3,4,6),false,(332899/500000)⟩, ⟨areaIndex (3,4,1),true,(351303/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 1,[101, 128, 19],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩, ⟨.polynomial 2,[0, 133, 120],⟨areaIndex (4,6,9),false,(149237/500000)⟩⟩,
    ⟨.polynomial 45,[36, 130, 117],⟨areaIndex (4,7,8),true,(148877/500000)⟩⟩, ⟨.polynomial 64,[130, 126, 27],⟨areaIndex (5,1,7),true,(284813/1000000)⟩⟩,
    ⟨.polynomial 46,[131, 27, 30],⟨areaIndex (5,1,8),true,(181093/500000)⟩⟩, ⟨.polynomial 65,[132, 19, 124],⟨areaIndex (5,1,9),true,(36589/125000)⟩⟩,
    ⟨.polynomial 4,[172, 156, 171, 44, 120],⟨areaIndex (2,3,1),true,(28581/250000)⟩⟩, ⟨.polynomial 6,[38, 13, 72, 14, 22],⟨areaIndex (0,3,5),true,(246783/1000000)⟩⟩,
    ⟨.polynomial 66,[160, 16, 159, 44, 10],⟨areaIndex (2,3,4),true,(156183/1000000)⟩⟩, ⟨.polynomial 67,[20, 147, 45, 31, 19],⟨areaIndex (3,1,7),true,(33237/250000)⟩⟩,
    ⟨.polynomial 10,[1, 37, 159, 21, 120],⟨areaIndex (3,4,7),true,(30419/250000)⟩⟩, ⟨.polynomial 48,[118, 11, 19, 143, 141],⟨areaIndex (3,4,6),false,(317221/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(317221/500000)⟩, ⟨areaIndex (3,4,7),true,(30419/250000)⟩, ⟨areaIndex (3,1,7),true,(33237/250000)⟩,
    ⟨areaIndex (2,3,4),true,(156183/1000000)⟩, ⟨areaIndex (0,3,5),true,(246783/1000000)⟩, ⟨areaIndex (2,3,1),true,(28581/250000)⟩,
    ⟨areaIndex (5,1,9),true,(36589/125000)⟩, ⟨areaIndex (5,1,8),true,(181093/500000)⟩, ⟨areaIndex (5,1,7),true,(284813/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(148877/500000)⟩, ⟨areaIndex (4,6,9),false,(149237/500000)⟩, ⟨areaIndex (4,1,9),false,(242237/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 12,[1, 140, 156, 9, 118],⟨areaIndex (4,7,9),true,(11439/100000)⟩⟩, ⟨.polynomial 49,[146, 58, 14, 145, 114],⟨areaIndex (4,5,6),true,(110781/1000000)⟩⟩,
    ⟨.polynomial 50,[6, 141, 171, 21, 125],⟨areaIndex (3,5,6),true,(479/4000)⟩⟩, ⟨.polynomial 68,[180, 22, 27, 8, 124],⟨areaIndex (0,3,1),true,(919/8000)⟩⟩,
    ⟨.polynomial 52,[0, 11, 28, 21, 121],⟨areaIndex (0,1,8),true,(7861/31250)⟩⟩, ⟨.polynomial 69,[1, 11, 29, 21, 122],⟨areaIndex (0,1,9),true,(57509/250000)⟩⟩,
    ⟨.polynomial 15,[30, 148, 1, 151, 118],⟨areaIndex (0,4,1),true,(95531/250000)⟩⟩, ⟨.polynomial 53,[0, 138, 1, 151, 18],⟨areaIndex (0,1,6),true,(11751/100000)⟩⟩,
    ⟨.polynomial 18,[152, 39, 150, 139, 19],⟨areaIndex (1,6,8),true,(81573/500000)⟩⟩, ⟨.polynomial 55,[148, 42, 17, 0, 121],⟨areaIndex (1,6,7),true,(106673/1000000)⟩⟩,
    ⟨.polynomial 56,[7, 67, 25, 8, 10],⟨areaIndex (5,6,8),true,(140149/1000000)⟩⟩, ⟨.polynomial 57,[87, 142, 84, 155, 21],⟨areaIndex (3,1,6),true,(108587/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(108587/500000)⟩, ⟨areaIndex (5,6,8),true,(140149/1000000)⟩, ⟨areaIndex (1,6,7),true,(106673/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(81573/500000)⟩, ⟨areaIndex (0,1,6),true,(11751/100000)⟩, ⟨areaIndex (0,4,1),true,(95531/250000)⟩,
    ⟨areaIndex (0,1,9),true,(57509/250000)⟩, ⟨areaIndex (0,1,8),true,(7861/31250)⟩, ⟨areaIndex (0,3,1),true,(919/8000)⟩,
    ⟨areaIndex (3,5,6),true,(479/4000)⟩, ⟨areaIndex (4,5,6),true,(110781/1000000)⟩, ⟨areaIndex (4,7,9),true,(11439/100000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 70,[88, 44, 162, 69, 37],⟨areaIndex (4,6,7),true,(209001/1000000)⟩⟩, ⟨.polynomial 71,[0, 141, 81, 45, 25],⟨areaIndex (6,7,9),true,(59429/500000)⟩⟩,
    ⟨.polynomial 72,[15, 46, 164, 23, 35],⟨areaIndex (3,7,8),true,(103589/1000000)⟩⟩, ⟨.polynomial 20,[10, 24, 182, 157, 139],⟨areaIndex (1,7,8),true,(192211/1000000)⟩⟩,
    ⟨.polynomial 22,[36, 144, 31, 156, 28],⟨areaIndex (3,8,9),true,(62437/500000)⟩⟩, ⟨.polynomial 23,[74, 1, 26, 8, 130],⟨areaIndex (6,7,8),true,(35169/200000)⟩⟩,
    ⟨.polynomial 24,[160, 146, 158, 9, 30],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 59,[31, 147],⟨areaIndex (3,6,8),false,(467417/1000000)⟩⟩,
    ⟨.polynomial 60,[189, 12, 159],⟨areaIndex (0,5,1),true,(30351/100000)⟩⟩, ⟨.polynomial 61,[97, 9, 165],⟨areaIndex (3,4,1),true,(356587/500000)⟩⟩,
    ⟨.polynomial 62,[23, 172, 9],⟨areaIndex (3,4,6),true,(423677/1000000)⟩⟩, ⟨.polynomial 62,[23, 24, 173],⟨areaIndex (4,6,7),false,(209883/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,7),false,(209883/500000)⟩, ⟨areaIndex (3,4,6),true,(423677/1000000)⟩, ⟨areaIndex (3,4,1),true,(356587/500000)⟩,
    ⟨areaIndex (0,5,1),true,(30351/100000)⟩, ⟨areaIndex (3,6,8),false,(467417/1000000)⟩, ⟨areaIndex (1,8,9),true,(164343/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(35169/200000)⟩, ⟨areaIndex (3,8,9),true,(62437/500000)⟩, ⟨areaIndex (1,7,8),true,(192211/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(103589/1000000)⟩, ⟨areaIndex (6,7,9),true,(59429/500000)⟩, ⟨areaIndex (4,6,7),true,(209001/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 38,[180, 7, 164],⟨areaIndex (3,4,8),true,(155437/500000)⟩⟩, ⟨.polynomial 39,[22, 13, 164],⟨areaIndex (3,5,1),true,(107481/250000)⟩⟩,
    ⟨.polynomial 41,[28, 11, 10],⟨areaIndex (3,1,8),true,(107187/250000)⟩⟩, ⟨.polynomial 42,[177, 12, 9],⟨areaIndex (3,6,8),true,(186217/500000)⟩⟩,
    ⟨.polynomial 42,[8, 178, 10],⟨areaIndex (3,7,8),false,(49643/250000)⟩⟩, ⟨.polynomial 73,[179, 175, 15],⟨areaIndex (3,6,9),true,(152429/500000)⟩⟩,
    ⟨.polynomial 74,[174, 17, 20],⟨areaIndex (4,1,7),true,(204337/500000)⟩⟩, ⟨.polynomial 0,[144, 175, 22],⟨areaIndex (4,6,8),false,(19089/40000)⟩⟩,
    ⟨.polynomial 1,[145, 172, 13],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 2,[0, 177, 164],⟨areaIndex (4,6,9),false,(72507/250000)⟩⟩,
    ⟨.polynomial 45,[33, 174, 161],⟨areaIndex (4,7,8),true,(30039/100000)⟩⟩, ⟨.polynomial 46,[174, 24, 26],⟨areaIndex (5,1,8),true,(79259/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(79259/200000)⟩, ⟨areaIndex (4,7,8),true,(30039/100000)⟩, ⟨areaIndex (4,6,9),false,(72507/250000)⟩,
    ⟨areaIndex (4,1,9),false,(119007/250000)⟩, ⟨areaIndex (4,6,8),false,(19089/40000)⟩, ⟨areaIndex (4,1,7),true,(204337/500000)⟩,
    ⟨areaIndex (3,6,9),true,(152429/500000)⟩, ⟨areaIndex (3,7,8),false,(49643/250000)⟩, ⟨areaIndex (3,6,8),true,(186217/500000)⟩,
    ⟨areaIndex (3,1,8),true,(107187/250000)⟩, ⟨areaIndex (3,5,1),true,(107481/250000)⟩, ⟨areaIndex (3,4,8),true,(155437/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 4,[214, 198, 213, 39, 162],⟨areaIndex (2,3,1),true,(117111/1000000)⟩⟩, ⟨.polynomial 66,[201, 12, 200, 38, 8],⟨areaIndex (2,3,4),true,(101291/500000)⟩⟩,
    ⟨.polynomial 10,[0, 7, 199, 16, 160],⟨areaIndex (3,4,7),true,(150567/1000000)⟩⟩, ⟨.polynomial 48,[158, 7, 14, 183, 181],⟨areaIndex (3,4,6),false,(155549/250000)⟩⟩,
    ⟨.polynomial 68,[217, 14, 19, 3, 161],⟨areaIndex (0,3,1),true,(122609/1000000)⟩⟩, ⟨.polynomial 52,[0, 5, 20, 14, 158],⟨areaIndex (0,1,8),true,(290127/1000000)⟩⟩,
    ⟨.polynomial 18,[186, 23, 184, 173, 9],⟨areaIndex (1,6,8),true,(167691/1000000)⟩⟩, ⟨.polynomial 57,[20, 174, 13, 187, 9],⟨areaIndex (3,1,6),true,(233611/1000000)⟩⟩,
    ⟨.polynomial 75,[0, 26, 194, 1, 24],⟨areaIndex (1,6,7),true,(97/800)⟩⟩, ⟨.polynomial 72,[6, 27, 195, 10, 21],⟨areaIndex (3,7,8),true,(64813/500000)⟩⟩,
    ⟨.polynomial 72,[7, 28, 196, 11, 17],⟨areaIndex (4,6,7),true,(13701/50000)⟩⟩, ⟨.polynomial 20,[5, 12, 214, 189, 171],⟨areaIndex (1,7,8),true,(209097/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(209097/1000000)⟩, ⟨areaIndex (4,6,7),true,(13701/50000)⟩, ⟨areaIndex (3,7,8),true,(64813/500000)⟩,
    ⟨areaIndex (1,6,7),true,(97/800)⟩, ⟨areaIndex (3,1,6),true,(233611/1000000)⟩, ⟨areaIndex (1,6,8),true,(167691/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(290127/1000000)⟩, ⟨areaIndex (0,3,1),true,(122609/1000000)⟩, ⟨areaIndex (3,4,6),false,(155549/250000)⟩,
    ⟨areaIndex (3,4,7),true,(150567/1000000)⟩, ⟨areaIndex (2,3,4),true,(101291/500000)⟩, ⟨areaIndex (2,3,1),true,(117111/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 22,[23, 176, 20, 188, 16],⟨areaIndex (3,8,9),true,(3329/25000)⟩⟩, ⟨.polynomial 23,[106, 1, 14, 6, 162],⟨areaIndex (6,7,8),true,(93961/500000)⟩⟩,
    ⟨.polynomial 59,[18, 178],⟨areaIndex (3,6,8),false,(727/1600)⟩⟩, ⟨.polynomial 61,[28, 7, 195],⟨areaIndex (3,4,1),true,(46893/62500)⟩⟩,
    ⟨.polynomial 38,[208, 3, 192],⟨areaIndex (3,4,8),true,(7979/25000)⟩⟩, ⟨.polynomial 42,[203, 7, 3],⟨areaIndex (3,6,8),true,(102637/250000)⟩⟩,
    ⟨.polynomial 42,[3, 204, 4],⟨areaIndex (3,7,8),false,(173453/1000000)⟩⟩, ⟨.polynomial 74,[199, 8, 10],⟨areaIndex (4,1,7),true,(48827/100000)⟩⟩,
    ⟨.polynomial 66,[220, 3, 219, 17, 1],⟨areaIndex (2,3,4),true,(62963/250000)⟩⟩, ⟨.polynomial 76,[17, 2, 4, 207, 3],⟨areaIndex (3,4,7),false,(7623/40000)⟩⟩,
    ⟨.polynomial 10,[1, 2, 219, 6, 0],⟨areaIndex (2,4,1),true,(202281/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,1),true,(202281/200000)⟩, ⟨areaIndex (3,4,7),false,(7623/40000)⟩, ⟨areaIndex (2,3,4),true,(62963/250000)⟩,
    ⟨areaIndex (4,1,7),true,(48827/100000)⟩, ⟨areaIndex (3,7,8),false,(173453/1000000)⟩, ⟨areaIndex (3,6,8),true,(102637/250000)⟩,
    ⟨areaIndex (3,4,8),true,(7979/25000)⟩, ⟨areaIndex (3,4,1),true,(46893/62500)⟩, ⟨areaIndex (3,6,8),false,(727/1600)⟩,
    ⟨areaIndex (6,7,8),true,(93961/500000)⟩, ⟨areaIndex (3,8,9),true,(3329/25000)⟩] ++ state12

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
  exact false_of_endpoints (l := 0) (u := 181)
    (index := areaIndex (2,4,1)) (low := (202281/200000)) (high := (9903559/10000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
