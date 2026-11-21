module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmppppppmm

/-! Scalar-area row `rppmppppppmm` of the six-contact IIRR proof. -/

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


namespace rppmppppppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(279/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩,
    ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (4,1,8) 9)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,1,9) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨5,4,1,7,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨1,0,4,6,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,3,4,6,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨1,4,5,7,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨6,0,5,1,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,6,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,5,1,7,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (3,8,9,5) [7] false)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (3,8,9,6) [7] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def terms32 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply signed_clause hs terms32 _ (by decide +kernel)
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
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms33 : SignedPoly := [(3,[(1,8,3)]), (5,[(1,8,4)]), (-11,[(1,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply signed_clause hs terms33 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).2
  change 11*sarea (W 1) (W 8) (W 9) ≤ max (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + max (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + max (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms34 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply signed_clause hs terms34 _ (by decide +kernel)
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
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel35 : Relation := (.fan (0,4,5) 7)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (0,4,1) 6)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.fan (0,4,6) 7)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.fan (0,4,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (0,5,9) 7)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (0,6,8) 7)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (2,6,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,4,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (3,5,1) 6)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (4,5,8) 9)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (4,1,8) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (4,6,8) 9)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (4,7,8) 9)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.fan (5,1,9) 6)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨0,3,4,5,1⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨0,4,6,7,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨4,0,3,1,9⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨4,2,3,1,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨4,5,1,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨5,0,3,1,7⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨5,0,1,6,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨6,3,4,1,9⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨6,4,5,7,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def terms66 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply signed_clause hs terms66 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 9)).2
  change 11*sarea (W 2) (W 9) (W 9) ≤ max (3*sarea (W 2) (W 9) (W 3)) (5*sarea (W 2) (W 9) (W 3)) + max (3*sarea (W 2) (W 9) (W 4)) (5*sarea (W 2) (W 9) (W 4)) + max (3*sarea (W 2) (W 9) (W 8)) (5*sarea (W 2) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 9) (W 3) ≤ 3*sarea (W 2) (W 9) (W 3) := by
    have hd : sarea (W 2) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 9) (W 4) ≤ 5*sarea (W 2) (W 9) (W 4) := by
    have hd : 0 < sarea (W 2) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (2,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 2) (W 9) (W 8) ≤ 3*sarea (W 2) (W 9) (W 8) := by
    have hd : sarea (W 2) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (2,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms67 : SignedPoly := [(3,[(6,8,3)]), (5,[(6,8,4)]), (-11,[(6,8,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply signed_clause hs terms67 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).2
  change 11*sarea (W 6) (W 8) (W 9) ≤ max (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + max (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + max (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel68 : Relation := (.fan (0,1,9) 7)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.fan (0,6,9) 7)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.fan (2,4,8) 9)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (3,4,1) 6)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.fan (5,1,8) 6)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨3,0,2,4,1⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨3,4,1,6,7⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨4,3,1,6,8⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨5,0,3,1,6⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.fan (0,5,8) 7)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.fan (2,4,6) 7)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.fan (3,4,6) 7)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.fan (3,5,8) 7)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.fan (3,6,8) 7)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.fan (4,1,7) 6)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨3,4,6,7,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨4,2,1,6,8⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨5,0,1,6,8⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨6,0,3,7,8⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨6,2,4,1,9⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨6,3,1,7,8⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨6,4,7,8,9⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.fan (2,4,1) 6)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.fan (5,1,7) 6)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨3,2,1,6,8⟩)

def clause107 : Clause := [(rel107.index facts false).getD []]

def rel108 : Relation := (.plucker ⟨5,0,2,3,1⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨6,0,2,3,4⟩)

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause110 : Clause := [(rel110.index facts true).getD []]

def rel111 : Relation := (.plucker ⟨6,0,4,1,9⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨0,2,3,4,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨4,0,2,3,6⟩)

def clause114 : Clause := [(rel114.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114]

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
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel),
    clause32_holds p hs,
    clause33_holds p hs,
    clause34_holds p hs,
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    clause66_holds p hs,
    clause67_holds p hs,
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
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
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 false (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 true (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 68, 65],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[18, 68, 36],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩,
    ⟨.polynomial 2,[7, 38, 27],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 3,[0, 43, 31],⟨areaIndex (4,6,9),false,(361371/1000000)⟩⟩,
    ⟨.polynomial 4,[78, 73, 77, 75, 24],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 5,[79, 60, 78, 64, 26],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 6,[0, 57, 63, 58, 14],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩, ⟨.polynomial 7,[2, 59, 76, 0, 21],⟨areaIndex (0,3,4),true,(92371/500000)⟩⟩,
    ⟨.polynomial 8,[3, 47, 76, 63, 27],⟨areaIndex (2,4,7),true,(64171/500000)⟩⟩, ⟨.polynomial 9,[1, 48, 77, 61, 28],⟨areaIndex (3,4,7),true,(17729/125000)⟩⟩,
    ⟨.polynomial 10,[2, 48, 79, 61, 21],⟨areaIndex (0,4,8),true,(33337/100000)⟩⟩, ⟨.polynomial 11,[3, 47, 0, 61, 21],⟨areaIndex (0,4,9),true,(141303/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(141303/1000000)⟩, ⟨areaIndex (0,4,8),true,(33337/100000)⟩, ⟨areaIndex (3,4,7),true,(17729/125000)⟩,
    ⟨areaIndex (2,4,7),true,(64171/500000)⟩, ⟨areaIndex (0,3,4),true,(92371/500000)⟩, ⟨areaIndex (2,3,4),true,(1851/15625)⟩,
    ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (4,6,9),false,(361371/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[2, 48, 62, 49, 22],⟨areaIndex (4,7,9),true,(28693/250000)⟩⟩, ⟨.polynomial 13,[55, 44, 54, 47, 17],⟨areaIndex (4,5,7),true,(146383/1000000)⟩⟩,
    ⟨.polynomial 14,[87, 66, 83, 8, 28],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 15,[0, 53, 84, 62, 26],⟨areaIndex (0,1,8),true,(302023/1000000)⟩⟩,
    ⟨.polynomial 16,[85, 44, 80, 56, 13],⟨areaIndex (0,1,6),true,(33063/200000)⟩⟩, ⟨.polynomial 17,[69, 45, 63, 57, 14],⟨areaIndex (3,1,6),true,(33063/200000)⟩⟩,
    ⟨.polynomial 18,[60, 45, 56, 52, 22],⟨areaIndex (4,1,7),true,(85587/250000)⟩⟩, ⟨.polynomial 18,[61, 46, 57, 53, 18],⟨areaIndex (5,1,8),true,(319819/1000000)⟩⟩,
    ⟨.polynomial 19,[60, 45, 58, 48, 17],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 20,[88, 49, 83, 56, 19],⟨areaIndex (5,6,9),true,(27183/250000)⟩⟩,
    ⟨.polynomial 21,[29, 27, 69, 58, 73],⟨areaIndex (1,8,9),false,(314429/1000000)⟩⟩, ⟨.polynomial 22,[74, 46, 67, 59, 30],⟨areaIndex (4,6,8),true,(837/2500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(837/2500)⟩, ⟨areaIndex (1,8,9),false,(314429/1000000)⟩, ⟨areaIndex (5,6,9),true,(27183/250000)⟩,
    ⟨areaIndex (1,6,8),true,(133713/1000000)⟩, ⟨areaIndex (5,1,8),true,(319819/1000000)⟩, ⟨areaIndex (4,1,7),true,(85587/250000)⟩,
    ⟨areaIndex (3,1,6),true,(33063/200000)⟩, ⟨areaIndex (0,1,6),true,(33063/200000)⟩, ⟨areaIndex (0,1,8),true,(302023/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(141137/1000000)⟩, ⟨areaIndex (4,5,7),true,(146383/1000000)⟩, ⟨areaIndex (4,7,9),true,(28693/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[62, 54, 60, 4, 30],⟨areaIndex (1,8,9),true,(7163/50000)⟩⟩, ⟨.polynomial 24,[1, 52, 62, 4, 30],⟨areaIndex (6,7,8),true,(3733/40000)⟩⟩,
    ⟨.polynomial 25,[14, 49, 88, 62, 22],⟨areaIndex (0,8,9),true,(54083/500000)⟩⟩, ⟨.polynomial 26,[77, 50, 70, 63, 23],⟨areaIndex (3,8,9),true,(19147/200000)⟩⟩,
    ⟨.polynomial 27,[61, 50, 58, 54, 5],⟨areaIndex (5,7,9),true,(27507/250000)⟩⟩, ⟨.polynomial 28,[34],⟨areaIndex (3,1,8),true,(288607/1000000)⟩⟩,
    ⟨.polynomial 29,[40],⟨areaIndex (3,4,6),true,(403/1000)⟩⟩, ⟨.polynomial 30,[38],⟨areaIndex (3,5,9),true,(147/500)⟩⟩,
    ⟨.polynomial 31,[39],⟨areaIndex (3,6,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[18, 102, 17, 36, 35, 34, 33],⟨areaIndex (0,1,9),true,(67159/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[92, 25, 87, 37, 36, 35, 34],⟨areaIndex (2,7,9),true,(51319/500000)⟩⟩, ⟨.polynomial 32,[3, 65],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(1161/5000)⟩, ⟨areaIndex (2,7,9),true,(51319/500000)⟩, ⟨areaIndex (0,1,9),true,(67159/200000)⟩,
    ⟨areaIndex (3,6,9),true,(147/500)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩, ⟨areaIndex (3,4,6),true,(403/1000)⟩,
    ⟨areaIndex (3,1,8),true,(288607/1000000)⟩, ⟨areaIndex (5,7,9),true,(27507/250000)⟩, ⟨areaIndex (3,8,9),true,(19147/200000)⟩,
    ⟨areaIndex (0,8,9),true,(54083/500000)⟩, ⟨areaIndex (6,7,8),true,(3733/40000)⟩, ⟨areaIndex (1,8,9),true,(7163/50000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[6, 41, 39, 38, 37, 36],⟨areaIndex (1,8,9),false,(3183/12500)⟩⟩, ⟨.polynomial 33,[42, 12],⟨areaIndex (3,1,8),false,(348499/500000)⟩⟩,
    ⟨.polynomial 34,[5, 61],⟨areaIndex (4,6,9),true,(1161/5000)⟩⟩, ⟨.polynomial 35,[107, 105, 25],⟨areaIndex (0,4,5),true,(332383/1000000)⟩⟩,
    ⟨.polynomial 36,[59, 23, 80],⟨areaIndex (0,4,6),false,(560151/1000000)⟩⟩, ⟨.polynomial 37,[0, 109, 104],⟨areaIndex (4,6,7),false,(374151/1000000)⟩⟩,
    ⟨.polynomial 38,[30, 15, 78],⟨areaIndex (0,4,8),true,(342469/1000000)⟩⟩, ⟨.polynomial 1,[110, 26, 78],⟨areaIndex (0,5,1),true,(70263/200000)⟩⟩,
    ⟨.polynomial 39,[110, 104, 15],⟨areaIndex (0,5,9),true,(74007/250000)⟩⟩, ⟨.polynomial 40,[108, 106, 19],⟨areaIndex (0,6,8),true,(11173/40000)⟩⟩,
    ⟨.polynomial 41,[100, 11, 70],⟨areaIndex (2,6,9),true,(144319/500000)⟩⟩, ⟨.polynomial 42,[97, 19, 83],⟨areaIndex (3,4,8),true,(56347/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(56347/200000)⟩, ⟨areaIndex (2,6,9),true,(144319/500000)⟩, ⟨areaIndex (0,6,8),true,(11173/40000)⟩,
    ⟨areaIndex (0,5,9),true,(74007/250000)⟩, ⟨areaIndex (0,5,1),true,(70263/200000)⟩, ⟨areaIndex (0,4,8),true,(342469/1000000)⟩,
    ⟨areaIndex (4,6,7),false,(374151/1000000)⟩, ⟨areaIndex (0,4,6),false,(560151/1000000)⟩, ⟨areaIndex (0,4,5),true,(332383/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(1161/5000)⟩, ⟨areaIndex (3,1,8),false,(348499/500000)⟩, ⟨areaIndex (1,8,9),false,(3183/12500)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 43,[97, 30, 83],⟨areaIndex (3,5,1),true,(70263/200000)⟩⟩, ⟨.polynomial 44,[13, 85, 79],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 45,[55, 90, 29],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 2,[56, 87, 26],⟨areaIndex (4,1,9),false,(497111/1000000)⟩⟩,
    ⟨.polynomial 3,[92, 13, 80],⟨areaIndex (4,1,9),true,(2091/5000)⟩⟩, ⟨.polynomial 3,[1, 93, 81],⟨areaIndex (4,6,9),false,(311111/1000000)⟩⟩,
    ⟨.polynomial 46,[15, 90, 77],⟨areaIndex (4,6,8),true,(2091/5000)⟩⟩, ⟨.polynomial 47,[42, 91, 77],⟨areaIndex (4,7,8),true,(75193/250000)⟩⟩,
    ⟨.polynomial 48,[91, 34, 84],⟨areaIndex (5,1,9),true,(73683/250000)⟩⟩, ⟨.polynomial 4,[131, 126, 130, 49, 77],⟨areaIndex (0,2,4),true,(40523/250000)⟩⟩,
    ⟨.polynomial 49,[50, 14, 43, 18, 77],⟨areaIndex (0,3,5),true,(68307/500000)⟩⟩, ⟨.polynomial 50,[127, 13, 16, 122, 18],⟨areaIndex (0,7,8),true,(51617/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51617/500000)⟩, ⟨areaIndex (0,3,5),true,(68307/500000)⟩, ⟨areaIndex (0,2,4),true,(40523/250000)⟩,
    ⟨areaIndex (5,1,9),true,(73683/250000)⟩, ⟨areaIndex (4,7,8),true,(75193/250000)⟩, ⟨areaIndex (4,6,8),true,(2091/5000)⟩,
    ⟨areaIndex (4,6,9),false,(311111/1000000)⟩, ⟨areaIndex (4,1,9),true,(2091/5000)⟩, ⟨areaIndex (4,1,9),false,(497111/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩, ⟨areaIndex (3,5,1),true,(70263/200000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 5,[134, 115, 133, 53, 81],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩, ⟨.polynomial 6,[0, 13, 118, 113, 23],⟨areaIndex (2,3,4),true,(137837/1000000)⟩⟩,
    ⟨.polynomial 51,[114, 110, 52, 13, 74],⟨areaIndex (3,1,7),true,(16407/125000)⟩⟩, ⟨.polynomial 7,[5, 115, 132, 1, 77],⟨areaIndex (0,3,4),true,(210177/1000000)⟩⟩,
    ⟨.polynomial 8,[6, 45, 132, 119, 83],⟨areaIndex (2,4,7),true,(146657/1000000)⟩⟩, ⟨.polynomial 9,[1, 46, 133, 117, 84],⟨areaIndex (3,4,7),true,(16677/100000)⟩⟩,
    ⟨.polynomial 10,[84, 77, 135, 18, 104],⟨areaIndex (0,3,4),false,(727441/1000000)⟩⟩, ⟨.polynomial 52,[3, 14, 136, 117, 78],⟨areaIndex (0,4,9),true,(1579/10000)⟩⟩,
    ⟨.polynomial 53,[6, 15, 123, 118, 79],⟨areaIndex (2,4,9),true,(31641/250000)⟩⟩, ⟨.polynomial 12,[3, 105, 119, 13, 79],⟨areaIndex (4,7,9),true,(127511/1000000)⟩⟩,
    ⟨.polynomial 54,[112, 15, 20, 110, 75],⟨areaIndex (4,5,6),true,(21213/200000)⟩⟩, ⟨.polynomial 55,[113, 15, 21, 52, 76],⟨areaIndex (4,5,7),true,(233363/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(233363/1000000)⟩, ⟨areaIndex (4,5,6),true,(21213/200000)⟩, ⟨areaIndex (4,7,9),true,(127511/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(31641/250000)⟩, ⟨areaIndex (0,4,9),true,(1579/10000)⟩, ⟨areaIndex (0,3,4),false,(727441/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(16677/100000)⟩, ⟨areaIndex (2,4,7),true,(146657/1000000)⟩, ⟨areaIndex (0,3,4),true,(210177/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(16407/125000)⟩, ⟨areaIndex (2,3,4),true,(137837/1000000)⟩, ⟨areaIndex (2,3,1),true,(22383/200000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 56,[13, 106, 28, 120, 81],⟨areaIndex (0,5,7),true,(57457/500000)⟩⟩, ⟨.polynomial 57,[140, 16, 28, 108, 90],⟨areaIndex (5,6,9),true,(108971/1000000)⟩⟩,
    ⟨.polynomial 14,[147, 126, 143, 13, 88],⟨areaIndex (0,3,1),true,(28719/200000)⟩⟩, ⟨.polynomial 58,[0, 56, 144, 12, 86],⟨areaIndex (0,1,7),true,(145277/1000000)⟩⟩,
    ⟨.polynomial 16,[145, 104, 42, 116, 24],⟨areaIndex (0,1,6),true,(38531/200000)⟩⟩, ⟨.polynomial 19,[117, 52, 115, 105, 25],⟨areaIndex (1,6,8),true,(31327/200000)⟩⟩,
    ⟨.polynomial 59,[59, 53, 25, 105, 83],⟨areaIndex (1,7,9),true,(29977/250000)⟩⟩, ⟨.polynomial 60,[48, 107, 46, 119, 25],⟨areaIndex (3,1,6),true,(208353/1000000)⟩⟩,
    ⟨.polynomial 61,[9, 54, 25, 112, 38],⟨areaIndex (5,6,8),true,(32601/250000)⟩⟩, ⟨.polynomial 62,[16, 55, 135, 25, 39],⟨areaIndex (2,7,8),true,(111341/1000000)⟩⟩,
    ⟨.polynomial 24,[27, 109, 26, 4, 87],⟨areaIndex (6,7,8),true,(14659/125000)⟩⟩, ⟨.polynomial 63,[121, 106, 119, 5, 32],⟨areaIndex (1,8,9),true,(78069/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(78069/500000)⟩, ⟨areaIndex (6,7,8),true,(14659/125000)⟩, ⟨areaIndex (2,7,8),true,(111341/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(32601/250000)⟩, ⟨areaIndex (3,1,6),true,(208353/1000000)⟩, ⟨areaIndex (1,7,9),true,(29977/250000)⟩,
    ⟨areaIndex (1,6,8),true,(31327/200000)⟩, ⟨areaIndex (0,1,6),true,(38531/200000)⟩, ⟨areaIndex (0,1,7),true,(145277/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(28719/200000)⟩, ⟨areaIndex (5,6,9),true,(108971/1000000)⟩, ⟨areaIndex (0,5,7),true,(57457/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 25,[16, 107, 146, 120, 30],⟨areaIndex (0,8,9),true,(130601/1000000)⟩⟩, ⟨.polynomial 64,[16, 108, 38, 121, 31],⟨areaIndex (2,8,9),true,(24823/200000)⟩⟩,
    ⟨.polynomial 26,[136, 109, 53, 122, 32],⟨areaIndex (3,8,9),true,(23137/200000)⟩⟩, ⟨.polynomial 65,[34, 117, 123, 30, 50],⟨areaIndex (4,5,9),true,(130189/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[158, 156, 28, 91, 90, 89, 88],⟨areaIndex (0,7,9),true,(95791/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[147, 24, 7, 92, 91, 90, 89],⟨areaIndex (2,7,9),true,(22527/200000)⟩⟩,
    ⟨.polynomial 66,[146, 4],⟨areaIndex (2,4,9),true,(130269/1000000)⟩⟩, ⟨.polynomial 33,[96, 7],⟨areaIndex (3,1,8),false,(649779/1000000)⟩⟩,
    ⟨.polynomial 67,[41, 115],⟨areaIndex (3,6,8),false,(50343/100000)⟩⟩, ⟨.polynomial 35,[161, 20, 21],⟨areaIndex (0,4,5),true,(441277/1000000)⟩⟩,
    ⟨.polynomial 36,[113, 17, 134],⟨areaIndex (0,4,6),false,(532811/1000000)⟩⟩, ⟨.polynomial 37,[0, 163, 158],⟨areaIndex (4,6,7),false,(346811/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,7),false,(346811/1000000)⟩, ⟨areaIndex (0,4,6),false,(532811/1000000)⟩, ⟨areaIndex (0,4,5),true,(441277/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(50343/100000)⟩, ⟨areaIndex (3,1,8),false,(649779/1000000)⟩, ⟨areaIndex (2,4,9),true,(130269/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(22527/200000)⟩, ⟨areaIndex (0,7,9),true,(95791/1000000)⟩, ⟨areaIndex (4,5,9),true,(130189/500000)⟩,
    ⟨areaIndex (3,8,9),true,(23137/200000)⟩, ⟨areaIndex (2,8,9),true,(24823/200000)⟩, ⟨areaIndex (0,8,9),true,(130601/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 38,[28, 11, 132],⟨areaIndex (0,4,8),true,(381501/1000000)⟩⟩, ⟨.polynomial 1,[164, 20, 132],⟨areaIndex (0,5,1),true,(75731/200000)⟩⟩,
    ⟨.polynomial 68,[22, 9, 19],⟨areaIndex (0,1,9),true,(22561/62500)⟩⟩, ⟨.polynomial 40,[162, 39, 16],⟨areaIndex (0,6,8),true,(156753/500000)⟩⟩,
    ⟨.polynomial 69,[163, 11, 124],⟨areaIndex (0,6,9),true,(281791/1000000)⟩⟩, ⟨.polynomial 70,[10, 15, 137],⟨areaIndex (2,4,8),true,(43423/125000)⟩⟩,
    ⟨.polynomial 41,[156, 12, 126],⟨areaIndex (2,6,9),true,(59727/200000)⟩⟩, ⟨.polynomial 71,[72, 23, 143],⟨areaIndex (3,4,1),true,(704353/1000000)⟩⟩,
    ⟨.polynomial 71,[115, 24, 144],⟨areaIndex (3,4,6),false,(664051/1000000)⟩⟩, ⟨.polynomial 42,[155, 18, 141],⟨areaIndex (3,4,8),true,(60337/200000)⟩⟩,
    ⟨.polynomial 43,[155, 26, 141],⟨areaIndex (3,5,1),true,(394353/1000000)⟩⟩, ⟨.polynomial 44,[19, 143, 137],⟨areaIndex (4,5,8),true,(223189/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(223189/500000)⟩, ⟨areaIndex (3,5,1),true,(394353/1000000)⟩, ⟨areaIndex (3,4,8),true,(60337/200000)⟩,
    ⟨areaIndex (3,4,6),false,(664051/1000000)⟩, ⟨areaIndex (3,4,1),true,(704353/1000000)⟩, ⟨areaIndex (2,6,9),true,(59727/200000)⟩,
    ⟨areaIndex (2,4,8),true,(43423/125000)⟩, ⟨areaIndex (0,6,9),true,(281791/1000000)⟩, ⟨areaIndex (0,6,8),true,(156753/500000)⟩,
    ⟨areaIndex (0,1,9),true,(22561/62500)⟩, ⟨areaIndex (0,5,1),true,(75731/200000)⟩, ⟨areaIndex (0,4,8),true,(381501/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 45,[113, 148, 30],⟨areaIndex (4,6,8),false,(60467/125000)⟩⟩, ⟨.polynomial 2,[114, 145, 25],⟨areaIndex (4,1,9),false,(484233/1000000)⟩⟩,
    ⟨.polynomial 2,[115, 57, 146],⟨areaIndex (1,8,9),false,(222171/1000000)⟩⟩, ⟨.polynomial 46,[2, 147, 134],⟨areaIndex (4,6,9),false,(37217/125000)⟩⟩,
    ⟨.polynomial 47,[42, 148, 134],⟨areaIndex (4,7,8),true,(313511/1000000)⟩⟩, ⟨.polynomial 72,[148, 32, 35],⟨areaIndex (5,1,8),true,(380039/1000000)⟩⟩,
    ⟨.polynomial 48,[149, 40, 142],⟨areaIndex (5,1,9),true,(294971/1000000)⟩⟩, ⟨.polynomial 4,[189, 184, 188, 51, 135],⟨areaIndex (0,2,4),true,(2606/15625)⟩⟩,
    ⟨.polynomial 49,[52, 18, 41, 22, 135],⟨areaIndex (0,3,5),true,(34931/200000)⟩⟩, ⟨.polynomial 50,[185, 17, 20, 180, 22],⟨areaIndex (0,7,8),true,(12131/100000)⟩⟩,
    ⟨.polynomial 73,[192, 14, 43, 56, 51],⟨areaIndex (2,3,1),true,(14657/125000)⟩⟩, ⟨.polynomial 6,[0, 13, 176, 15, 27],⟨areaIndex (2,3,4),true,(155251/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155251/1000000)⟩, ⟨areaIndex (2,3,1),true,(14657/125000)⟩, ⟨areaIndex (0,7,8),true,(12131/100000)⟩,
    ⟨areaIndex (0,3,5),true,(34931/200000)⟩, ⟨areaIndex (0,2,4),true,(2606/15625)⟩, ⟨areaIndex (5,1,9),true,(294971/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(380039/1000000)⟩, ⟨areaIndex (4,7,8),true,(313511/1000000)⟩, ⟨areaIndex (4,6,9),false,(37217/125000)⟩,
    ⟨areaIndex (1,8,9),false,(222171/1000000)⟩, ⟨areaIndex (4,1,9),false,(484233/1000000)⟩, ⟨areaIndex (4,6,8),false,(60467/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 74,[16, 165, 54, 40, 15],⟨areaIndex (3,1,7),true,(15097/100000)⟩⟩, ⟨.polynomial 7,[5, 17, 190, 1, 135],⟨areaIndex (0,3,4),true,(56853/250000)⟩⟩,
    ⟨.polynomial 8,[6, 103, 190, 177, 141],⟨areaIndex (2,4,7),true,(148619/1000000)⟩⟩, ⟨.polynomial 9,[1, 104, 191, 19, 142],⟨areaIndex (3,4,7),true,(35031/200000)⟩⟩,
    ⟨.polynomial 10,[142, 135, 193, 18, 162],⟨areaIndex (0,3,4),false,(707491/1000000)⟩⟩, ⟨.polynomial 11,[3, 161, 28, 175, 135],⟨areaIndex (0,4,9),true,(166067/1000000)⟩⟩,
    ⟨.polynomial 75,[145, 17, 29, 166, 164],⟨areaIndex (0,4,6),false,(519369/1000000)⟩⟩, ⟨.polynomial 76,[7, 163, 25, 177, 137],⟨areaIndex (2,4,9),true,(68541/500000)⟩⟩,
    ⟨.polynomial 77,[139, 19, 22, 168, 166],⟨areaIndex (3,4,6),false,(126497/200000)⟩⟩, ⟨.polynomial 12,[5, 165, 179, 16, 139],⟨areaIndex (4,7,9),true,(16659/125000)⟩⟩,
    ⟨.polynomial 54,[172, 75, 22, 170, 135],⟨areaIndex (4,5,6),true,(54819/500000)⟩⟩, ⟨.polynomial 55,[173, 18, 23, 112, 136],⟨areaIndex (4,5,7),true,(62033/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62033/250000)⟩, ⟨areaIndex (4,5,6),true,(54819/500000)⟩, ⟨areaIndex (4,7,9),true,(16659/125000)⟩,
    ⟨areaIndex (3,4,6),false,(126497/200000)⟩, ⟨areaIndex (2,4,9),true,(68541/500000)⟩, ⟨areaIndex (0,4,6),false,(519369/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(166067/1000000)⟩, ⟨areaIndex (0,3,4),false,(707491/1000000)⟩, ⟨areaIndex (3,4,7),true,(35031/200000)⟩,
    ⟨areaIndex (2,4,7),true,(148619/1000000)⟩, ⟨areaIndex (0,3,4),true,(56853/250000)⟩, ⟨areaIndex (3,1,7),true,(15097/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 78,[15, 167, 199, 25, 149],⟨areaIndex (3,5,6),true,(104959/1000000)⟩⟩, ⟨.polynomial 56,[16, 167, 35, 181, 142],⟨areaIndex (0,5,7),true,(8517/62500)⟩⟩,
    ⟨.polynomial 14,[207, 30, 203, 15, 148],⟨areaIndex (0,3,1),true,(14831/100000)⟩⟩, ⟨.polynomial 58,[0, 116, 204, 14, 146],⟨areaIndex (0,1,7),true,(1007/6250)⟩⟩,
    ⟨.polynomial 16,[205, 164, 37, 176, 26],⟨areaIndex (0,1,6),true,(101307/500000)⟩⟩, ⟨.polynomial 19,[177, 53, 175, 165, 27],⟨areaIndex (1,6,8),true,(81637/500000)⟩⟩,
    ⟨.polynomial 59,[119, 54, 85, 165, 143],⟨areaIndex (1,7,9),true,(787/6250)⟩⟩, ⟨.polynomial 60,[108, 167, 106, 179, 27],⟨areaIndex (3,1,6),true,(217713/1000000)⟩⟩,
    ⟨.polynomial 79,[109, 57, 185, 85, 47],⟨areaIndex (4,6,7),true,(42783/250000)⟩⟩, ⟨.polynomial 61,[10, 58, 86, 173, 45],⟨areaIndex (5,6,8),true,(4663/31250)⟩⟩,
    ⟨.polynomial 62,[19, 59, 196, 29, 46],⟨areaIndex (2,7,8),true,(33581/250000)⟩⟩, ⟨.polynomial 80,[19, 60, 188, 30, 47],⟨areaIndex (3,7,8),true,(143297/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(143297/1000000)⟩, ⟨areaIndex (2,7,8),true,(33581/250000)⟩, ⟨areaIndex (5,6,8),true,(4663/31250)⟩,
    ⟨areaIndex (4,6,7),true,(42783/250000)⟩, ⟨areaIndex (3,1,6),true,(217713/1000000)⟩, ⟨areaIndex (1,7,9),true,(787/6250)⟩,
    ⟨areaIndex (1,6,8),true,(81637/500000)⟩, ⟨areaIndex (0,1,6),true,(101307/500000)⟩, ⟨areaIndex (0,1,7),true,(1007/6250)⟩,
    ⟨areaIndex (0,3,1),true,(14831/100000)⟩, ⟨areaIndex (0,5,7),true,(8517/62500)⟩, ⟨areaIndex (3,5,6),true,(104959/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 81,[36, 171, 31, 30, 149],⟨areaIndex (5,7,8),true,(21907/100000)⟩⟩, ⟨.polynomial 24,[90, 172, 32, 7, 150],⟨areaIndex (6,7,8),true,(122831/1000000)⟩⟩,
    ⟨.polynomial 63,[184, 169, 182, 8, 37],⟨areaIndex (1,8,9),true,(82407/500000)⟩⟩, ⟨.polynomial 25,[21, 170, 46, 183, 35],⟨areaIndex (0,8,9),true,(139891/1000000)⟩⟩,
    ⟨.polynomial 64,[20, 171, 45, 184, 36],⟨areaIndex (2,8,9),true,(136099/1000000)⟩⟩, ⟨.polynomial 26,[199, 172, 116, 185, 37],⟨areaIndex (3,8,9),true,(60441/500000)⟩⟩,
    ⟨.polynomial 65,[97, 180, 186, 35, 39],⟨areaIndex (4,5,9),true,(29853/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[221, 219, 33, 154, 153, 152, 151],⟨areaIndex (0,7,9),true,(1259/12500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[210, 29, 9, 155, 154, 153, 152],⟨areaIndex (2,7,9),true,(119439/1000000)⟩⟩, ⟨.polynomial 66,[209, 4],⟨areaIndex (2,4,9),true,(137459/1000000)⟩⟩,
    ⟨.polynomial 33,[159, 7],⟨areaIndex (3,1,8),false,(617967/1000000)⟩⟩, ⟨.polynomial 67,[46, 178],⟨areaIndex (3,6,8),false,(465227/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(465227/1000000)⟩, ⟨areaIndex (3,1,8),false,(617967/1000000)⟩, ⟨areaIndex (2,4,9),true,(137459/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(119439/1000000)⟩, ⟨areaIndex (0,7,9),true,(1259/12500)⟩, ⟨areaIndex (4,5,9),true,(29853/100000)⟩,
    ⟨areaIndex (3,8,9),true,(60441/500000)⟩, ⟨areaIndex (2,8,9),true,(136099/1000000)⟩, ⟨areaIndex (0,8,9),true,(139891/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(82407/500000)⟩, ⟨areaIndex (6,7,8),true,(122831/1000000)⟩, ⟨areaIndex (5,7,8),true,(21907/100000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 35,[224, 22, 24],⟨areaIndex (0,4,5),true,(119351/250000)⟩⟩, ⟨.polynomial 37,[30, 225, 220],⟨areaIndex (4,6,7),false,(333369/1000000)⟩⟩,
    ⟨.polynomial 38,[32, 10, 194],⟨areaIndex (0,4,8),true,(199479/500000)⟩⟩, ⟨.polynomial 1,[226, 22, 194],⟨areaIndex (0,5,1),true,(194307/500000)⟩⟩,
    ⟨.polynomial 82,[26, 42, 15],⟨areaIndex (0,5,8),true,(119163/250000)⟩⟩, ⟨.polynomial 68,[25, 9, 22],⟨areaIndex (0,1,9),true,(4847/12500)⟩⟩,
    ⟨.polynomial 40,[225, 44, 16],⟨areaIndex (0,6,8),true,(337141/1000000)⟩⟩, ⟨.polynomial 83,[40, 217, 22],⟨areaIndex (2,4,6),true,(412751/1000000)⟩⟩,
    ⟨.polynomial 70,[10, 15, 200],⟨areaIndex (2,4,8),true,(183279/500000)⟩⟩, ⟨.polynomial 41,[219, 12, 189],⟨areaIndex (2,6,9),true,(305439/1000000)⟩⟩,
    ⟨.polynomial 71,[135, 26, 206],⟨areaIndex (3,4,1),true,(713713/1000000)⟩⟩, ⟨.polynomial 84,[43, 212, 26],⟨areaIndex (3,4,6),true,(439287/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(439287/1000000)⟩, ⟨areaIndex (3,4,1),true,(713713/1000000)⟩, ⟨areaIndex (2,6,9),true,(305439/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(183279/500000)⟩, ⟨areaIndex (2,4,6),true,(412751/1000000)⟩, ⟨areaIndex (0,6,8),true,(337141/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(4847/12500)⟩, ⟨areaIndex (0,5,8),true,(119163/250000)⟩, ⟨areaIndex (0,5,1),true,(194307/500000)⟩,
    ⟨areaIndex (0,4,8),true,(199479/500000)⟩, ⟨areaIndex (4,6,7),false,(333369/1000000)⟩, ⟨areaIndex (0,4,5),true,(119351/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 42,[218, 18, 204],⟨areaIndex (3,4,8),true,(153441/500000)⟩⟩, ⟨.polynomial 43,[36, 29, 204],⟨areaIndex (3,5,1),true,(51959/125000)⟩⟩,
    ⟨.polynomial 85,[218, 26, 25],⟨areaIndex (3,5,8),true,(455367/1000000)⟩⟩, ⟨.polynomial 86,[216, 27, 25],⟨areaIndex (3,6,8),true,(44891/125000)⟩⟩,
    ⟨.polynomial 86,[16, 217, 26],⟨areaIndex (3,7,8),false,(62349/250000)⟩⟩, ⟨.polynomial 44,[22, 209, 203],⟨areaIndex (4,5,8),true,(48453/100000)⟩⟩,
    ⟨.polynomial 87,[214, 33, 203],⟨areaIndex (4,1,7),true,(89283/250000)⟩⟩, ⟨.polynomial 45,[180, 215, 37],⟨areaIndex (4,6,8),false,(477097/1000000)⟩⟩,
    ⟨.polynomial 2,[181, 212, 29],⟨areaIndex (4,1,9),false,(475557/1000000)⟩⟩, ⟨.polynomial 3,[0, 217, 205],⟨areaIndex (4,6,9),false,(289557/1000000)⟩⟩,
    ⟨.polynomial 47,[48, 214, 200],⟨areaIndex (4,7,8),true,(39909/125000)⟩⟩, ⟨.polynomial 72,[214, 37, 41],⟨areaIndex (5,1,8),true,(40549/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(40549/100000)⟩, ⟨areaIndex (4,7,8),true,(39909/125000)⟩, ⟨areaIndex (4,6,9),false,(289557/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(475557/1000000)⟩, ⟨areaIndex (4,6,8),false,(477097/1000000)⟩, ⟨areaIndex (4,1,7),true,(89283/250000)⟩,
    ⟨areaIndex (4,5,8),true,(48453/100000)⟩, ⟨areaIndex (3,7,8),false,(62349/250000)⟩, ⟨areaIndex (3,6,8),true,(44891/125000)⟩,
    ⟨areaIndex (3,5,8),true,(455367/1000000)⟩, ⟨areaIndex (3,5,1),true,(51959/125000)⟩, ⟨areaIndex (3,4,8),true,(153441/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 4,[254, 249, 253, 58, 200],⟨areaIndex (0,2,4),true,(169963/1000000)⟩⟩, ⟨.polynomial 49,[59, 21, 46, 24, 200],⟨areaIndex (0,3,5),true,(48621/250000)⟩⟩,
    ⟨.polynomial 50,[250, 19, 23, 245, 55],⟨areaIndex (0,7,8),true,(4119/31250)⟩⟩, ⟨.polynomial 73,[257, 16, 48, 63, 58],⟨areaIndex (2,3,1),true,(63181/500000)⟩⟩,
    ⟨.polynomial 88,[258, 13, 2, 241, 199],⟨areaIndex (0,3,8),true,(11797/100000)⟩⟩, ⟨.polynomial 89,[50, 13, 0, 45, 30],⟨areaIndex (0,3,6),true,(511/4000)⟩⟩,
    ⟨.polynomial 90,[244, 17, 243, 62, 13],⟨areaIndex (2,3,4),true,(22469/125000)⟩⟩, ⟨.polynomial 91,[63, 15, 18, 232, 58],⟨areaIndex (3,7,8),true,(144577/1000000)⟩⟩,
    ⟨.polynomial 91,[59, 15, 19, 233, 16],⟨areaIndex (3,4,7),false,(359759/1000000)⟩⟩, ⟨.polynomial 7,[8, 22, 258, 2, 203],⟨areaIndex (0,3,4),true,(3882/15625)⟩⟩,
    ⟨.polynomial 8,[9, 15, 258, 245, 209],⟨areaIndex (2,4,7),true,(153019/1000000)⟩⟩, ⟨.polynomial 9,[1, 16, 259, 24, 210],⟨areaIndex (3,4,7),true,(37901/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37901/200000)⟩, ⟨areaIndex (2,4,7),true,(153019/1000000)⟩, ⟨areaIndex (0,3,4),true,(3882/15625)⟩,
    ⟨areaIndex (3,4,7),false,(359759/1000000)⟩, ⟨areaIndex (3,7,8),true,(144577/1000000)⟩, ⟨areaIndex (2,3,4),true,(22469/125000)⟩,
    ⟨areaIndex (0,3,6),true,(511/4000)⟩, ⟨areaIndex (0,3,8),true,(11797/100000)⟩, ⟨areaIndex (2,3,1),true,(63181/500000)⟩,
    ⟨areaIndex (0,7,8),true,(4119/31250)⟩, ⟨areaIndex (0,3,5),true,(48621/250000)⟩, ⟨areaIndex (0,2,4),true,(169963/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 9,[211, 3, 260, 25, 17],⟨areaIndex (0,3,4),false,(63863/100000)⟩⟩, ⟨.polynomial 10,[3, 231, 262, 24, 204],⟨areaIndex (0,4,8),true,(39921/100000)⟩⟩,
    ⟨.polynomial 75,[213, 18, 0, 234, 232],⟨areaIndex (0,4,6),false,(254583/500000)⟩⟩, ⟨.polynomial 76,[8, 231, 30, 245, 205],⟨areaIndex (2,4,9),true,(148993/1000000)⟩⟩,
    ⟨.polynomial 92,[210, 20, 31, 236, 234],⟨areaIndex (2,4,6),false,(631709/1000000)⟩⟩, ⟨.polynomial 77,[208, 21, 28, 237, 235],⟨areaIndex (3,4,6),false,(622553/1000000)⟩⟩,
    ⟨.polynomial 93,[30, 234, 248, 143, 208],⟨areaIndex (4,6,9),true,(11693/50000)⟩⟩, ⟨.polynomial 12,[7, 235, 249, 20, 209],⟨areaIndex (4,7,9),true,(138757/1000000)⟩⟩,
    ⟨.polynomial 78,[18, 235, 267, 30, 217],⟨areaIndex (3,5,6),true,(112549/1000000)⟩⟩, ⟨.polynomial 56,[19, 235, 41, 249, 210],⟨areaIndex (0,5,7),true,(36689/250000)⟩⟩,
    ⟨.polynomial 94,[269, 22, 41, 237, 219],⟨areaIndex (5,6,8),true,(162719/1000000)⟩⟩, ⟨.polynomial 14,[276, 36, 272, 19, 217],⟨areaIndex (0,3,1),true,(15557/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(15557/100000)⟩, ⟨areaIndex (5,6,8),true,(162719/1000000)⟩, ⟨areaIndex (0,5,7),true,(36689/250000)⟩,
    ⟨areaIndex (3,5,6),true,(112549/1000000)⟩, ⟨areaIndex (4,7,9),true,(138757/1000000)⟩, ⟨areaIndex (4,6,9),true,(11693/50000)⟩,
    ⟨areaIndex (3,4,6),false,(622553/1000000)⟩, ⟨areaIndex (2,4,6),false,(631709/1000000)⟩, ⟨areaIndex (2,4,9),true,(148993/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(254583/500000)⟩, ⟨areaIndex (0,4,8),true,(39921/100000)⟩, ⟨areaIndex (0,3,4),false,(63863/100000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 16,[273, 232, 42, 244, 27],⟨areaIndex (0,1,6),true,(211549/1000000)⟩⟩, ⟨.polynomial 19,[245, 58, 243, 233, 28],⟨areaIndex (1,6,8),true,(167949/1000000)⟩⟩,
    ⟨.polynomial 95,[20, 60, 43, 251, 50],⟨areaIndex (0,6,7),true,(25281/250000)⟩⟩, ⟨.polynomial 96,[43, 235, 41, 247, 29],⟨areaIndex (2,1,6),true,(57667/250000)⟩⟩,
    ⟨.polynomial 60,[40, 236, 175, 248, 30],⟨areaIndex (3,1,6),true,(235517/1000000)⟩⟩, ⟨.polynomial 79,[41, 63, 254, 154, 53],⟨areaIndex (4,6,7),true,(199581/1000000)⟩⟩,
    ⟨.polynomial 97,[1, 64, 255, 4, 54],⟨areaIndex (1,6,7),true,(19151/200000)⟩⟩, ⟨.polynomial 98,[1, 234, 12, 65, 35],⟨areaIndex (6,7,9),true,(12389/125000)⟩⟩,
    ⟨.polynomial 99,[270, 33, 21, 24, 23],⟨areaIndex (2,7,8),true,(144027/1000000)⟩⟩, ⟨.polynomial 100,[271, 67, 0, 258, 40],⟨areaIndex (2,6,7),true,(99511/1000000)⟩⟩,
    ⟨.polynomial 101,[22, 69, 262, 35, 41],⟨areaIndex (4,5,7),true,(142759/500000)⟩⟩, ⟨.polynomial 80,[23, 69, 260, 36, 57],⟨areaIndex (3,7,8),true,(158891/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(158891/1000000)⟩, ⟨areaIndex (4,5,7),true,(142759/500000)⟩, ⟨areaIndex (2,6,7),true,(99511/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(144027/1000000)⟩, ⟨areaIndex (6,7,9),true,(12389/125000)⟩, ⟨areaIndex (1,6,7),true,(19151/200000)⟩,
    ⟨areaIndex (4,6,7),true,(199581/1000000)⟩, ⟨areaIndex (3,1,6),true,(235517/1000000)⟩, ⟨areaIndex (2,1,6),true,(57667/250000)⟩,
    ⟨areaIndex (0,6,7),true,(25281/250000)⟩, ⟨areaIndex (1,6,8),true,(167949/1000000)⟩, ⟨areaIndex (0,1,6),true,(211549/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 80,[24, 70, 261, 37, 43],⟨areaIndex (4,6,7),true,(21239/100000)⟩⟩, ⟨.polynomial 22,[48, 240, 45, 253, 41],⟨areaIndex (3,8,9),true,(4057/31250)⟩⟩,
    ⟨.polynomial 102,[44, 12, 256, 15, 42],⟨areaIndex (5,1,8),true,(407261/1000000)⟩⟩, ⟨.polynomial 81,[45, 246, 40, 0, 224],⟨areaIndex (5,7,8),true,(29843/125000)⟩⟩,
    ⟨.polynomial 24,[165, 247, 41, 14, 225],⟨areaIndex (6,7,8),true,(126149/1000000)⟩⟩, ⟨.polynomial 63,[259, 244, 257, 15, 45],⟨areaIndex (1,8,9),true,(84009/500000)⟩⟩,
    ⟨.polynomial 64,[26, 245, 56, 258, 44],⟨areaIndex (2,8,9),true,(72977/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[293, 291, 40, 226, 225, 224, 223],⟨areaIndex (0,7,9),true,(3237/31250)⟩⟩,
    ⟨.polynomial 33,[229, 2],⟨areaIndex (3,1,8),false,(606219/1000000)⟩⟩, ⟨.polynomial 67,[49, 248],⟨areaIndex (3,6,8),false,(227081/500000)⟩⟩,
    ⟨.polynomial 67,[54, 249],⟨areaIndex (4,6,8),true,(105019/250000)⟩⟩, ⟨.polynomial 35,[295, 25, 12],⟨areaIndex (0,4,5),true,(262637/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(262637/500000)⟩, ⟨areaIndex (4,6,8),true,(105019/250000)⟩, ⟨areaIndex (3,6,8),false,(227081/500000)⟩,
    ⟨areaIndex (3,1,8),false,(606219/1000000)⟩, ⟨areaIndex (0,7,9),true,(3237/31250)⟩, ⟨areaIndex (2,8,9),true,(72977/500000)⟩,
    ⟨areaIndex (1,8,9),true,(84009/500000)⟩, ⟨areaIndex (6,7,8),true,(126149/1000000)⟩, ⟨areaIndex (5,7,8),true,(29843/125000)⟩,
    ⟨areaIndex (5,1,8),true,(407261/1000000)⟩, ⟨areaIndex (3,8,9),true,(4057/31250)⟩, ⟨areaIndex (4,6,7),true,(21239/100000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 37,[296, 21, 11],⟨areaIndex (0,4,6),true,(203257/500000)⟩⟩, ⟨.polynomial 37,[34, 297, 22],⟨areaIndex (4,6,7),false,(157521/500000)⟩⟩,
    ⟨.polynomial 1,[297, 25, 265],⟨areaIndex (0,5,1),true,(397549/1000000)⟩⟩, ⟨.polynomial 69,[24, 7, 19],⟨areaIndex (0,6,9),true,(15191/50000)⟩⟩,
    ⟨.polynomial 103,[68, 24, 272],⟨areaIndex (2,4,1),true,(736419/1000000)⟩⟩, ⟨.polynomial 83,[36, 19, 16],⟨areaIndex (2,4,7),false,(4997/15625)⟩⟩,
    ⟨.polynomial 70,[38, 11, 270],⟨areaIndex (2,4,8),true,(387947/1000000)⟩⟩, ⟨.polynomial 71,[67, 26, 275],⟨areaIndex (3,4,1),true,(191951/250000)⟩⟩,
    ⟨.polynomial 84,[44, 281, 19],⟨areaIndex (3,4,6),true,(98979/200000)⟩⟩, ⟨.polynomial 42,[287, 19, 273],⟨areaIndex (3,4,8),true,(19739/62500)⟩⟩,
    ⟨.polynomial 43,[37, 29, 273],⟨areaIndex (3,5,1),true,(220533/500000)⟩⟩, ⟨.polynomial 85,[287, 23, 19],⟨areaIndex (3,5,8),true,(98127/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(98127/200000)⟩, ⟨areaIndex (3,5,1),true,(220533/500000)⟩, ⟨areaIndex (3,4,8),true,(19739/62500)⟩,
    ⟨areaIndex (3,4,6),true,(98979/200000)⟩, ⟨areaIndex (3,4,1),true,(191951/250000)⟩, ⟨areaIndex (2,4,8),true,(387947/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(4997/15625)⟩, ⟨areaIndex (2,4,1),true,(736419/1000000)⟩, ⟨areaIndex (0,6,9),true,(15191/50000)⟩,
    ⟨areaIndex (0,5,1),true,(397549/1000000)⟩, ⟨areaIndex (4,6,7),false,(157521/500000)⟩, ⟨areaIndex (0,4,6),true,(203257/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 86,[285, 24, 19],⟨areaIndex (3,6,8),true,(9451/25000)⟩⟩, ⟨.polynomial 86,[15, 286, 20],⟨areaIndex (3,7,8),false,(235013/1000000)⟩⟩,
    ⟨.polynomial 87,[282, 25, 31],⟨areaIndex (4,1,7),true,(80229/200000)⟩⟩, ⟨.polynomial 45,[248, 283, 37],⟨areaIndex (4,6,8),false,(236211/500000)⟩⟩,
    ⟨.polynomial 2,[249, 280, 22],⟨areaIndex (4,1,9),false,(472353/1000000)⟩⟩, ⟨.polynomial 3,[0, 285, 273],⟨areaIndex (4,6,9),false,(286353/1000000)⟩⟩,
    ⟨.polynomial 47,[46, 282, 268],⟨areaIndex (4,7,8),true,(324757/1000000)⟩⟩, ⟨.polynomial 104,[282, 279, 36],⟨areaIndex (5,1,7),true,(56351/200000)⟩⟩,
    ⟨.polynomial 4,[322, 317, 321, 58, 268],⟨areaIndex (0,2,4),true,(173843/1000000)⟩⟩, ⟨.polynomial 105,[0, 18, 322, 21, 268],⟨areaIndex (0,2,5),true,(1153/8000)⟩⟩,
    ⟨.polynomial 49,[60, 19, 46, 22, 269],⟨areaIndex (0,3,5),true,(110259/500000)⟩⟩, ⟨.polynomial 73,[325, 15, 47, 64, 58],⟨areaIndex (2,3,1),true,(77799/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(77799/500000)⟩, ⟨areaIndex (0,3,5),true,(110259/500000)⟩, ⟨areaIndex (0,2,5),true,(1153/8000)⟩,
    ⟨areaIndex (0,2,4),true,(173843/1000000)⟩, ⟨areaIndex (5,1,7),true,(56351/200000)⟩, ⟨areaIndex (4,7,8),true,(324757/1000000)⟩,
    ⟨areaIndex (4,6,9),false,(286353/1000000)⟩, ⟨areaIndex (4,1,9),false,(472353/1000000)⟩, ⟨areaIndex (4,6,8),false,(236211/500000)⟩,
    ⟨areaIndex (4,1,7),true,(80229/200000)⟩, ⟨areaIndex (3,7,8),false,(235013/1000000)⟩, ⟨areaIndex (3,6,8),true,(9451/25000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 88,[326, 12, 1, 309, 267],⟨areaIndex (0,3,8),true,(64549/500000)⟩⟩, ⟨.polynomial 90,[311, 15, 310, 61, 11],⟨areaIndex (2,3,4),true,(19997/100000)⟩⟩,
    ⟨.polynomial 106,[2, 14, 311, 15, 29],⟨areaIndex (2,3,5),true,(96797/500000)⟩⟩, ⟨.polynomial 107,[3, 14, 312, 46, 30],⟨areaIndex (2,3,6),true,(66581/500000)⟩⟩,
    ⟨.polynomial 91,[58, 14, 18, 301, 15],⟨areaIndex (3,4,7),false,(309323/1000000)⟩⟩, ⟨.polynomial 7,[8, 21, 326, 3, 271],⟨areaIndex (0,3,4),true,(274907/1000000)⟩⟩,
    ⟨.polynomial 8,[277, 24, 326, 25, 15],⟨areaIndex (0,2,4),false,(60223/125000)⟩⟩, ⟨.polynomial 9,[1, 16, 327, 23, 278],⟨areaIndex (3,4,7),true,(11099/50000)⟩⟩,
    ⟨.polynomial 9,[279, 3, 328, 24, 17],⟨areaIndex (0,3,4),false,(90623/200000)⟩⟩, ⟨.polynomial 10,[3, 299, 330, 23, 272],⟨areaIndex (0,4,8),true,(212329/500000)⟩⟩,
    ⟨.polynomial 11,[4, 298, 0, 312, 272],⟨areaIndex (0,4,9),true,(19079/100000)⟩⟩, ⟨.polynomial 92,[277, 19, 28, 303, 301],⟨areaIndex (2,4,6),false,(155543/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(155543/250000)⟩, ⟨areaIndex (0,4,9),true,(19079/100000)⟩, ⟨areaIndex (0,4,8),true,(212329/500000)⟩,
    ⟨areaIndex (0,3,4),false,(90623/200000)⟩, ⟨areaIndex (3,4,7),true,(11099/50000)⟩, ⟨areaIndex (0,2,4),false,(60223/125000)⟩,
    ⟨areaIndex (0,3,4),true,(274907/1000000)⟩, ⟨areaIndex (3,4,7),false,(309323/1000000)⟩, ⟨areaIndex (2,3,6),true,(66581/500000)⟩,
    ⟨areaIndex (2,3,5),true,(96797/500000)⟩, ⟨areaIndex (2,3,4),true,(19997/100000)⟩, ⟨areaIndex (0,3,8),true,(64549/500000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 77,[275, 20, 26, 304, 302],⟨areaIndex (3,4,6),false,(614851/1000000)⟩⟩, ⟨.polynomial 108,[15, 26, 34, 10, 278],⟨areaIndex (0,3,5),true,(45627/200000)⟩⟩,
    ⟨.polynomial 56,[0, 18, 35, 314, 275],⟨areaIndex (0,5,7),true,(164367/1000000)⟩⟩, ⟨.polynomial 19,[307, 45, 305, 295, 22],⟨areaIndex (1,6,8),true,(169719/1000000)⟩⟩,
    ⟨.polynomial 109,[340, 31, 39, 12, 4],⟨areaIndex (0,3,6),true,(8049/50000)⟩⟩, ⟨.polynomial 110,[0, 42, 40, 28, 4],⟨areaIndex (0,6,8),true,(44991/125000)⟩⟩,
    ⟨.polynomial 95,[1, 49, 0, 315, 44],⟨areaIndex (0,6,7),true,(118417/1000000)⟩⟩, ⟨.polynomial 111,[42, 299, 39, 311, 25],⟨areaIndex (0,1,6),true,(230697/1000000)⟩⟩,
    ⟨.polynomial 60,[35, 300, 239, 312, 26],⟨areaIndex (3,1,6),true,(64053/250000)⟩⟩, ⟨.polynomial 97,[0, 52, 318, 5, 47],⟨areaIndex (1,6,7),true,(105919/1000000)⟩⟩,
    ⟨.polynomial 101,[14, 54, 322, 27, 32],⟨areaIndex (4,5,7),true,(354017/1000000)⟩⟩, ⟨.polynomial 80,[15, 54, 320, 28, 45],⟨areaIndex (3,7,8),true,(184753/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(184753/1000000)⟩, ⟨areaIndex (4,5,7),true,(354017/1000000)⟩, ⟨areaIndex (1,6,7),true,(105919/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(64053/250000)⟩, ⟨areaIndex (0,1,6),true,(230697/1000000)⟩, ⟨areaIndex (0,6,7),true,(118417/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(44991/125000)⟩, ⟨areaIndex (0,3,6),true,(8049/50000)⟩, ⟨areaIndex (1,6,8),true,(169719/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(164367/1000000)⟩, ⟨areaIndex (0,3,5),true,(45627/200000)⟩, ⟨areaIndex (3,4,6),false,(614851/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 80,[16, 55, 321, 29, 34],⟨areaIndex (4,6,7),true,(123833/500000)⟩⟩, ⟨.polynomial 22,[39, 300, 36, 313, 33],⟨areaIndex (3,8,9),true,(8537/62500)⟩⟩,
    ⟨.polynomial 24,[51, 305, 31, 10, 283],⟨areaIndex (6,7,8),true,(64213/500000)⟩⟩, ⟨.polynomial 63,[317, 302, 315, 11, 35],⟨areaIndex (1,8,9),true,(170029/1000000)⟩⟩,
    ⟨.polynomial 25,[17, 303, 48, 316, 34],⟨areaIndex (0,8,9),true,(40159/250000)⟩⟩, ⟨.polynomial 33,[286, 1],⟨areaIndex (3,1,8),false,(119769/200000)⟩⟩,
    ⟨.polynomial 67,[38, 305],⟨areaIndex (3,6,8),false,(44637/100000)⟩⟩, ⟨.polynomial 35,[351, 16, 8],⟨areaIndex (0,4,5),true,(76423/125000)⟩⟩,
    ⟨.polynomial 36,[55, 12, 324],⟨areaIndex (0,4,1),true,(730211/1000000)⟩⟩, ⟨.polynomial 37,[353, 14, 8],⟨areaIndex (0,4,6),true,(459083/1000000)⟩⟩,
    ⟨.polynomial 38,[23, 5, 322],⟨areaIndex (0,4,8),true,(222213/500000)⟩⟩, ⟨.polynomial 1,[354, 15, 322],⟨areaIndex (0,5,1),true,(416697/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(416697/1000000)⟩, ⟨areaIndex (0,4,8),true,(222213/500000)⟩, ⟨areaIndex (0,4,6),true,(459083/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(730211/1000000)⟩, ⟨areaIndex (0,4,5),true,(76423/125000)⟩, ⟨areaIndex (3,6,8),false,(44637/100000)⟩,
    ⟨areaIndex (3,1,8),false,(119769/200000)⟩, ⟨areaIndex (0,8,9),true,(40159/250000)⟩, ⟨areaIndex (1,8,9),true,(170029/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(64213/500000)⟩, ⟨areaIndex (3,8,9),true,(8537/62500)⟩, ⟨areaIndex (4,6,7),true,(123833/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 71,[51, 15, 328],⟨areaIndex (3,4,1),true,(844107/1000000)⟩⟩, ⟨.polynomial 84,[29, 334, 12],⟨areaIndex (3,4,6),true,(281323/500000)⟩⟩,
    ⟨.polynomial 42,[340, 12, 326],⟨areaIndex (3,4,8),true,(10081/31250)⟩⟩, ⟨.polynomial 86,[336, 15, 12],⟨areaIndex (3,6,8),true,(406179/1000000)⟩⟩,
    ⟨.polynomial 86,[9, 337, 13],⟨areaIndex (3,7,8),false,(14059/62500)⟩⟩, ⟨.polynomial 87,[333, 16, 19],⟨areaIndex (4,1,7),true,(89317/200000)⟩⟩,
    ⟨.polynomial 4,[368, 9, 367, 36, 314],⟨areaIndex (0,2,4),true,(185403/1000000)⟩⟩, ⟨.polynomial 4,[369, 10, 368, 37, 36],⟨areaIndex (0,3,1),true,(9701/50000)⟩⟩,
    ⟨.polynomial 112,[370, 9, 1, 43, 35],⟨areaIndex (0,2,8),true,(3601/25000)⟩⟩, ⟨.polynomial 105,[2, 9, 370, 13, 316],⟨areaIndex (0,2,5),true,(81931/500000)⟩⟩,
    ⟨.polynomial 113,[0, 11, 1, 14, 314],⟨areaIndex (0,2,4),true,(196573/1000000)⟩⟩, ⟨.polynomial 73,[373, 10, 3, 45, 38],⟨areaIndex (2,3,1),true,(129437/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(129437/500000)⟩, ⟨areaIndex (0,2,4),true,(196573/1000000)⟩, ⟨areaIndex (0,2,5),true,(81931/500000)⟩,
    ⟨areaIndex (0,2,8),true,(3601/25000)⟩, ⟨areaIndex (0,3,1),true,(9701/50000)⟩, ⟨areaIndex (0,2,4),true,(185403/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(89317/200000)⟩, ⟨areaIndex (3,7,8),false,(14059/62500)⟩, ⟨areaIndex (3,6,8),true,(406179/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(10081/31250)⟩, ⟨areaIndex (3,4,6),true,(281323/500000)⟩, ⟨areaIndex (3,4,1),true,(844107/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 6,[0, 9, 357, 11, 18],⟨areaIndex (2,3,4),true,(270541/1000000)⟩⟩, ⟨.polynomial 91,[36, 8, 10, 346, 9],⟨areaIndex (3,4,7),false,(133323/500000)⟩⟩,
    ⟨.polynomial 114,[3, 12, 16, 1, 38],⟨areaIndex (0,3,4),true,(37739/100000)⟩⟩, ⟨.polynomial 9,[0, 9, 371, 14, 1],⟨areaIndex (0,4,1),true,(463233/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(463233/500000)⟩, ⟨areaIndex (0,3,4),true,(37739/100000)⟩, ⟨areaIndex (3,4,7),false,(133323/500000)⟩,
    ⟨areaIndex (2,3,4),true,(270541/1000000)⟩] ++ state24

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
  exact false_of_endpoints (l := 0) (u := 323)
    (index := areaIndex (0,4,1)) (low := (463233/500000)) (high := (4193/5123)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppppppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
