module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmppmmmppppp

/-! Scalar-area row `rmmpmppmmmppppp` of the six-contact IIRR proof. -/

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


namespace rmmpmppmmmppppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩,
    ⟨areaIndex (4,7,8),false,(13812825666721/21480739000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,7,8),false,(453670419089/658301000000)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,7,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
    ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,7,8) true ((13812825666721/21480739000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC025 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,7,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC016 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,7,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,5,8) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,2,3,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,3,6,8,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,0,4,6,7⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,3,5,6,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.quad (0,8,5,1) [6, 7, 9] true)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (3,8,5,1) [6, 7, 9] true)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (4,7,9,8) [6] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def terms32 : SignedPoly := [(3,[(0,8,3)]), (5,[(0,8,4)]), (-11,[(0,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply signed_clause hs terms32 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).2
  change 11*sarea (W 0) (W 8) (W 9) ≤ max (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + max (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + max (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel33 : Relation := (.fan (0,1,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (0,6,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.fan (0,7,8) 9)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (2,6,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (3,4,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (3,7,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (5,7,8) 6)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨5,0,3,6,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨7,0,4,6,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (0,4,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (0,1,6) 7)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (3,1,6) 7)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.fan (3,6,8) 9)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨0,5,6,7,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,0,2,6,8⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.fan (0,4,7) 6)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨0,2,3,7,8⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨3,0,2,7,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨7,0,2,3,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.fan (0,5,1) 7)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.fan (0,5,8) 9)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.fan (2,5,9) 6)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.fan (5,7,9) 6)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.fan (0,5,8) 6)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (2,5,8) 6)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (3,5,9) 6)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨9,3,5,6,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨8,0,4,5,6⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨0,2,1,6,8⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.fan (0,5,9) 6)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨5,0,6,8,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨6,0,5,8,9⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨9,0,5,6,8⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨8,0,5,6,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.fan (2,5,8) 9)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨3,2,7,8,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨6,3,5,8,9⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨9,0,3,6,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨0,5,6,8,9⟩)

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
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,5,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,5,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause32_holds p hs,
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 66, 42],⟨areaIndex (0,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[20, 60, 42],⟨areaIndex (0,4,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[12, 50, 36],⟨areaIndex (3,6,8),false,(70769/125000)⟩⟩, ⟨.polynomial 3,[13, 47, 34],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩,
    ⟨.polynomial 4,[13, 48, 33],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 5,[79, 72, 77, 75, 26],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[80, 67, 79, 74, 28],⟨areaIndex (0,2,8),true,(3713/31250)⟩⟩, ⟨.polynomial 6,[81, 68, 80, 75, 30],⟨areaIndex (0,3,5),true,(124191/1000000)⟩⟩,
    ⟨.polynomial 7,[80, 69, 1, 71, 25],⟨areaIndex (0,2,5),true,(119359/1000000)⟩⟩, ⟨.polynomial 8,[83, 62, 81, 66, 33],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 9,[84, 62, 1, 65, 26],⟨areaIndex (0,2,8),true,(36913/250000)⟩⟩, ⟨.polynomial 10,[85, 58, 3, 66, 31],⟨areaIndex (2,3,5),true,(137987/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(137987/1000000)⟩, ⟨areaIndex (0,2,8),true,(36913/250000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(119359/1000000)⟩, ⟨areaIndex (0,3,5),true,(124191/1000000)⟩, ⟨areaIndex (0,2,8),true,(3713/31250)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩,
    ⟨areaIndex (3,6,8),false,(70769/125000)⟩, ⟨areaIndex (0,4,7),false,(316233/500000)⟩, ⟨areaIndex (0,1,6),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[2, 61, 66, 62, 7],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩, ⟨.polynomial 12,[7, 63, 80, 0, 28],⟨areaIndex (0,3,4),true,(186877/1000000)⟩⟩,
    ⟨.polynomial 13,[8, 56, 80, 67, 33],⟨areaIndex (2,4,6),true,(11919/125000)⟩⟩, ⟨.polynomial 14,[1, 52, 79, 64, 26],⟨areaIndex (0,4,9),true,(127057/1000000)⟩⟩,
    ⟨.polynomial 15,[83, 56, 82, 57, 14],⟨areaIndex (4,1,6),true,(115723/1000000)⟩⟩, ⟨.polynomial 16,[8, 64, 78, 5, 31],⟨areaIndex (0,3,5),true,(199261/1000000)⟩⟩,
    ⟨.polynomial 17,[66, 49, 65, 51, 14],⟨areaIndex (5,6,8),true,(64639/500000)⟩⟩, ⟨.polynomial 18,[91, 69, 86, 9, 34],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩,
    ⟨.polynomial 19,[87, 50, 79, 3, 19],⟨areaIndex (4,1,7),true,(14883/125000)⟩⟩, ⟨.polynomial 20,[10, 68, 82, 76, 35],⟨areaIndex (0,3,8),true,(37267/200000)⟩⟩,
    ⟨.polynomial 21,[11, 53, 80, 74, 40],⟨areaIndex (2,8,9),true,(47817/500000)⟩⟩, ⟨.polynomial 22,[1, 54, 81, 70, 41],⟨areaIndex (3,8,9),true,(10003/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10003/100000)⟩, ⟨areaIndex (2,8,9),true,(47817/500000)⟩, ⟨areaIndex (0,3,8),true,(37267/200000)⟩,
    ⟨areaIndex (4,1,7),true,(14883/125000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩, ⟨areaIndex (5,6,8),true,(64639/500000)⟩,
    ⟨areaIndex (0,3,5),true,(199261/1000000)⟩, ⟨areaIndex (4,1,6),true,(115723/1000000)⟩, ⟨areaIndex (0,4,9),true,(127057/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(11919/125000)⟩, ⟨areaIndex (0,3,4),true,(186877/1000000)⟩, ⟨areaIndex (2,3,4),true,(12151/100000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[2, 50, 82, 69, 31],⟨areaIndex (0,6,8),true,(279201/1000000)⟩⟩, ⟨.polynomial 24,[72, 51, 1, 6, 22],⟨areaIndex (5,8,9),true,(68421/500000)⟩⟩,
    ⟨.polynomial 25,[10, 51, 84, 64, 31],⟨areaIndex (0,7,9),true,(121817/500000)⟩⟩, ⟨.polynomial 26,[76, 52, 3, 65, 32],⟨areaIndex (3,7,9),true,(117927/500000)⟩⟩,
    ⟨.polynomial 27,[32],⟨areaIndex (0,1,8),true,(107783/250000)⟩⟩, ⟨.polynomial 28,[40],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩,
    ⟨.polynomial 29,[41],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 30,[35],⟨areaIndex (3,1,8),true,(107783/250000)⟩⟩,
    ⟨.polynomial 31,[37],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[13, 100, 4, 36, 35, 34, 33],⟨areaIndex (0,1,9),true,(371007/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[103, 100, 9, 37, 36, 35, 34],⟨areaIndex (0,6,9),true,(71891/500000)⟩⟩, ⟨.polynomial 32,[13, 93],⟨areaIndex (0,4,8),true,(316401/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(316401/1000000)⟩, ⟨areaIndex (0,6,9),true,(71891/500000)⟩, ⟨areaIndex (0,1,9),true,(371007/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,1,8),true,(107783/250000)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩,
    ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (0,1,8),true,(107783/250000)⟩, ⟨areaIndex (3,7,9),true,(117927/500000)⟩,
    ⟨areaIndex (0,7,9),true,(121817/500000)⟩, ⟨areaIndex (5,8,9),true,(68421/500000)⟩, ⟨areaIndex (0,6,8),true,(279201/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[92, 21, 87, 39, 38, 37, 36],⟨areaIndex (2,6,9),true,(9023/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[87, 5, 40, 39, 38, 37],⟨areaIndex (3,1,9),true,(153427/500000)⟩⟩,
    ⟨.polynomial 0,[57, 104, 21],⟨areaIndex (0,1,6),false,(609743/1000000)⟩⟩, ⟨.polynomial 1,[58, 98, 18],⟨areaIndex (0,4,7),false,(303201/500000)⟩⟩,
    ⟨.polynomial 33,[6, 98, 69],⟨areaIndex (0,1,8),true,(557007/1000000)⟩⟩, ⟨.polynomial 34,[6, 99, 67],⟨areaIndex (0,6,8),true,(164891/500000)⟩⟩,
    ⟨.polynomial 35,[15, 100, 67],⟨areaIndex (0,7,8),true,(214817/500000)⟩⟩, ⟨.polynomial 36,[6, 20, 69],⟨areaIndex (2,6,8),true,(166501/500000)⟩⟩,
    ⟨.polynomial 37,[55, 93, 20],⟨areaIndex (4,8,9),false,(14797/100000)⟩⟩, ⟨.polynomial 2,[55, 93, 26],⟨areaIndex (3,6,8),false,(264937/500000)⟩⟩,
    ⟨.polynomial 3,[56, 22, 20],⟨areaIndex (3,5,9),false,(6441/12500)⟩⟩, ⟨.polynomial 4,[9, 23, 76],⟨areaIndex (3,1,8),true,(124971/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(124971/250000)⟩, ⟨areaIndex (3,5,9),false,(6441/12500)⟩, ⟨areaIndex (3,6,8),false,(264937/500000)⟩,
    ⟨areaIndex (4,8,9),false,(14797/100000)⟩, ⟨areaIndex (2,6,8),true,(166501/500000)⟩, ⟨areaIndex (0,7,8),true,(214817/500000)⟩,
    ⟨areaIndex (0,6,8),true,(164891/500000)⟩, ⟨areaIndex (0,1,8),true,(557007/1000000)⟩, ⟨areaIndex (0,4,7),false,(303201/500000)⟩,
    ⟨areaIndex (0,1,6),false,(609743/1000000)⟩, ⟨areaIndex (3,1,9),true,(153427/500000)⟩, ⟨areaIndex (2,6,9),true,(9023/62500)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 38,[20, 24, 73],⟨areaIndex (3,7,8),true,(107221/250000)⟩⟩, ⟨.polynomial 39,[84, 30, 77],⟨areaIndex (5,7,8),true,(157639/500000)⟩⟩,
    ⟨.polynomial 5,[124, 117, 122, 36, 71],⟨areaIndex (0,2,4),true,(81243/500000)⟩⟩, ⟨.polynomial 7,[123, 112, 40, 114, 68],⟨areaIndex (0,2,5),true,(129189/1000000)⟩⟩,
    ⟨.polynomial 40,[32, 16, 30, 119, 69],⟨areaIndex (0,3,4),true,(212559/1000000)⟩⟩, ⟨.polynomial 41,[33, 11, 31, 113, 70],⟨areaIndex (0,3,6),true,(60193/500000)⟩⟩,
    ⟨.polynomial 8,[128, 107, 126, 41, 78],⟨areaIndex (2,3,1),true,(56167/500000)⟩⟩, ⟨.polynomial 9,[129, 107, 3, 110, 71],⟨areaIndex (0,2,8),true,(149437/1000000)⟩⟩,
    ⟨.polynomial 10,[130, 103, 38, 111, 76],⟨areaIndex (2,3,5),true,(150647/1000000)⟩⟩, ⟨.polynomial 42,[107, 33, 106, 9, 68],⟨areaIndex (3,1,9),true,(42489/125000)⟩⟩,
    ⟨.polynomial 13,[7, 41, 124, 111, 77],⟨areaIndex (2,4,6),true,(101831/1000000)⟩⟩, ⟨.polynomial 14,[6, 96, 23, 108, 70],⟨areaIndex (0,4,9),true,(144261/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(144261/1000000)⟩, ⟨areaIndex (2,4,6),true,(101831/1000000)⟩, ⟨areaIndex (3,1,9),true,(42489/125000)⟩,
    ⟨areaIndex (2,3,5),true,(150647/1000000)⟩, ⟨areaIndex (0,2,8),true,(149437/1000000)⟩, ⟨areaIndex (2,3,1),true,(56167/500000)⟩,
    ⟨areaIndex (0,3,6),true,(60193/500000)⟩, ⟨areaIndex (0,3,4),true,(212559/1000000)⟩, ⟨areaIndex (0,2,5),true,(129189/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(81243/500000)⟩, ⟨areaIndex (5,7,8),true,(157639/500000)⟩, ⟨areaIndex (3,7,8),true,(107221/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 15,[127, 100, 126, 39, 20],⟨areaIndex (4,1,6),true,(62347/500000)⟩⟩, ⟨.polynomial 16,[9, 108, 122, 4, 75],⟨areaIndex (0,3,5),true,(8667/40000)⟩⟩,
    ⟨.polynomial 43,[0, 43, 123, 110, 72],⟨areaIndex (0,5,6),true,(123051/1000000)⟩⟩, ⟨.polynomial 44,[1, 13, 125, 110, 81],⟨areaIndex (3,5,7),true,(162321/1000000)⟩⟩,
    ⟨.polynomial 17,[112, 38, 111, 97, 17],⟨areaIndex (5,6,8),true,(74977/500000)⟩⟩, ⟨.polynomial 18,[137, 115, 132, 10, 80],⟨areaIndex (0,3,1),true,(143889/1000000)⟩⟩,
    ⟨.polynomial 19,[133, 96, 125, 5, 27],⟨areaIndex (4,1,7),true,(124869/1000000)⟩⟩, ⟨.polynomial 45,[132, 95, 24, 107, 73],⟨areaIndex (0,6,7),true,(102487/1000000)⟩⟩,
    ⟨.polynomial 46,[37, 96, 19, 108, 74],⟨areaIndex (3,6,7),true,(15039/125000)⟩⟩, ⟨.polynomial 20,[13, 116, 130, 124, 83],⟨areaIndex (0,3,8),true,(187717/1000000)⟩⟩,
    ⟨.polynomial 21,[14, 44, 128, 122, 88],⟨areaIndex (2,8,9),true,(51921/500000)⟩⟩, ⟨.polynomial 22,[1, 45, 129, 118, 89],⟨areaIndex (3,8,9),true,(55121/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(55121/500000)⟩, ⟨areaIndex (2,8,9),true,(51921/500000)⟩, ⟨areaIndex (0,3,8),true,(187717/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(15039/125000)⟩, ⟨areaIndex (0,6,7),true,(102487/1000000)⟩, ⟨areaIndex (4,1,7),true,(124869/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(143889/1000000)⟩, ⟨areaIndex (5,6,8),true,(74977/500000)⟩, ⟨areaIndex (3,5,7),true,(162321/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(123051/1000000)⟩, ⟨areaIndex (0,3,5),true,(8667/40000)⟩, ⟨areaIndex (4,1,6),true,(62347/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 22,[90, 79, 130, 119, 46],⟨areaIndex (0,3,8),false,(227709/500000)⟩⟩, ⟨.polynomial 24,[120, 99, 1, 8, 27],⟨areaIndex (5,8,9),true,(38251/250000)⟩⟩,
    ⟨.polynomial 25,[14, 99, 132, 41, 29],⟨areaIndex (0,7,9),true,(275449/1000000)⟩⟩, ⟨.polynomial 47,[124, 101, 3, 114, 30],⟨areaIndex (3,6,9),true,(63869/500000)⟩⟩,
    ⟨.polynomial 26,[125, 101, 4, 43, 31],⟨areaIndex (3,7,9),true,(277489/1000000)⟩⟩, ⟨.polynomial 31,[32],⟨areaIndex (4,7,9),true,(30103/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[12, 145, 37, 81, 80, 79, 78],⟨areaIndex (0,1,9),true,(406587/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[25, 145, 37, 82, 81, 80, 79],⟨areaIndex (0,6,9),true,(33009/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[136, 21, 36, 83, 82, 81, 80],⟨areaIndex (2,6,9),true,(160863/1000000)⟩⟩, ⟨.polynomial 0,[100, 147, 20],⟨areaIndex (0,1,6),false,(150193/250000)⟩⟩,
    ⟨.polynomial 1,[101, 141, 15],⟨areaIndex (0,4,7),false,(600597/1000000)⟩⟩, ⟨.polynomial 48,[23, 141, 120],⟨areaIndex (0,4,8),true,(330261/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(330261/1000000)⟩, ⟨areaIndex (0,4,7),false,(600597/1000000)⟩, ⟨areaIndex (0,1,6),false,(150193/250000)⟩,
    ⟨areaIndex (2,6,9),true,(160863/1000000)⟩, ⟨areaIndex (0,6,9),true,(33009/200000)⟩, ⟨areaIndex (0,1,9),true,(406587/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(30103/100000)⟩, ⟨areaIndex (3,7,9),true,(277489/1000000)⟩, ⟨areaIndex (3,6,9),true,(63869/500000)⟩,
    ⟨areaIndex (0,7,9),true,(275449/1000000)⟩, ⟨areaIndex (5,8,9),true,(38251/250000)⟩, ⟨areaIndex (0,3,8),false,(227709/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 49,[143, 16, 114],⟨areaIndex (0,1,6),true,(288487/1000000)⟩⟩, ⟨.polynomial 33,[6, 143, 114],⟨areaIndex (0,1,8),true,(592587/1000000)⟩⟩,
    ⟨.polynomial 34,[6, 144, 112],⟨areaIndex (0,6,8),true,(70209/200000)⟩⟩, ⟨.polynomial 35,[12, 145, 112],⟨areaIndex (0,7,8),true,(461449/1000000)⟩⟩,
    ⟨.polynomial 36,[7, 17, 114],⟨areaIndex (2,6,8),true,(71541/200000)⟩⟩, ⟨.polynomial 37,[138, 17, 126],⟨areaIndex (3,4,8),true,(148121/500000)⟩⟩,
    ⟨.polynomial 37,[101, 139, 18],⟨areaIndex (4,8,9),false,(68879/500000)⟩⟩, ⟨.polynomial 2,[101, 139, 26],⟨areaIndex (3,6,8),false,(254599/500000)⟩⟩,
    ⟨.polynomial 3,[102, 20, 18],⟨areaIndex (3,5,9),false,(244453/500000)⟩⟩, ⟨.polynomial 50,[139, 24, 123],⟨areaIndex (3,1,6),true,(38289/125000)⟩⟩,
    ⟨.polynomial 4,[36, 22, 123],⟨areaIndex (3,1,8),true,(271577/500000)⟩⟩, ⟨.polynomial 51,[19, 23, 121],⟨areaIndex (3,6,8),true,(16549/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(16549/50000)⟩, ⟨areaIndex (3,1,8),true,(271577/500000)⟩, ⟨areaIndex (3,1,6),true,(38289/125000)⟩,
    ⟨areaIndex (3,5,9),false,(244453/500000)⟩, ⟨areaIndex (3,6,8),false,(254599/500000)⟩, ⟨areaIndex (4,8,9),false,(68879/500000)⟩,
    ⟨areaIndex (3,4,8),true,(148121/500000)⟩, ⟨areaIndex (2,6,8),true,(71541/200000)⟩, ⟨areaIndex (0,7,8),true,(461449/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(70209/200000)⟩, ⟨areaIndex (0,1,8),true,(592587/1000000)⟩, ⟨areaIndex (0,1,6),true,(288487/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 38,[19, 24, 121],⟨areaIndex (3,7,8),true,(480731/1000000)⟩⟩, ⟨.polynomial 39,[132, 32, 125],⟨areaIndex (5,7,8),true,(167977/500000)⟩⟩,
    ⟨.polynomial 5,[172, 165, 170, 45, 119],⟨areaIndex (0,2,4),true,(167223/1000000)⟩⟩, ⟨.polynomial 7,[171, 160, 43, 162, 116],⟨areaIndex (0,2,5),true,(129797/1000000)⟩⟩,
    ⟨.polynomial 40,[34, 16, 30, 167, 117],⟨areaIndex (0,3,4),true,(217231/1000000)⟩⟩, ⟨.polynomial 41,[35, 14, 31, 16, 118],⟨areaIndex (0,3,6),true,(3197/25000)⟩⟩,
    ⟨.polynomial 52,[39, 14, 164, 15, 120],⟨areaIndex (0,6,7),true,(6829/62500)⟩⟩, ⟨.polynomial 9,[177, 155, 3, 158, 119],⟨areaIndex (0,2,8),true,(149547/1000000)⟩⟩,
    ⟨.polynomial 10,[178, 151, 42, 159, 31],⟨areaIndex (2,3,5),true,(185967/1000000)⟩⟩, ⟨.polynomial 53,[179, 10, 39, 160, 32],⟨areaIndex (2,3,1),true,(140299/1000000)⟩⟩,
    ⟨.polynomial 54,[180, 10, 4, 161, 33],⟨areaIndex (2,3,6),true,(46851/500000)⟩⟩, ⟨.polynomial 55,[41, 11, 37, 13, 116],⟨areaIndex (0,3,6),true,(131383/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(131383/1000000)⟩, ⟨areaIndex (2,3,6),true,(46851/500000)⟩, ⟨areaIndex (2,3,1),true,(140299/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(185967/1000000)⟩, ⟨areaIndex (0,2,8),true,(149547/1000000)⟩, ⟨areaIndex (0,6,7),true,(6829/62500)⟩,
    ⟨areaIndex (0,3,6),true,(3197/25000)⟩, ⟨areaIndex (0,3,4),true,(217231/1000000)⟩, ⟨areaIndex (0,2,5),true,(129797/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(167223/1000000)⟩, ⟨areaIndex (5,7,8),true,(167977/500000)⟩, ⟨areaIndex (3,7,8),true,(480731/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 42,[158, 36, 157, 13, 119],⟨areaIndex (3,1,9),true,(23281/62500)⟩⟩, ⟨.polynomial 56,[157, 12, 45, 13, 119],⟨areaIndex (3,6,7),true,(32717/250000)⟩⟩,
    ⟨.polynomial 13,[11, 49, 176, 163, 129],⟨areaIndex (2,4,6),true,(104333/1000000)⟩⟩, ⟨.polynomial 14,[10, 148, 27, 160, 122],⟨areaIndex (0,4,9),true,(37329/250000)⟩⟩,
    ⟨.polynomial 15,[179, 152, 178, 45, 29],⟨areaIndex (4,1,6),true,(63399/500000)⟩⟩, ⟨.polynomial 16,[13, 160, 174, 8, 127],⟨areaIndex (0,3,5),true,(122247/500000)⟩⟩,
    ⟨.polynomial 44,[0, 16, 176, 161, 132],⟨areaIndex (3,5,7),true,(89607/500000)⟩⟩, ⟨.polynomial 17,[163, 41, 162, 148, 22],⟨areaIndex (5,6,8),true,(161117/1000000)⟩⟩,
    ⟨.polynomial 18,[188, 166, 183, 10, 131],⟨areaIndex (0,3,1),true,(81743/500000)⟩⟩, ⟨.polynomial 19,[184, 147, 176, 4, 35],⟨areaIndex (4,1,7),true,(6353/50000)⟩⟩,
    ⟨.polynomial 20,[14, 165, 179, 173, 132],⟨areaIndex (0,3,8),true,(93901/500000)⟩⟩, ⟨.polynomial 21,[15, 45, 177, 171, 137],⟨areaIndex (2,8,9),true,(106813/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(106813/1000000)⟩, ⟨areaIndex (0,3,8),true,(93901/500000)⟩, ⟨areaIndex (4,1,7),true,(6353/50000)⟩,
    ⟨areaIndex (0,3,1),true,(81743/500000)⟩, ⟨areaIndex (5,6,8),true,(161117/1000000)⟩, ⟨areaIndex (3,5,7),true,(89607/500000)⟩,
    ⟨areaIndex (0,3,5),true,(122247/500000)⟩, ⟨areaIndex (4,1,6),true,(63399/500000)⟩, ⟨areaIndex (0,4,9),true,(37329/250000)⟩,
    ⟨areaIndex (2,4,6),true,(104333/1000000)⟩, ⟨areaIndex (3,6,7),true,(32717/250000)⟩, ⟨areaIndex (3,1,9),true,(23281/62500)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 22,[1, 46, 178, 167, 138],⟨areaIndex (3,8,9),true,(22793/200000)⟩⟩, ⟨.polynomial 22,[139, 128, 179, 168, 47],⟨areaIndex (0,3,8),false,(407311/1000000)⟩⟩,
    ⟨.polynomial 57,[130, 31, 32, 147, 1],⟨areaIndex (4,7,8),false,(295643/500000)⟩⟩, ⟨.polynomial 24,[170, 149, 2, 7, 31],⟨areaIndex (5,8,9),true,(40703/250000)⟩⟩,
    ⟨.polynomial 25,[12, 149, 182, 46, 33],⟨areaIndex (0,7,9),true,(304027/1000000)⟩⟩, ⟨.polynomial 47,[174, 151, 4, 164, 34],⟨areaIndex (3,6,9),true,(139721/1000000)⟩⟩,
    ⟨.polynomial 26,[175, 151, 5, 48, 35],⟨areaIndex (3,7,9),true,(311821/1000000)⟩⟩, ⟨.polynomial 31,[36],⟨areaIndex (4,7,9),true,(155621/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[11, 195, 42, 131, 130, 129, 128],⟨areaIndex (0,1,9),true,(425199/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 195, 42, 132, 131, 130, 129],⟨areaIndex (0,6,9),true,(43461/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[23, 19, 41, 133, 132, 131, 130],⟨areaIndex (2,6,9),true,(84301/500000)⟩⟩, ⟨.polynomial 0,[150, 197, 18],⟨areaIndex (0,1,6),false,(149667/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(149667/250000)⟩, ⟨areaIndex (2,6,9),true,(84301/500000)⟩, ⟨areaIndex (0,6,9),true,(43461/250000)⟩,
    ⟨areaIndex (0,1,9),true,(425199/1000000)⟩, ⟨areaIndex (4,7,9),true,(155621/500000)⟩, ⟨areaIndex (3,7,9),true,(311821/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(139721/1000000)⟩, ⟨areaIndex (0,7,9),true,(304027/1000000)⟩, ⟨areaIndex (5,8,9),true,(40703/250000)⟩,
    ⟨areaIndex (4,7,8),false,(295643/500000)⟩, ⟨areaIndex (0,3,8),false,(407311/1000000)⟩, ⟨areaIndex (3,8,9),true,(22793/200000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 1,[151, 191, 14],⟨areaIndex (0,4,7),false,(299203/500000)⟩⟩, ⟨.polynomial 58,[199, 30, 173],⟨areaIndex (0,4,7),true,(9227/31250)⟩⟩,
    ⟨.polynomial 48,[22, 192, 171],⟨areaIndex (0,4,8),true,(83829/250000)⟩⟩, ⟨.polynomial 49,[194, 32, 165],⟨areaIndex (0,1,6),true,(9227/31250)⟩⟩,
    ⟨.polynomial 33,[7, 194, 165],⟨areaIndex (0,1,8),true,(611199/1000000)⟩⟩, ⟨.polynomial 34,[7, 195, 163],⟨areaIndex (0,6,8),true,(89961/250000)⟩⟩,
    ⟨.polynomial 35,[13, 196, 163],⟨areaIndex (0,7,8),true,(490027/1000000)⟩⟩, ⟨.polynomial 36,[8, 19, 165],⟨areaIndex (2,6,8),true,(73683/200000)⟩⟩,
    ⟨.polynomial 37,[189, 19, 177],⟨areaIndex (3,4,8),true,(59993/200000)⟩⟩, ⟨.polynomial 37,[152, 190, 20],⟨areaIndex (4,8,9),false,(26807/200000)⟩⟩,
    ⟨.polynomial 2,[152, 190, 26],⟨areaIndex (3,6,8),false,(99607/200000)⟩⟩, ⟨.polynomial 3,[153, 22, 19],⟨areaIndex (3,5,9),false,(3803/8000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(3803/8000)⟩, ⟨areaIndex (3,6,8),false,(99607/200000)⟩, ⟨areaIndex (4,8,9),false,(26807/200000)⟩,
    ⟨areaIndex (3,4,8),true,(59993/200000)⟩, ⟨areaIndex (2,6,8),true,(73683/200000)⟩, ⟨areaIndex (0,7,8),true,(490027/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(89961/250000)⟩, ⟨areaIndex (0,1,8),true,(611199/1000000)⟩, ⟨areaIndex (0,1,6),true,(9227/31250)⟩,
    ⟨areaIndex (0,4,8),true,(83829/250000)⟩, ⟨areaIndex (0,4,7),true,(9227/31250)⟩, ⟨areaIndex (0,4,7),false,(299203/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 50,[190, 34, 174],⟨areaIndex (3,1,6),true,(79217/250000)⟩⟩, ⟨.polynomial 4,[36, 24, 174],⟨areaIndex (3,1,8),true,(579461/1000000)⟩⟩,
    ⟨.polynomial 51,[20, 25, 172],⟨areaIndex (3,6,8),true,(173343/500000)⟩⟩, ⟨.polynomial 38,[20, 26, 172],⟨areaIndex (3,7,8),true,(259393/500000)⟩⟩,
    ⟨.polynomial 5,[222, 215, 220, 47, 169],⟨areaIndex (0,2,4),true,(33617/200000)⟩⟩, ⟨.polynomial 7,[221, 210, 45, 212, 166],⟨areaIndex (0,2,5),true,(25967/200000)⟩⟩,
    ⟨.polynomial 40,[33, 15, 31, 217, 167],⟨areaIndex (0,3,4),true,(11311/50000)⟩⟩, ⟨.polynomial 41,[34, 13, 32, 15, 168],⟨areaIndex (0,3,6),true,(139627/1000000)⟩⟩,
    ⟨.polynomial 9,[226, 204, 2, 207, 168],⟨areaIndex (0,2,8),true,(74777/500000)⟩⟩, ⟨.polynomial 10,[227, 200, 39, 208, 31],⟨areaIndex (2,3,5),true,(214283/1000000)⟩⟩,
    ⟨.polynomial 53,[228, 8, 37, 209, 32],⟨areaIndex (2,3,1),true,(84817/500000)⟩⟩, ⟨.polynomial 54,[229, 8, 3, 210, 33],⟨areaIndex (2,3,6),true,(55519/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(55519/500000)⟩, ⟨areaIndex (2,3,1),true,(84817/500000)⟩, ⟨areaIndex (2,3,5),true,(214283/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(74777/500000)⟩, ⟨areaIndex (0,3,6),true,(139627/1000000)⟩, ⟨areaIndex (0,3,4),true,(11311/50000)⟩,
    ⟨areaIndex (0,2,5),true,(25967/200000)⟩, ⟨areaIndex (0,2,4),true,(33617/200000)⟩, ⟨areaIndex (3,7,8),true,(259393/500000)⟩,
    ⟨areaIndex (3,6,8),true,(173343/500000)⟩, ⟨areaIndex (3,1,8),true,(579461/1000000)⟩, ⟨areaIndex (3,1,6),true,(79217/250000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 55,[39, 9, 37, 11, 165],⟨areaIndex (0,3,6),true,(18151/125000)⟩⟩, ⟨.polynomial 42,[207, 36, 206, 11, 168],⟨areaIndex (3,1,9),true,(15599/40000)⟩⟩,
    ⟨.polynomial 56,[206, 10, 43, 11, 168],⟨areaIndex (3,6,7),true,(146749/1000000)⟩⟩, ⟨.polynomial 13,[10, 46, 225, 212, 178],⟨areaIndex (2,4,6),true,(104897/1000000)⟩⟩,
    ⟨.polynomial 14,[9, 197, 25, 209, 171],⟨areaIndex (0,4,9),true,(76573/500000)⟩⟩, ⟨.polynomial 15,[228, 201, 227, 43, 28],⟨areaIndex (4,1,6),true,(127603/1000000)⟩⟩,
    ⟨.polynomial 16,[12, 209, 223, 8, 176],⟨areaIndex (0,3,5),true,(16653/62500)⟩⟩, ⟨.polynomial 17,[211, 39, 210, 196, 19],⟨areaIndex (5,6,8),true,(83811/500000)⟩⟩,
    ⟨.polynomial 18,[236, 214, 231, 9, 179],⟨areaIndex (0,3,1),true,(92021/500000)⟩⟩, ⟨.polynomial 19,[232, 195, 224, 3, 33],⟨areaIndex (4,1,7),true,(127631/1000000)⟩⟩,
    ⟨.polynomial 45,[32, 194, 27, 206, 43],⟨areaIndex (0,6,7),true,(123513/1000000)⟩⟩, ⟨.polynomial 20,[14, 214, 228, 222, 181],⟨areaIndex (0,3,8),true,(5869/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(5869/31250)⟩, ⟨areaIndex (0,6,7),true,(123513/1000000)⟩, ⟨areaIndex (4,1,7),true,(127631/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(92021/500000)⟩, ⟨areaIndex (5,6,8),true,(83811/500000)⟩, ⟨areaIndex (0,3,5),true,(16653/62500)⟩,
    ⟨areaIndex (4,1,6),true,(127603/1000000)⟩, ⟨areaIndex (0,4,9),true,(76573/500000)⟩, ⟨areaIndex (2,4,6),true,(104897/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(146749/1000000)⟩, ⟨areaIndex (3,1,9),true,(15599/40000)⟩, ⟨areaIndex (0,3,6),true,(18151/125000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 20,[46, 182, 229, 223, 215],⟨areaIndex (0,2,8),false,(216521/500000)⟩⟩, ⟨.polynomial 21,[16, 45, 227, 221, 187],⟨areaIndex (2,8,9),true,(108607/1000000)⟩⟩,
    ⟨.polynomial 22,[2, 46, 228, 217, 188],⟨areaIndex (3,8,9),true,(14527/125000)⟩⟩, ⟨.polynomial 22,[189, 178, 229, 218, 47],⟨areaIndex (0,3,8),false,(191387/500000)⟩⟩,
    ⟨.polynomial 57,[180, 30, 31, 197, 1],⟨areaIndex (4,7,8),false,(554777/1000000)⟩⟩, ⟨.polynomial 24,[220, 199, 2, 9, 30],⟨areaIndex (5,8,9),true,(168707/1000000)⟩⟩,
    ⟨.polynomial 25,[13, 199, 232, 46, 32],⟨areaIndex (0,7,9),true,(161107/500000)⟩⟩, ⟨.polynomial 47,[224, 201, 4, 214, 33],⟨areaIndex (3,6,9),true,(36291/250000)⟩⟩,
    ⟨.polynomial 26,[225, 201, 5, 48, 34],⟨areaIndex (3,7,9),true,(41799/125000)⟩⟩, ⟨.polynomial 31,[35],⟨areaIndex (4,7,9),true,(62993/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[13, 245, 41, 181, 180, 179, 178],⟨areaIndex (0,1,9),true,(219809/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[22, 245, 41, 182, 181, 180, 179],⟨areaIndex (0,6,9),true,(90007/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(90007/500000)⟩, ⟨areaIndex (0,1,9),true,(219809/500000)⟩, ⟨areaIndex (4,7,9),true,(62993/200000)⟩,
    ⟨areaIndex (3,7,9),true,(41799/125000)⟩, ⟨areaIndex (3,6,9),true,(36291/250000)⟩, ⟨areaIndex (0,7,9),true,(161107/500000)⟩,
    ⟨areaIndex (5,8,9),true,(168707/1000000)⟩, ⟨areaIndex (4,7,8),false,(554777/1000000)⟩, ⟨areaIndex (0,3,8),false,(191387/500000)⟩,
    ⟨areaIndex (3,8,9),true,(14527/125000)⟩, ⟨areaIndex (2,8,9),true,(108607/1000000)⟩, ⟨areaIndex (0,2,8),false,(216521/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[24, 20, 40, 183, 182, 181, 180],⟨areaIndex (2,6,9),true,(4461/25000)⟩⟩, ⟨.polynomial 0,[200, 247, 19],⟨areaIndex (0,1,6),false,(597863/1000000)⟩⟩,
    ⟨.polynomial 1,[201, 241, 16],⟨areaIndex (0,4,7),false,(119567/200000)⟩⟩, ⟨.polynomial 58,[249, 16, 223],⟨areaIndex (0,4,7),true,(309513/1000000)⟩⟩,
    ⟨.polynomial 48,[23, 242, 221],⟨areaIndex (0,4,8),true,(169573/500000)⟩⟩, ⟨.polynomial 49,[244, 18, 215],⟨areaIndex (0,1,6),true,(309513/1000000)⟩⟩,
    ⟨.polynomial 33,[7, 244, 215],⟨areaIndex (0,1,8),true,(312809/500000)⟩⟩, ⟨.polynomial 34,[7, 245, 213],⟨areaIndex (0,6,8),true,(183007/500000)⟩⟩,
    ⟨.polynomial 35,[13, 246, 213],⟨areaIndex (0,7,8),true,(254107/500000)⟩⟩, ⟨.polynomial 36,[8, 19, 215],⟨areaIndex (2,6,8),true,(380047/1000000)⟩⟩,
    ⟨.polynomial 37,[239, 19, 227],⟨areaIndex (3,4,8),true,(37777/125000)⟩⟩, ⟨.polynomial 37,[202, 240, 20],⟨areaIndex (4,8,9),false,(16473/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(16473/125000)⟩, ⟨areaIndex (3,4,8),true,(37777/125000)⟩, ⟨areaIndex (2,6,8),true,(380047/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(254107/500000)⟩, ⟨areaIndex (0,6,8),true,(183007/500000)⟩, ⟨areaIndex (0,1,8),true,(312809/500000)⟩,
    ⟨areaIndex (0,1,6),true,(309513/1000000)⟩, ⟨areaIndex (0,4,8),true,(169573/500000)⟩, ⟨areaIndex (0,4,7),true,(309513/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(119567/200000)⟩, ⟨areaIndex (0,1,6),false,(597863/1000000)⟩, ⟨areaIndex (2,6,9),true,(4461/25000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 2,[202, 240, 28],⟨areaIndex (3,6,8),false,(49153/100000)⟩⟩, ⟨.polynomial 3,[203, 22, 19],⟨areaIndex (3,5,9),false,(467229/1000000)⟩⟩,
    ⟨.polynomial 50,[240, 35, 224],⟨areaIndex (3,1,6),true,(332749/1000000)⟩⟩, ⟨.polynomial 4,[37, 24, 224],⟨areaIndex (3,1,8),true,(599191/1000000)⟩⟩,
    ⟨.polynomial 51,[20, 25, 222],⟨areaIndex (3,6,8),true,(17719/50000)⟩⟩, ⟨.polynomial 38,[20, 26, 222],⟨areaIndex (3,7,8),true,(67951/125000)⟩⟩,
    ⟨.polynomial 38,[206, 27, 223],⟨areaIndex (3,7,9),false,(239969/500000)⟩⟩, ⟨.polynomial 39,[234, 35, 227],⟨areaIndex (5,7,8),true,(176811/500000)⟩⟩,
    ⟨.polynomial 5,[274, 267, 272, 49, 221],⟨areaIndex (0,2,4),true,(169743/1000000)⟩⟩, ⟨.polynomial 59,[275, 14, 273, 33, 222],⟨areaIndex (0,2,8),true,(37511/250000)⟩⟩,
    ⟨.polynomial 60,[276, 13, 273, 34, 33],⟨areaIndex (0,3,7),true,(149477/1000000)⟩⟩, ⟨.polynomial 7,[275, 264, 1, 266, 220],⟨areaIndex (0,2,5),true,(32501/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(32501/250000)⟩, ⟨areaIndex (0,3,7),true,(149477/1000000)⟩, ⟨areaIndex (0,2,8),true,(37511/250000)⟩,
    ⟨areaIndex (0,2,4),true,(169743/1000000)⟩, ⟨areaIndex (5,7,8),true,(176811/500000)⟩, ⟨areaIndex (3,7,9),false,(239969/500000)⟩,
    ⟨areaIndex (3,7,8),true,(67951/125000)⟩, ⟨areaIndex (3,6,8),true,(17719/50000)⟩, ⟨areaIndex (3,1,8),true,(599191/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(332749/1000000)⟩, ⟨areaIndex (3,5,9),false,(467229/1000000)⟩, ⟨areaIndex (3,6,8),false,(49153/100000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 40,[39, 19, 36, 271, 221],⟨areaIndex (0,3,4),true,(58877/250000)⟩⟩, ⟨.polynomial 41,[40, 17, 37, 19, 222],⟨areaIndex (0,3,6),true,(38331/250000)⟩⟩,
    ⟨.polynomial 10,[280, 253, 43, 261, 34],⟨areaIndex (2,3,5),true,(233353/1000000)⟩⟩, ⟨.polynomial 53,[281, 11, 42, 262, 35],⟨areaIndex (2,3,1),true,(23787/125000)⟩⟩,
    ⟨.polynomial 54,[282, 11, 2, 263, 36],⟨areaIndex (2,3,6),true,(123353/1000000)⟩⟩, ⟨.polynomial 61,[283, 11, 6, 264, 37],⟨areaIndex (2,3,7),true,(84197/500000)⟩⟩,
    ⟨.polynomial 55,[45, 13, 42, 15, 219],⟨areaIndex (0,3,6),true,(79807/500000)⟩⟩, ⟨.polynomial 42,[261, 40, 260, 15, 222],⟨areaIndex (3,1,9),true,(399937/1000000)⟩⟩,
    ⟨.polynomial 13,[11, 50, 278, 265, 231],⟨areaIndex (2,4,6),true,(105321/1000000)⟩⟩, ⟨.polynomial 14,[8, 250, 28, 262, 224],⟨areaIndex (0,4,9),true,(156723/1000000)⟩⟩,
    ⟨.polynomial 15,[281, 254, 280, 48, 31],⟨areaIndex (4,1,6),true,(63907/500000)⟩⟩, ⟨.polynomial 16,[11, 262, 276, 8, 229],⟨areaIndex (0,3,5),true,(56269/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(56269/200000)⟩, ⟨areaIndex (4,1,6),true,(63907/500000)⟩, ⟨areaIndex (0,4,9),true,(156723/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(105321/1000000)⟩, ⟨areaIndex (3,1,9),true,(399937/1000000)⟩, ⟨areaIndex (0,3,6),true,(79807/500000)⟩,
    ⟨areaIndex (2,3,7),true,(84197/500000)⟩, ⟨areaIndex (2,3,6),true,(123353/1000000)⟩, ⟨areaIndex (2,3,1),true,(23787/125000)⟩,
    ⟨areaIndex (2,3,5),true,(233353/1000000)⟩, ⟨areaIndex (0,3,6),true,(38331/250000)⟩, ⟨areaIndex (0,3,4),true,(58877/250000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 44,[0, 16, 278, 263, 234],⟨areaIndex (3,5,7),true,(200413/1000000)⟩⟩, ⟨.polynomial 62,[10, 53, 269, 265, 227],⟨areaIndex (2,5,6),true,(68907/500000)⟩⟩,
    ⟨.polynomial 63,[266, 250, 1, 251, 24],⟨areaIndex (5,6,7),true,(3817/40000)⟩⟩, ⟨.polynomial 17,[267, 45, 266, 252, 25],⟨areaIndex (5,6,8),true,(85859/500000)⟩⟩,
    ⟨.polynomial 18,[292, 270, 287, 12, 235],⟨areaIndex (0,3,1),true,(198521/1000000)⟩⟩, ⟨.polynomial 64,[0, 55, 288, 267, 233],⟨areaIndex (0,1,7),true,(931/10000)⟩⟩,
    ⟨.polynomial 19,[289, 252, 0, 7, 40],⟨areaIndex (4,1,7),true,(127857/1000000)⟩⟩, ⟨.polynomial 65,[294, 25, 34, 13, 236],⟨areaIndex (0,3,7),true,(20979/125000)⟩⟩,
    ⟨.polynomial 45,[40, 252, 35, 264, 51],⟨areaIndex (0,6,7),true,(137079/1000000)⟩⟩, ⟨.polynomial 46,[194, 253, 27, 265, 52],⟨areaIndex (3,6,7),true,(39671/250000)⟩⟩,
    ⟨.polynomial 20,[24, 273, 287, 281, 240],⟨areaIndex (0,3,8),true,(188187/1000000)⟩⟩, ⟨.polynomial 21,[25, 53, 285, 279, 245],⟨areaIndex (2,8,9),true,(21957/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(21957/200000)⟩, ⟨areaIndex (0,3,8),true,(188187/1000000)⟩, ⟨areaIndex (3,6,7),true,(39671/250000)⟩,
    ⟨areaIndex (0,6,7),true,(137079/1000000)⟩, ⟨areaIndex (0,3,7),true,(20979/125000)⟩, ⟨areaIndex (4,1,7),true,(127857/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(931/10000)⟩, ⟨areaIndex (0,3,1),true,(198521/1000000)⟩, ⟨areaIndex (5,6,8),true,(85859/500000)⟩,
    ⟨areaIndex (5,6,7),true,(3817/40000)⟩, ⟨areaIndex (2,5,6),true,(68907/500000)⟩, ⟨areaIndex (3,5,7),true,(200413/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 22,[1, 54, 286, 275, 246],⟨areaIndex (3,8,9),true,(117647/1000000)⟩⟩, ⟨.polynomial 22,[247, 236, 287, 276, 55],⟨areaIndex (0,3,8),false,(369399/1000000)⟩⟩,
    ⟨.polynomial 57,[238, 38, 39, 255, 1],⟨areaIndex (4,7,8),false,(66633/125000)⟩⟩, ⟨.polynomial 24,[278, 257, 2, 11, 38],⟨areaIndex (5,8,9),true,(21551/125000)⟩⟩,
    ⟨.polynomial 25,[18, 257, 290, 54, 40],⟨areaIndex (0,7,9),true,(33287/100000)⟩⟩, ⟨.polynomial 47,[282, 259, 4, 272, 41],⟨areaIndex (3,6,9),true,(148653/1000000)⟩⟩,
    ⟨.polynomial 26,[283, 259, 5, 56, 42],⟨areaIndex (3,7,9),true,(346807/1000000)⟩⟩, ⟨.polynomial 26,[284, 260, 6, 57, 36],⟨areaIndex (4,8,9),true,(23807/250000)⟩⟩,
    ⟨.polynomial 31,[44],⟨areaIndex (4,7,9),true,(9913/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[311, 36, 35, 240, 239, 238, 237],⟨areaIndex (0,2,9),true,(129487/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[17, 305, 51, 241, 240, 239, 238],⟨areaIndex (0,1,9),true,(112533/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[28, 305, 51, 242, 241, 240, 239],⟨areaIndex (0,6,9),true,(297/1600)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(297/1600)⟩, ⟨areaIndex (0,1,9),true,(112533/250000)⟩, ⟨areaIndex (0,2,9),true,(129487/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(9913/31250)⟩, ⟨areaIndex (4,8,9),true,(23807/250000)⟩, ⟨areaIndex (3,7,9),true,(346807/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(148653/1000000)⟩, ⟨areaIndex (0,7,9),true,(33287/100000)⟩, ⟨areaIndex (5,8,9),true,(21551/125000)⟩,
    ⟨areaIndex (4,7,8),false,(66633/125000)⟩, ⟨areaIndex (0,3,8),false,(369399/1000000)⟩, ⟨areaIndex (3,8,9),true,(117647/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[31, 27, 50, 243, 242, 241, 240],⟨areaIndex (2,6,9),true,(46291/250000)⟩⟩, ⟨.polynomial 0,[260, 307, 26],⟨areaIndex (0,1,6),false,(149413/250000)⟩⟩,
    ⟨.polynomial 1,[261, 20, 19],⟨areaIndex (0,4,7),false,(597509/1000000)⟩⟩, ⟨.polynomial 58,[309, 18, 283],⟨areaIndex (0,4,7),true,(323079/1000000)⟩⟩,
    ⟨.polynomial 48,[30, 302, 8],⟨areaIndex (0,4,8),true,(344951/1000000)⟩⟩, ⟨.polynomial 66,[307, 23, 281],⟨areaIndex (0,5,1),true,(2791/10000)⟩⟩,
    ⟨.polynomial 67,[264, 304, 14],⟨areaIndex (0,5,9),false,(276529/500000)⟩⟩, ⟨.polynomial 49,[25, 22, 277],⟨areaIndex (0,1,6),true,(323179/1000000)⟩⟩,
    ⟨.polynomial 33,[9, 306, 277],⟨areaIndex (0,1,8),true,(159033/250000)⟩⟩, ⟨.polynomial 34,[9, 307, 275],⟨areaIndex (0,6,8),true,(2973/8000)⟩⟩,
    ⟨.polynomial 35,[17, 308, 275],⟨areaIndex (0,7,8),true,(51887/100000)⟩⟩, ⟨.polynomial 68,[33, 10, 284],⟨areaIndex (2,5,9),true,(207989/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(207989/500000)⟩, ⟨areaIndex (0,7,8),true,(51887/100000)⟩, ⟨areaIndex (0,6,8),true,(2973/8000)⟩,
    ⟨areaIndex (0,1,8),true,(159033/250000)⟩, ⟨areaIndex (0,1,6),true,(323179/1000000)⟩, ⟨areaIndex (0,5,9),false,(276529/500000)⟩,
    ⟨areaIndex (0,5,1),true,(2791/10000)⟩, ⟨areaIndex (0,4,8),true,(344951/1000000)⟩, ⟨areaIndex (0,4,7),true,(323079/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(597509/1000000)⟩, ⟨areaIndex (0,1,6),false,(149413/250000)⟩, ⟨areaIndex (2,6,9),true,(46291/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 36,[11, 24, 278],⟨areaIndex (2,6,8),true,(387949/1000000)⟩⟩, ⟨.polynomial 37,[302, 24, 17],⟨areaIndex (3,4,8),true,(2447/8000)⟩⟩,
    ⟨.polynomial 37,[265, 303, 18],⟨areaIndex (3,8,9),false,(38193/250000)⟩⟩, ⟨.polynomial 37,[266, 304, 26],⟨areaIndex (4,8,9),false,(130353/1000000)⟩⟩,
    ⟨.polynomial 2,[266, 304, 36],⟨areaIndex (3,6,8),false,(243717/500000)⟩⟩, ⟨.polynomial 3,[267, 28, 25],⟨areaIndex (3,5,9),false,(462097/1000000)⟩⟩,
    ⟨.polynomial 50,[304, 32, 288],⟨areaIndex (3,1,6),true,(86171/250000)⟩⟩, ⟨.polynomial 4,[47, 30, 288],⟨areaIndex (3,1,8),true,(76323/125000)⟩⟩,
    ⟨.polynomial 51,[26, 31, 286],⟨areaIndex (3,6,8),true,(3593/10000)⟩⟩, ⟨.polynomial 38,[26, 32, 286],⟨areaIndex (3,7,8),true,(278727/500000)⟩⟩,
    ⟨.polynomial 38,[270, 33, 287],⟨areaIndex (3,7,9),false,(478507/1000000)⟩⟩, ⟨.polynomial 39,[44, 43, 291],⟨areaIndex (5,7,8),true,(360143/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(360143/1000000)⟩, ⟨areaIndex (3,7,9),false,(478507/1000000)⟩, ⟨areaIndex (3,7,8),true,(278727/500000)⟩,
    ⟨areaIndex (3,6,8),true,(3593/10000)⟩, ⟨areaIndex (3,1,8),true,(76323/125000)⟩, ⟨areaIndex (3,1,6),true,(86171/250000)⟩,
    ⟨areaIndex (3,5,9),false,(462097/1000000)⟩, ⟨areaIndex (3,6,8),false,(243717/500000)⟩, ⟨areaIndex (4,8,9),false,(130353/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(38193/250000)⟩, ⟨areaIndex (3,4,8),true,(2447/8000)⟩, ⟨areaIndex (2,6,8),true,(387949/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 69,[45, 297, 291],⟨areaIndex (5,7,9),true,(11257/40000)⟩⟩, ⟨.polynomial 5,[339, 332, 337, 60, 286],⟨areaIndex (0,2,4),true,(2679/15625)⟩⟩,
    ⟨.polynomial 59,[340, 17, 338, 39, 287],⟨areaIndex (0,2,8),true,(152053/1000000)⟩⟩, ⟨.polynomial 7,[339, 328, 0, 21, 284],⟨areaIndex (0,2,5),true,(130707/1000000)⟩⟩,
    ⟨.polynomial 40,[47, 23, 41, 335, 285],⟨areaIndex (0,3,4),true,(243237/1000000)⟩⟩, ⟨.polynomial 41,[48, 19, 42, 21, 286],⟨areaIndex (0,3,6),true,(82223/500000)⟩⟩,
    ⟨.polynomial 10,[344, 317, 54, 325, 40],⟨areaIndex (2,3,5),true,(245553/1000000)⟩⟩, ⟨.polynomial 53,[345, 11, 50, 326, 41],⟨areaIndex (2,3,1),true,(2037/10000)⟩⟩,
    ⟨.polynomial 54,[346, 11, 2, 327, 42],⟨areaIndex (2,3,6),true,(65929/500000)⟩⟩, ⟨.polynomial 61,[347, 11, 49, 328, 43],⟨areaIndex (2,3,7),true,(91299/500000)⟩⟩,
    ⟨.polynomial 55,[53, 13, 47, 15, 283],⟨areaIndex (0,3,6),true,(170213/1000000)⟩⟩, ⟨.polynomial 42,[325, 46, 324, 15, 286],⟨areaIndex (3,1,9),true,(101489/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(101489/250000)⟩, ⟨areaIndex (0,3,6),true,(170213/1000000)⟩, ⟨areaIndex (2,3,7),true,(91299/500000)⟩,
    ⟨areaIndex (2,3,6),true,(65929/500000)⟩, ⟨areaIndex (2,3,1),true,(2037/10000)⟩, ⟨areaIndex (2,3,5),true,(245553/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(82223/500000)⟩, ⟨areaIndex (0,3,4),true,(243237/1000000)⟩, ⟨areaIndex (0,2,5),true,(130707/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(152053/1000000)⟩, ⟨areaIndex (0,2,4),true,(2679/15625)⟩, ⟨areaIndex (5,7,9),true,(11257/40000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 13,[10, 61, 342, 329, 295],⟨areaIndex (2,4,6),true,(3301/31250)⟩⟩, ⟨.polynomial 14,[8, 41, 32, 326, 288],⟨areaIndex (0,4,9),true,(40501/250000)⟩⟩,
    ⟨.polynomial 15,[345, 318, 344, 55, 35],⟨areaIndex (4,1,6),true,(63959/500000)⟩⟩, ⟨.polynomial 16,[11, 326, 340, 8, 293],⟨areaIndex (0,3,5),true,(58267/200000)⟩⟩,
    ⟨.polynomial 43,[0, 60, 341, 328, 290],⟨areaIndex (0,5,6),true,(76161/500000)⟩⟩, ⟨.polynomial 44,[1, 17, 343, 328, 299],⟨areaIndex (3,5,7),true,(207051/1000000)⟩⟩,
    ⟨.polynomial 62,[11, 62, 334, 330, 292],⟨areaIndex (2,5,6),true,(14187/100000)⟩⟩, ⟨.polynomial 63,[331, 18, 1, 316, 25],⟨areaIndex (5,6,7),true,(24577/250000)⟩⟩,
    ⟨.polynomial 17,[332, 52, 331, 317, 26],⟨areaIndex (5,6,8),true,(17437/100000)⟩⟩, ⟨.polynomial 18,[357, 335, 352, 13, 300],⟨areaIndex (0,3,1),true,(103957/500000)⟩⟩,
    ⟨.polynomial 64,[0, 63, 353, 332, 298],⟨areaIndex (0,1,7),true,(9439/100000)⟩⟩, ⟨.polynomial 19,[354, 317, 0, 8, 45],⟨areaIndex (4,1,7),true,(25639/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(25639/200000)⟩, ⟨areaIndex (0,1,7),true,(9439/100000)⟩, ⟨areaIndex (0,3,1),true,(103957/500000)⟩,
    ⟨areaIndex (5,6,8),true,(17437/100000)⟩, ⟨areaIndex (5,6,7),true,(24577/250000)⟩, ⟨areaIndex (2,5,6),true,(14187/100000)⟩,
    ⟨areaIndex (3,5,7),true,(207051/1000000)⟩, ⟨areaIndex (0,5,6),true,(76161/500000)⟩, ⟨areaIndex (0,3,5),true,(58267/200000)⟩,
    ⟨areaIndex (4,1,6),true,(63959/500000)⟩, ⟨areaIndex (0,4,9),true,(40501/250000)⟩, ⟨areaIndex (2,4,6),true,(3301/31250)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 65,[359, 26, 37, 14, 301],⟨areaIndex (0,3,7),true,(180717/1000000)⟩⟩, ⟨.polynomial 45,[45, 317, 38, 329, 58],⟨areaIndex (0,6,7),true,(146889/1000000)⟩⟩,
    ⟨.polynomial 46,[259, 318, 28, 330, 59],⟨areaIndex (3,6,7),true,(167563/1000000)⟩⟩, ⟨.polynomial 20,[24, 338, 352, 346, 305],⟨areaIndex (0,3,8),true,(189743/1000000)⟩⟩,
    ⟨.polynomial 22,[0, 60, 350, 339, 310],⟨areaIndex (3,8,9),true,(59413/500000)⟩⟩, ⟨.polynomial 22,[311, 38, 351, 340, 61],⟨areaIndex (0,3,8),false,(350893/1000000)⟩⟩,
    ⟨.polynomial 57,[302, 38, 40, 319, 1],⟨areaIndex (4,7,8),false,(129153/250000)⟩⟩, ⟨.polynomial 24,[342, 321, 2, 10, 38],⟨areaIndex (5,8,9),true,(174919/1000000)⟩⟩,
    ⟨.polynomial 70,[58, 0, 354, 44, 49],⟨areaIndex (2,8,9),true,(55451/500000)⟩⟩, ⟨.polynomial 25,[19, 322, 355, 60, 41],⟨areaIndex (0,7,9),true,(170949/500000)⟩⟩,
    ⟨.polynomial 47,[347, 324, 5, 337, 42],⟨areaIndex (3,6,9),true,(75563/500000)⟩⟩, ⟨.polynomial 26,[348, 324, 6, 62, 43],⟨areaIndex (3,7,9),true,(71103/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(71103/200000)⟩, ⟨areaIndex (3,6,9),true,(75563/500000)⟩, ⟨areaIndex (0,7,9),true,(170949/500000)⟩,
    ⟨areaIndex (2,8,9),true,(55451/500000)⟩, ⟨areaIndex (5,8,9),true,(174919/1000000)⟩, ⟨areaIndex (4,7,8),false,(129153/250000)⟩,
    ⟨areaIndex (0,3,8),false,(350893/1000000)⟩, ⟨areaIndex (3,8,9),true,(59413/500000)⟩, ⟨areaIndex (0,3,8),true,(189743/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(167563/1000000)⟩, ⟨areaIndex (0,6,7),true,(146889/1000000)⟩, ⟨areaIndex (0,3,7),true,(180717/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 26,[349, 325, 7, 63, 37],⟨areaIndex (4,8,9),true,(6053/62500)⟩⟩, ⟨.polynomial 31,[45],⟨areaIndex (4,7,9),true,(318647/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[376, 36, 35, 305, 304, 303, 302],⟨areaIndex (0,2,9),true,(65251/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[17, 370, 54, 306, 305, 304, 303],⟨areaIndex (0,1,9),true,(457269/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[29, 370, 54, 307, 306, 305, 304],⟨areaIndex (0,6,9),true,(95023/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[32, 28, 52, 308, 307, 306, 305],⟨areaIndex (2,6,9),true,(9489/50000)⟩⟩,
    ⟨.polynomial 0,[325, 372, 27],⟨areaIndex (0,1,6),false,(149387/250000)⟩⟩, ⟨.polynomial 1,[326, 20, 19],⟨areaIndex (0,4,7),false,(595881/1000000)⟩⟩,
    ⟨.polynomial 58,[374, 18, 348],⟨areaIndex (0,4,7),true,(332889/1000000)⟩⟩, ⟨.polynomial 48,[31, 367, 8],⟨areaIndex (0,4,8),true,(87963/250000)⟩⟩,
    ⟨.polynomial 66,[372, 23, 346],⟨areaIndex (0,5,1),true,(28039/100000)⟩⟩, ⟨.polynomial 71,[30, 61, 26],⟨areaIndex (0,5,8),true,(698317/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(698317/1000000)⟩, ⟨areaIndex (0,5,1),true,(28039/100000)⟩, ⟨areaIndex (0,4,8),true,(87963/250000)⟩,
    ⟨areaIndex (0,4,7),true,(332889/1000000)⟩, ⟨areaIndex (0,4,7),false,(595881/1000000)⟩, ⟨areaIndex (0,1,6),false,(149387/250000)⟩,
    ⟨areaIndex (2,6,9),true,(9489/50000)⟩, ⟨areaIndex (0,6,9),true,(95023/500000)⟩, ⟨areaIndex (0,1,9),true,(457269/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(65251/500000)⟩, ⟨areaIndex (4,7,9),true,(318647/1000000)⟩, ⟨areaIndex (4,8,9),true,(6053/62500)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 67,[330, 370, 16],⟨areaIndex (0,5,9),false,(550547/1000000)⟩⟩, ⟨.polynomial 49,[26, 23, 343],⟨areaIndex (0,1,6),true,(334279/1000000)⟩⟩,
    ⟨.polynomial 33,[10, 372, 343],⟨areaIndex (0,1,8),true,(643269/1000000)⟩⟩, ⟨.polynomial 34,[10, 373, 341],⟨areaIndex (0,6,8),true,(188023/500000)⟩⟩,
    ⟨.polynomial 35,[18, 374, 341],⟨areaIndex (0,7,8),true,(263949/500000)⟩⟩, ⟨.polynomial 72,[34, 64, 32],⟨areaIndex (2,5,8),true,(704189/1000000)⟩⟩,
    ⟨.polynomial 68,[35, 12, 351],⟨areaIndex (2,5,9),true,(8493/20000)⟩⟩, ⟨.polynomial 36,[13, 22, 345],⟨areaIndex (2,6,8),true,(196841/500000)⟩⟩,
    ⟨.polynomial 37,[369, 27, 19],⟨areaIndex (3,4,8),true,(154337/500000)⟩⟩, ⟨.polynomial 37,[332, 370, 20],⟨areaIndex (3,8,9),false,(9447/62500)⟩⟩,
    ⟨.polynomial 37,[333, 371, 29],⟨areaIndex (4,8,9),false,(64587/500000)⟩⟩, ⟨.polynomial 2,[333, 371, 38],⟨areaIndex (3,6,8),false,(242391/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(242391/500000)⟩, ⟨areaIndex (4,8,9),false,(64587/500000)⟩, ⟨areaIndex (3,8,9),false,(9447/62500)⟩,
    ⟨areaIndex (3,4,8),true,(154337/500000)⟩, ⟨areaIndex (2,6,8),true,(196841/500000)⟩, ⟨areaIndex (2,5,9),true,(8493/20000)⟩,
    ⟨areaIndex (2,5,8),true,(704189/1000000)⟩, ⟨areaIndex (0,7,8),true,(263949/500000)⟩, ⟨areaIndex (0,6,8),true,(188023/500000)⟩,
    ⟨areaIndex (0,1,8),true,(643269/1000000)⟩, ⟨areaIndex (0,1,6),true,(334279/1000000)⟩, ⟨areaIndex (0,5,9),false,(550547/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 3,[334, 31, 28],⟨areaIndex (3,5,9),false,(458407/1000000)⟩⟩, ⟨.polynomial 73,[373, 26, 358],⟨areaIndex (3,5,9),true,(168563/500000)⟩⟩,
    ⟨.polynomial 50,[372, 35, 356],⟨areaIndex (3,1,6),true,(353563/1000000)⟩⟩, ⟨.polynomial 4,[51, 34, 356],⟨areaIndex (3,1,8),true,(308891/500000)⟩⟩,
    ⟨.polynomial 51,[29, 35, 354],⟨areaIndex (3,6,8),true,(45369/125000)⟩⟩, ⟨.polynomial 38,[29, 36, 354],⟨areaIndex (3,7,8),true,(567341/1000000)⟩⟩,
    ⟨.polynomial 38,[338, 37, 355],⟨areaIndex (3,7,9),false,(29833/62500)⟩⟩, ⟨.polynomial 39,[47, 46, 359],⟨areaIndex (5,7,8),true,(182839/500000)⟩⟩,
    ⟨.polynomial 69,[48, 365, 359],⟨areaIndex (5,7,9),true,(71077/250000)⟩⟩, ⟨.polynomial 5,[407, 400, 405, 64, 354],⟨areaIndex (0,2,4),true,(86441/500000)⟩⟩,
    ⟨.polynomial 59,[408, 19, 406, 42, 355],⟨areaIndex (0,2,8),true,(153657/1000000)⟩⟩, ⟨.polynomial 7,[407, 23, 0, 24, 352],⟨areaIndex (0,2,5),true,(131987/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(131987/1000000)⟩, ⟨areaIndex (0,2,8),true,(153657/1000000)⟩, ⟨areaIndex (0,2,4),true,(86441/500000)⟩,
    ⟨areaIndex (5,7,9),true,(71077/250000)⟩, ⟨areaIndex (5,7,8),true,(182839/500000)⟩, ⟨areaIndex (3,7,9),false,(29833/62500)⟩,
    ⟨areaIndex (3,7,8),true,(567341/1000000)⟩, ⟨areaIndex (3,6,8),true,(45369/125000)⟩, ⟨areaIndex (3,1,8),true,(308891/500000)⟩,
    ⟨areaIndex (3,1,6),true,(353563/1000000)⟩, ⟨areaIndex (3,5,9),true,(168563/500000)⟩, ⟨areaIndex (3,5,9),false,(458407/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 40,[50, 26, 44, 403, 353],⟨areaIndex (0,3,4),true,(62567/250000)⟩⟩, ⟨.polynomial 41,[51, 21, 45, 23, 354],⟨areaIndex (0,3,6),true,(173021/1000000)⟩⟩,
    ⟨.polynomial 10,[412, 385, 58, 393, 44],⟨areaIndex (2,3,5),true,(261151/1000000)⟩⟩, ⟨.polynomial 53,[413, 11, 53, 394, 45],⟨areaIndex (2,3,1),true,(5471/25000)⟩⟩,
    ⟨.polynomial 54,[414, 11, 2, 395, 46],⟨areaIndex (2,3,6),true,(142053/1000000)⟩⟩, ⟨.polynomial 61,[415, 11, 52, 396, 47],⟨areaIndex (2,3,7),true,(198263/1000000)⟩⟩,
    ⟨.polynomial 55,[56, 13, 50, 15, 351],⟨areaIndex (0,3,6),true,(35631/200000)⟩⟩, ⟨.polynomial 42,[393, 50, 392, 15, 354],⟨areaIndex (3,1,9),true,(410319/1000000)⟩⟩,
    ⟨.polynomial 13,[10, 65, 410, 397, 363],⟨areaIndex (2,4,6),true,(105877/1000000)⟩⟩, ⟨.polynomial 14,[8, 44, 35, 394, 356],⟨areaIndex (0,4,9),true,(83519/500000)⟩⟩,
    ⟨.polynomial 15,[413, 386, 412, 58, 38],⟨areaIndex (4,1,6),true,(128321/1000000)⟩⟩, ⟨.polynomial 16,[11, 394, 35, 8, 361],⟨areaIndex (0,3,5),true,(152831/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(152831/500000)⟩, ⟨areaIndex (4,1,6),true,(128321/1000000)⟩, ⟨areaIndex (0,4,9),true,(83519/500000)⟩,
    ⟨areaIndex (2,4,6),true,(105877/1000000)⟩, ⟨areaIndex (3,1,9),true,(410319/1000000)⟩, ⟨areaIndex (0,3,6),true,(35631/200000)⟩,
    ⟨areaIndex (2,3,7),true,(198263/1000000)⟩, ⟨areaIndex (2,3,6),true,(142053/1000000)⟩, ⟨areaIndex (2,3,1),true,(5471/25000)⟩,
    ⟨areaIndex (2,3,5),true,(261151/1000000)⟩, ⟨areaIndex (0,3,6),true,(173021/1000000)⟩, ⟨areaIndex (0,3,4),true,(62567/250000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 43,[0, 63, 36, 396, 358],⟨areaIndex (0,5,6),true,(39301/250000)⟩⟩, ⟨.polynomial 44,[1, 17, 411, 396, 367],⟨areaIndex (3,5,7),true,(107711/500000)⟩⟩,
    ⟨.polynomial 62,[11, 65, 32, 398, 360],⟨areaIndex (2,5,6),true,(147611/1000000)⟩⟩, ⟨.polynomial 63,[399, 18, 1, 384, 26],⟨areaIndex (5,6,7),true,(101383/1000000)⟩⟩,
    ⟨.polynomial 17,[400, 56, 399, 385, 27],⟨areaIndex (5,6,8),true,(176283/1000000)⟩⟩, ⟨.polynomial 18,[425, 403, 420, 13, 368],⟨areaIndex (0,3,1),true,(54631/250000)⟩⟩,
    ⟨.polynomial 64,[0, 66, 421, 400, 366],⟨areaIndex (0,1,7),true,(1498/15625)⟩⟩, ⟨.polynomial 19,[422, 385, 0, 8, 48],⟨areaIndex (4,1,7),true,(128599/1000000)⟩⟩,
    ⟨.polynomial 65,[427, 26, 39, 14, 369],⟨areaIndex (0,3,7),true,(97039/500000)⟩⟩, ⟨.polynomial 45,[48, 385, 40, 397, 62],⟨areaIndex (0,6,7),true,(77479/500000)⟩⟩,
    ⟨.polynomial 46,[327, 386, 28, 398, 63],⟨areaIndex (3,6,7),true,(174679/1000000)⟩⟩, ⟨.polynomial 20,[24, 406, 47, 414, 373],⟨areaIndex (0,3,8),true,(191433/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(191433/1000000)⟩, ⟨areaIndex (3,6,7),true,(174679/1000000)⟩, ⟨areaIndex (0,6,7),true,(77479/500000)⟩,
    ⟨areaIndex (0,3,7),true,(97039/500000)⟩, ⟨areaIndex (4,1,7),true,(128599/1000000)⟩, ⟨areaIndex (0,1,7),true,(1498/15625)⟩,
    ⟨areaIndex (0,3,1),true,(54631/250000)⟩, ⟨areaIndex (5,6,8),true,(176283/1000000)⟩, ⟨areaIndex (5,6,7),true,(101383/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(147611/1000000)⟩, ⟨areaIndex (3,5,7),true,(107711/500000)⟩, ⟨areaIndex (0,5,6),true,(39301/250000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 22,[0, 64, 418, 407, 378],⟨areaIndex (3,8,9),true,(119769/1000000)⟩⟩, ⟨.polynomial 22,[379, 39, 419, 408, 65],⟨areaIndex (0,3,8),false,(84569/250000)⟩⟩,
    ⟨.polynomial 74,[380, 39, 420, 405, 52],⟨areaIndex (5,8,9),false,(275899/1000000)⟩⟩, ⟨.polynomial 57,[371, 40, 42, 388, 2],⟨areaIndex (4,7,8),false,(503587/1000000)⟩⟩,
    ⟨.polynomial 24,[411, 390, 3, 11, 40],⟨areaIndex (5,8,9),true,(11043/62500)⟩⟩, ⟨.polynomial 70,[62, 0, 423, 46, 52],⟨areaIndex (2,8,9),true,(22723/200000)⟩⟩,
    ⟨.polynomial 25,[20, 391, 424, 64, 43],⟨areaIndex (0,7,9),true,(349673/1000000)⟩⟩, ⟨.polynomial 26,[416, 392, 6, 65, 44],⟨areaIndex (3,7,9),true,(181201/500000)⟩⟩,
    ⟨.polynomial 26,[417, 393, 7, 66, 37],⟨areaIndex (4,8,9),true,(98073/1000000)⟩⟩, ⟨.polynomial 75,[43, 395, 8, 402, 6],⟨areaIndex (3,6,9),true,(15401/100000)⟩⟩,
    ⟨.polynomial 31,[47],⟨areaIndex (4,7,9),true,(159913/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[445, 37, 36, 374, 373, 372, 371],⟨areaIndex (0,2,9),true,(2052/15625)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(2052/15625)⟩, ⟨areaIndex (4,7,9),true,(159913/500000)⟩, ⟨areaIndex (3,6,9),true,(15401/100000)⟩,
    ⟨areaIndex (4,8,9),true,(98073/1000000)⟩, ⟨areaIndex (3,7,9),true,(181201/500000)⟩, ⟨areaIndex (0,7,9),true,(349673/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(22723/200000)⟩, ⟨areaIndex (5,8,9),true,(11043/62500)⟩, ⟨areaIndex (4,7,8),false,(503587/1000000)⟩,
    ⟨areaIndex (5,8,9),false,(275899/1000000)⟩, ⟨areaIndex (0,3,8),false,(84569/250000)⟩, ⟨areaIndex (3,8,9),true,(119769/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[18, 439, 57, 375, 374, 373, 372],⟨areaIndex (0,1,9),true,(232019/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[30, 439, 57, 376, 375, 374, 373],⟨areaIndex (0,6,9),true,(96709/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[33, 29, 54, 377, 376, 375, 374],⟨areaIndex (2,6,9),true,(38847/200000)⟩⟩, ⟨.polynomial 0,[394, 441, 28],⟨areaIndex (0,1,6),false,(119429/200000)⟩⟩,
    ⟨.polynomial 1,[395, 21, 20],⟨areaIndex (0,4,7),false,(118799/200000)⟩⟩, ⟨.polynomial 58,[443, 19, 417],⟨areaIndex (0,4,7),true,(170479/500000)⟩⟩,
    ⟨.polynomial 48,[32, 436, 9],⟨areaIndex (0,4,8),true,(358111/1000000)⟩⟩, ⟨.polynomial 66,[441, 24, 415],⟨areaIndex (0,5,1),true,(17617/62500)⟩⟩,
    ⟨.polynomial 71,[31, 64, 27],⟨areaIndex (0,5,8),true,(709533/1000000)⟩⟩, ⟨.polynomial 67,[399, 439, 16],⟨areaIndex (0,5,9),false,(274389/500000)⟩⟩,
    ⟨.polynomial 49,[27, 24, 412],⟨areaIndex (0,1,6),true,(34383/100000)⟩⟩, ⟨.polynomial 33,[10, 441, 412],⟨areaIndex (0,1,8),true,(325019/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(325019/500000)⟩, ⟨areaIndex (0,1,6),true,(34383/100000)⟩, ⟨areaIndex (0,5,9),false,(274389/500000)⟩,
    ⟨areaIndex (0,5,8),true,(709533/1000000)⟩, ⟨areaIndex (0,5,1),true,(17617/62500)⟩, ⟨areaIndex (0,4,8),true,(358111/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(170479/500000)⟩, ⟨areaIndex (0,4,7),false,(118799/200000)⟩, ⟨areaIndex (0,1,6),false,(119429/200000)⟩,
    ⟨areaIndex (2,6,9),true,(38847/200000)⟩, ⟨areaIndex (0,6,9),true,(96709/500000)⟩, ⟨areaIndex (0,1,9),true,(232019/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 34,[10, 442, 410],⟨areaIndex (0,6,8),true,(189709/500000)⟩⟩, ⟨.polynomial 35,[18, 443, 410],⟨areaIndex (0,7,8),true,(535673/1000000)⟩⟩,
    ⟨.polynomial 72,[35, 66, 33],⟨areaIndex (2,5,8),true,(89697/125000)⟩⟩, ⟨.polynomial 68,[36, 12, 420],⟨areaIndex (2,5,9),true,(217423/500000)⟩⟩,
    ⟨.polynomial 36,[13, 22, 414],⟨areaIndex (2,6,8),true,(8017/20000)⟩⟩, ⟨.polynomial 37,[438, 28, 20],⟨areaIndex (3,4,8),true,(155421/500000)⟩⟩,
    ⟨.polynomial 37,[401, 439, 21],⟨areaIndex (3,8,9),false,(149927/1000000)⟩⟩, ⟨.polynomial 37,[402, 440, 30],⟨areaIndex (4,8,9),false,(128231/1000000)⟩⟩,
    ⟨.polynomial 2,[402, 440, 39],⟨areaIndex (3,6,8),false,(482869/1000000)⟩⟩, ⟨.polynomial 3,[403, 32, 28],⟨areaIndex (3,5,9),false,(91139/200000)⟩⟩,
    ⟨.polynomial 73,[442, 24, 427],⟨areaIndex (3,5,9),true,(34001/100000)⟩⟩, ⟨.polynomial 50,[441, 36, 425],⟨areaIndex (3,1,6),true,(360679/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(360679/1000000)⟩, ⟨areaIndex (3,5,9),true,(34001/100000)⟩, ⟨areaIndex (3,5,9),false,(91139/200000)⟩,
    ⟨areaIndex (3,6,8),false,(482869/1000000)⟩, ⟨areaIndex (4,8,9),false,(128231/1000000)⟩, ⟨areaIndex (3,8,9),false,(149927/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(155421/500000)⟩, ⟨areaIndex (2,6,8),true,(8017/20000)⟩, ⟨areaIndex (2,5,9),true,(217423/500000)⟩,
    ⟨areaIndex (2,5,8),true,(89697/125000)⟩, ⟨areaIndex (0,7,8),true,(535673/1000000)⟩, ⟨areaIndex (0,6,8),true,(189709/500000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 4,[52, 35, 425],⟨areaIndex (3,1,8),true,(38943/62500)⟩⟩, ⟨.polynomial 51,[27, 36, 423],⟨areaIndex (3,6,8),true,(366779/1000000)⟩⟩,
    ⟨.polynomial 38,[30, 37, 423],⟨areaIndex (3,7,8),true,(575171/1000000)⟩⟩, ⟨.polynomial 38,[407, 38, 424],⟨areaIndex (3,7,9),false,(95277/200000)⟩⟩,
    ⟨.polynomial 69,[48, 433, 427],⟨areaIndex (5,7,9),true,(287383/1000000)⟩⟩, ⟨.polynomial 5,[475, 468, 473, 64, 422],⟨areaIndex (0,2,4),true,(174179/1000000)⟩⟩,
    ⟨.polynomial 59,[476, 18, 474, 42, 423],⟨areaIndex (0,2,8),true,(155217/1000000)⟩⟩, ⟨.polynomial 7,[475, 22, 0, 23, 420],⟨areaIndex (0,2,5),true,(134077/1000000)⟩⟩,
    ⟨.polynomial 40,[50, 25, 44, 471, 421],⟨areaIndex (0,3,4),true,(128967/500000)⟩⟩, ⟨.polynomial 41,[51, 20, 45, 22, 422],⟨areaIndex (0,3,6),true,(4543/25000)⟩⟩,
    ⟨.polynomial 10,[480, 453, 58, 461, 44],⟨areaIndex (2,3,5),true,(27483/100000)⟩⟩, ⟨.polynomial 53,[481, 10, 53, 462, 45],⟨areaIndex (2,3,1),true,(115689/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(115689/500000)⟩, ⟨areaIndex (2,3,5),true,(27483/100000)⟩, ⟨areaIndex (0,3,6),true,(4543/25000)⟩,
    ⟨areaIndex (0,3,4),true,(128967/500000)⟩, ⟨areaIndex (0,2,5),true,(134077/1000000)⟩, ⟨areaIndex (0,2,8),true,(155217/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(174179/1000000)⟩, ⟨areaIndex (5,7,9),true,(287383/1000000)⟩, ⟨areaIndex (3,7,9),false,(95277/200000)⟩,
    ⟨areaIndex (3,7,8),true,(575171/1000000)⟩, ⟨areaIndex (3,6,8),true,(366779/1000000)⟩, ⟨areaIndex (3,1,8),true,(38943/62500)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 54,[482, 10, 2, 463, 46],⟨areaIndex (2,3,6),true,(30159/200000)⟩⟩, ⟨.polynomial 61,[483, 10, 52, 464, 47],⟨areaIndex (2,3,7),true,(52871/250000)⟩⟩,
    ⟨.polynomial 55,[56, 12, 50, 14, 419],⟨areaIndex (0,3,6),true,(186463/1000000)⟩⟩, ⟨.polynomial 42,[461, 50, 460, 14, 422],⟨areaIndex (3,1,9),true,(82737/200000)⟩⟩,
    ⟨.polynomial 13,[10, 65, 478, 465, 431],⟨areaIndex (2,4,6),true,(21233/200000)⟩⟩, ⟨.polynomial 14,[8, 44, 34, 462, 424],⟨areaIndex (0,4,9),true,(171849/1000000)⟩⟩,
    ⟨.polynomial 15,[481, 454, 480, 58, 37],⟨areaIndex (4,1,6),true,(128791/1000000)⟩⟩, ⟨.polynomial 16,[11, 462, 34, 8, 429],⟨areaIndex (0,3,5),true,(321377/1000000)⟩⟩,
    ⟨.polynomial 43,[0, 63, 35, 464, 426],⟨areaIndex (0,5,6),true,(40763/250000)⟩⟩, ⟨.polynomial 76,[1, 16, 479, 22, 35],⟨areaIndex (3,5,7),true,(112959/500000)⟩⟩,
    ⟨.polynomial 62,[11, 65, 31, 466, 428],⟨areaIndex (2,5,6),true,(153137/1000000)⟩⟩, ⟨.polynomial 17,[467, 54, 466, 452, 25],⟨areaIndex (5,6,8),true,(177693/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(177693/1000000)⟩, ⟨areaIndex (2,5,6),true,(153137/1000000)⟩, ⟨areaIndex (3,5,7),true,(112959/500000)⟩,
    ⟨areaIndex (0,5,6),true,(40763/250000)⟩, ⟨areaIndex (0,3,5),true,(321377/1000000)⟩, ⟨areaIndex (4,1,6),true,(128791/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(171849/1000000)⟩, ⟨areaIndex (2,4,6),true,(21233/200000)⟩, ⟨areaIndex (3,1,9),true,(82737/200000)⟩,
    ⟨areaIndex (0,3,6),true,(186463/1000000)⟩, ⟨areaIndex (2,3,7),true,(52871/250000)⟩, ⟨areaIndex (2,3,6),true,(30159/200000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 18,[492, 470, 487, 12, 435],⟨areaIndex (0,3,1),true,(22731/100000)⟩⟩, ⟨.polynomial 64,[0, 65, 488, 467, 433],⟨areaIndex (0,1,7),true,(48567/500000)⟩⟩,
    ⟨.polynomial 19,[489, 452, 0, 7, 46],⟨areaIndex (4,1,7),true,(129033/1000000)⟩⟩, ⟨.polynomial 65,[494, 24, 37, 13, 436],⟨areaIndex (0,3,7),true,(205607/1000000)⟩⟩,
    ⟨.polynomial 45,[46, 452, 38, 464, 60],⟨areaIndex (0,6,7),true,(161891/1000000)⟩⟩, ⟨.polynomial 46,[394, 453, 26, 465, 61],⟨areaIndex (3,6,7),true,(180643/1000000)⟩⟩,
    ⟨.polynomial 20,[23, 473, 45, 481, 440],⟨areaIndex (0,3,8),true,(48451/250000)⟩⟩, ⟨.polynomial 20,[65, 441, 46, 482, 474],⟨areaIndex (0,2,8),false,(170901/500000)⟩⟩,
    ⟨.polynomial 22,[1, 63, 486, 475, 446],⟨areaIndex (3,8,9),true,(24139/200000)⟩⟩, ⟨.polynomial 22,[447, 38, 487, 476, 64],⟨areaIndex (0,3,8),false,(164607/500000)⟩⟩,
    ⟨.polynomial 77,[51, 10, 45, 473, 448],⟨areaIndex (4,6,8),true,(120859/1000000)⟩⟩, ⟨.polynomial 74,[449, 39, 489, 474, 52],⟨areaIndex (5,8,9),false,(134461/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(134461/500000)⟩, ⟨areaIndex (4,6,8),true,(120859/1000000)⟩, ⟨areaIndex (0,3,8),false,(164607/500000)⟩,
    ⟨areaIndex (3,8,9),true,(24139/200000)⟩, ⟨areaIndex (0,2,8),false,(170901/500000)⟩, ⟨areaIndex (0,3,8),true,(48451/250000)⟩,
    ⟨areaIndex (3,6,7),true,(180643/1000000)⟩, ⟨areaIndex (0,6,7),true,(161891/1000000)⟩, ⟨areaIndex (0,3,7),true,(205607/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(129033/1000000)⟩, ⟨areaIndex (0,1,7),true,(48567/500000)⟩, ⟨areaIndex (0,3,1),true,(22731/100000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 57,[440, 40, 42, 457, 3],⟨areaIndex (4,7,8),false,(123167/250000)⟩⟩, ⟨.polynomial 24,[480, 459, 4, 13, 40],⟨areaIndex (5,8,9),true,(89039/500000)⟩⟩,
    ⟨.polynomial 70,[62, 0, 492, 46, 52],⟨areaIndex (2,8,9),true,(29077/250000)⟩⟩, ⟨.polynomial 25,[21, 460, 493, 64, 43],⟨areaIndex (0,7,9),true,(356589/1000000)⟩⟩,
    ⟨.polynomial 26,[485, 461, 7, 65, 44],⟨areaIndex (3,7,9),true,(184239/500000)⟩⟩, ⟨.polynomial 26,[486, 462, 8, 66, 37],⟨areaIndex (4,8,9),true,(19837/200000)⟩⟩,
    ⟨.polynomial 75,[43, 464, 9, 471, 6],⟨areaIndex (3,6,9),true,(159323/1000000)⟩⟩, ⟨.polynomial 31,[47],⟨areaIndex (4,7,9),true,(320769/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[514, 38, 37, 443, 442, 441, 440],⟨areaIndex (0,2,9),true,(33027/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[20, 508, 57, 444, 443, 442, 441],⟨areaIndex (0,1,9),true,(234939/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[31, 508, 57, 445, 444, 443, 442],⟨areaIndex (0,6,9),true,(196603/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[34, 30, 54, 446, 445, 444, 443],⟨areaIndex (2,6,9),true,(39741/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(39741/200000)⟩, ⟨areaIndex (0,6,9),true,(196603/1000000)⟩, ⟨areaIndex (0,1,9),true,(234939/500000)⟩,
    ⟨areaIndex (0,2,9),true,(33027/250000)⟩, ⟨areaIndex (4,7,9),true,(320769/1000000)⟩, ⟨areaIndex (3,6,9),true,(159323/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(19837/200000)⟩, ⟨areaIndex (3,7,9),true,(184239/500000)⟩, ⟨areaIndex (0,7,9),true,(356589/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(29077/250000)⟩, ⟨areaIndex (5,8,9),true,(89039/500000)⟩, ⟨areaIndex (4,7,8),false,(123167/250000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 0,[463, 510, 29],⟨areaIndex (0,1,6),false,(23867/40000)⟩⟩, ⟨.polynomial 1,[464, 23, 22],⟨areaIndex (0,4,7),false,(592299/1000000)⟩⟩,
    ⟨.polynomial 58,[512, 21, 486],⟨areaIndex (0,4,7),true,(347891/1000000)⟩⟩, ⟨.polynomial 48,[33, 505, 9],⟨areaIndex (0,4,8),true,(182017/500000)⟩⟩,
    ⟨.polynomial 66,[510, 26, 484],⟨areaIndex (0,5,1),true,(141567/500000)⟩⟩, ⟨.polynomial 71,[32, 64, 29],⟨areaIndex (0,5,8),true,(720163/1000000)⟩⟩,
    ⟨.polynomial 71,[468, 33, 30],⟨areaIndex (0,6,8),false,(477721/1000000)⟩⟩, ⟨.polynomial 67,[469, 509, 17],⟨areaIndex (0,5,9),false,(136847/250000)⟩⟩,
    ⟨.polynomial 49,[30, 27, 482],⟨areaIndex (0,1,6),true,(14081/40000)⟩⟩, ⟨.polynomial 33,[11, 511, 482],⟨areaIndex (0,1,8),true,(327939/500000)⟩⟩,
    ⟨.polynomial 34,[11, 512, 480],⟨areaIndex (0,6,8),true,(382603/1000000)⟩⟩, ⟨.polynomial 35,[19, 513, 480],⟨areaIndex (0,7,8),true,(542589/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(542589/1000000)⟩, ⟨areaIndex (0,6,8),true,(382603/1000000)⟩, ⟨areaIndex (0,1,8),true,(327939/500000)⟩,
    ⟨areaIndex (0,1,6),true,(14081/40000)⟩, ⟨areaIndex (0,5,9),false,(136847/250000)⟩, ⟨areaIndex (0,6,8),false,(477721/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(720163/1000000)⟩, ⟨areaIndex (0,5,1),true,(141567/500000)⟩, ⟨areaIndex (0,4,8),true,(182017/500000)⟩,
    ⟨areaIndex (0,4,7),true,(347891/1000000)⟩, ⟨areaIndex (0,4,7),false,(592299/1000000)⟩, ⟨areaIndex (0,1,6),false,(23867/40000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 72,[37, 67, 36],⟨areaIndex (2,5,8),true,(4573/6250)⟩⟩, ⟨.polynomial 68,[38, 13, 490],⟨areaIndex (2,5,9),true,(222421/500000)⟩⟩,
    ⟨.polynomial 36,[14, 23, 484],⟨areaIndex (2,6,8),true,(408013/1000000)⟩⟩, ⟨.polynomial 37,[508, 30, 21],⟨areaIndex (3,4,8),true,(3911/12500)⟩⟩,
    ⟨.polynomial 37,[471, 509, 22],⟨areaIndex (3,8,9),false,(29763/200000)⟩⟩, ⟨.polynomial 37,[472, 510, 32],⟨areaIndex (4,8,9),false,(25461/200000)⟩⟩,
    ⟨.polynomial 2,[472, 510, 42],⟨areaIndex (3,6,8),false,(481459/1000000)⟩⟩, ⟨.polynomial 3,[473, 34, 29],⟨areaIndex (3,5,9),false,(453379/1000000)⟩⟩,
    ⟨.polynomial 73,[512, 25, 497],⟨areaIndex (3,5,9),true,(345323/1000000)⟩⟩, ⟨.polynomial 50,[511, 39, 495],⟨areaIndex (3,1,6),true,(366643/1000000)⟩⟩,
    ⟨.polynomial 4,[54, 37, 495],⟨areaIndex (3,1,8),true,(31369/50000)⟩⟩, ⟨.polynomial 51,[28, 38, 493],⟨areaIndex (3,6,8),true,(186509/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(186509/500000)⟩, ⟨areaIndex (3,1,8),true,(31369/50000)⟩, ⟨areaIndex (3,1,6),true,(366643/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(345323/1000000)⟩, ⟨areaIndex (3,5,9),false,(453379/1000000)⟩, ⟨areaIndex (3,6,8),false,(481459/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(25461/200000)⟩, ⟨areaIndex (3,8,9),false,(29763/200000)⟩, ⟨areaIndex (3,4,8),true,(3911/12500)⟩,
    ⟨areaIndex (2,6,8),true,(408013/1000000)⟩, ⟨areaIndex (2,5,9),true,(222421/500000)⟩, ⟨areaIndex (2,5,8),true,(4573/6250)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 38,[31, 39, 493],⟨areaIndex (3,7,8),true,(582173/1000000)⟩⟩, ⟨.polynomial 38,[477, 40, 494],⟨areaIndex (3,7,9),false,(475459/1000000)⟩⟩,
    ⟨.polynomial 59,[544, 16, 542, 43, 491],⟨areaIndex (0,2,8),true,(39183/250000)⟩⟩, ⟨.polynomial 59,[545, 17, 543, 44, 43],⟨areaIndex (0,3,1),true,(231187/1000000)⟩⟩,
    ⟨.polynomial 7,[544, 22, 1, 23, 489],⟨areaIndex (0,2,5),true,(8503/62500)⟩⟩, ⟨.polynomial 78,[545, 18, 2, 20, 490],⟨areaIndex (0,2,6),true,(22177/200000)⟩⟩,
    ⟨.polynomial 40,[2, 26, 47, 541, 491],⟨areaIndex (0,3,4),true,(133579/500000)⟩⟩, ⟨.polynomial 41,[3, 20, 48, 22, 492],⟨areaIndex (0,3,6),true,(191427/1000000)⟩⟩,
    ⟨.polynomial 9,[550, 19, 3, 531, 492],⟨areaIndex (0,2,8),true,(78761/500000)⟩⟩, ⟨.polynomial 10,[551, 524, 61, 532, 47],⟨areaIndex (2,3,5),true,(143417/500000)⟩⟩,
    ⟨.polynomial 53,[552, 11, 6, 533, 48],⟨areaIndex (2,3,1),true,(242537/1000000)⟩⟩, ⟨.polynomial 54,[553, 11, 3, 534, 49],⟨areaIndex (2,3,6),true,(3189/20000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(3189/20000)⟩, ⟨areaIndex (2,3,1),true,(242537/1000000)⟩, ⟨areaIndex (2,3,5),true,(143417/500000)⟩,
    ⟨areaIndex (0,2,8),true,(78761/500000)⟩, ⟨areaIndex (0,3,6),true,(191427/1000000)⟩, ⟨areaIndex (0,3,4),true,(133579/500000)⟩,
    ⟨areaIndex (0,2,6),true,(22177/200000)⟩, ⟨areaIndex (0,2,5),true,(8503/62500)⟩, ⟨areaIndex (0,3,1),true,(231187/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(39183/250000)⟩, ⟨areaIndex (3,7,9),false,(475459/1000000)⟩, ⟨areaIndex (3,7,8),true,(582173/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 61,[554, 11, 56, 535, 50],⟨areaIndex (2,3,7),true,(11127/50000)⟩⟩, ⟨.polynomial 55,[9, 13, 54, 15, 490],⟨areaIndex (0,3,6),true,(196583/1000000)⟩⟩,
    ⟨.polynomial 79,[452, 13, 22, 64, 492],⟨areaIndex (3,4,7),true,(405903/1000000)⟩⟩, ⟨.polynomial 14,[8, 45, 35, 532, 494],⟨areaIndex (0,4,9),true,(44247/250000)⟩⟩,
    ⟨.polynomial 15,[551, 524, 550, 61, 38],⟨areaIndex (4,1,6),true,(32307/250000)⟩⟩, ⟨.polynomial 16,[12, 532, 35, 7, 499],⟨areaIndex (0,3,5),true,(335807/1000000)⟩⟩,
    ⟨.polynomial 43,[0, 66, 36, 534, 496],⟨areaIndex (0,5,6),true,(84189/500000)⟩⟩, ⟨.polynomial 62,[9, 67, 30, 535, 497],⟨areaIndex (2,5,6),true,(19779/125000)⟩⟩,
    ⟨.polynomial 17,[536, 54, 535, 521, 24],⟨areaIndex (5,6,8),true,(89443/500000)⟩⟩, ⟨.polynomial 18,[561, 539, 556, 10, 504],⟨areaIndex (0,3,1),true,(23513/100000)⟩⟩,
    ⟨.polynomial 64,[0, 67, 557, 536, 502],⟨areaIndex (0,1,7),true,(98281/1000000)⟩⟩, ⟨.polynomial 19,[558, 521, 0, 6, 46],⟨areaIndex (4,1,7),true,(25891/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(25891/200000)⟩, ⟨areaIndex (0,1,7),true,(98281/1000000)⟩, ⟨areaIndex (0,3,1),true,(23513/100000)⟩,
    ⟨areaIndex (5,6,8),true,(89443/500000)⟩, ⟨areaIndex (2,5,6),true,(19779/125000)⟩, ⟨areaIndex (0,5,6),true,(84189/500000)⟩,
    ⟨areaIndex (0,3,5),true,(335807/1000000)⟩, ⟨areaIndex (4,1,6),true,(32307/250000)⟩, ⟨areaIndex (0,4,9),true,(44247/250000)⟩,
    ⟨areaIndex (3,4,7),true,(405903/1000000)⟩, ⟨areaIndex (0,3,6),true,(196583/1000000)⟩, ⟨areaIndex (2,3,7),true,(11127/50000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 80,[18, 61, 558, 33, 41],⟨areaIndex (2,4,6),true,(53741/500000)⟩⟩, ⟨.polynomial 65,[564, 24, 37, 12, 506],⟨areaIndex (0,3,7),true,(215609/1000000)⟩⟩,
    ⟨.polynomial 45,[47, 522, 38, 534, 61],⟨areaIndex (0,6,7),true,(84047/500000)⟩⟩, ⟨.polynomial 46,[12, 523, 26, 535, 62],⟨areaIndex (3,6,7),true,(186517/1000000)⟩⟩,
    ⟨.polynomial 20,[19, 543, 46, 551, 510],⟨areaIndex (0,3,8),true,(49173/250000)⟩⟩, ⟨.polynomial 20,[67, 511, 47, 552, 544],⟨areaIndex (0,2,8),false,(164337/500000)⟩⟩,
    ⟨.polynomial 22,[1, 64, 556, 545, 516],⟨areaIndex (3,8,9),true,(30413/250000)⟩⟩, ⟨.polynomial 22,[517, 38, 557, 546, 65],⟨areaIndex (0,3,8),false,(160767/500000)⟩⟩,
    ⟨.polynomial 77,[52, 11, 45, 543, 518],⟨areaIndex (4,6,8),true,(61519/500000)⟩⟩, ⟨.polynomial 74,[519, 39, 559, 544, 53],⟨areaIndex (5,8,9),false,(4101/15625)⟩⟩,
    ⟨.polynomial 24,[549, 528, 3, 13, 39],⟨areaIndex (5,8,9),true,(89627/500000)⟩⟩, ⟨.polynomial 70,[62, 0, 561, 45, 51],⟨areaIndex (2,8,9),true,(118839/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(118839/1000000)⟩, ⟨areaIndex (5,8,9),true,(89627/500000)⟩, ⟨areaIndex (5,8,9),false,(4101/15625)⟩,
    ⟨areaIndex (4,6,8),true,(61519/500000)⟩, ⟨areaIndex (0,3,8),false,(160767/500000)⟩, ⟨areaIndex (3,8,9),true,(30413/250000)⟩,
    ⟨areaIndex (0,2,8),false,(164337/500000)⟩, ⟨areaIndex (0,3,8),true,(49173/250000)⟩, ⟨areaIndex (3,6,7),true,(186517/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(84047/500000)⟩, ⟨areaIndex (0,3,7),true,(215609/1000000)⟩, ⟨areaIndex (2,4,6),true,(53741/500000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 25,[20, 529, 562, 64, 42],⟨areaIndex (0,7,9),true,(2909/8000)⟩⟩, ⟨.polynomial 26,[554, 530, 6, 65, 43],⟨areaIndex (3,7,9),true,(5851/15625)⟩⟩,
    ⟨.polynomial 26,[555, 531, 7, 66, 36],⟨areaIndex (4,8,9),true,(100263/1000000)⟩⟩, ⟨.polynomial 75,[42, 533, 8, 540, 5],⟨areaIndex (3,6,9),true,(33093/200000)⟩⟩,
    ⟨.polynomial 31,[46],⟨areaIndex (4,7,9),true,(64339/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[19, 576, 55, 512, 511, 510, 509],⟨areaIndex (0,1,9),true,(19001/40000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[28, 576, 55, 513, 512, 511, 510],⟨areaIndex (0,6,9),true,(25029/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[31, 18, 52, 514, 513, 512, 511],⟨areaIndex (2,6,9),true,(101809/500000)⟩⟩,
    ⟨.polynomial 0,[531, 578, 27],⟨areaIndex (0,1,6),false,(298119/500000)⟩⟩, ⟨.polynomial 1,[532, 22, 21],⟨areaIndex (0,4,7),false,(59073/100000)⟩⟩,
    ⟨.polynomial 48,[30, 572, 7],⟨areaIndex (0,4,8),true,(370251/1000000)⟩⟩, ⟨.polynomial 66,[577, 24, 551],⟨areaIndex (0,5,1),true,(284281/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(284281/1000000)⟩, ⟨areaIndex (0,4,8),true,(370251/1000000)⟩, ⟨areaIndex (0,4,7),false,(59073/100000)⟩,
    ⟨areaIndex (0,1,6),false,(298119/500000)⟩, ⟨areaIndex (2,6,9),true,(101809/500000)⟩, ⟨areaIndex (0,6,9),true,(25029/125000)⟩,
    ⟨areaIndex (0,1,9),true,(19001/40000)⟩, ⟨areaIndex (4,7,9),true,(64339/200000)⟩, ⟨areaIndex (3,6,9),true,(33093/200000)⟩,
    ⟨areaIndex (4,8,9),true,(100263/1000000)⟩, ⟨areaIndex (3,7,9),true,(5851/15625)⟩, ⟨areaIndex (0,7,9),true,(2909/8000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 71,[29, 61, 27],⟨areaIndex (0,5,8),true,(729867/1000000)⟩⟩, ⟨.polynomial 71,[535, 30, 28],⟨areaIndex (0,6,8),false,(235601/500000)⟩⟩,
    ⟨.polynomial 67,[536, 576, 15],⟨areaIndex (0,5,9),false,(136553/250000)⟩⟩, ⟨.polynomial 81,[32, 8, 552],⟨areaIndex (0,5,9),true,(46161/100000)⟩⟩,
    ⟨.polynomial 81,[1, 33, 553],⟨areaIndex (0,6,9),false,(142417/500000)⟩⟩, ⟨.polynomial 49,[30, 26, 551],⟨areaIndex (0,1,6),true,(23/64)⟩⟩,
    ⟨.polynomial 33,[12, 580, 551],⟨areaIndex (0,1,8),true,(26441/40000)⟩⟩, ⟨.polynomial 34,[12, 581, 549],⟨areaIndex (0,6,8),true,(48279/125000)⟩⟩,
    ⟨.polynomial 35,[19, 582, 549],⟨areaIndex (0,7,8),true,(4397/8000)⟩⟩, ⟨.polynomial 72,[37, 66, 36],⟨areaIndex (2,5,8),true,(745131/1000000)⟩⟩,
    ⟨.polynomial 36,[14, 22, 552],⟨areaIndex (2,6,8),true,(415457/1000000)⟩⟩, ⟨.polynomial 37,[538, 576, 20],⟨areaIndex (3,8,9),false,(147737/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(147737/1000000)⟩, ⟨areaIndex (2,6,8),true,(415457/1000000)⟩, ⟨areaIndex (2,5,8),true,(745131/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(4397/8000)⟩, ⟨areaIndex (0,6,8),true,(48279/125000)⟩, ⟨areaIndex (0,1,8),true,(26441/40000)⟩,
    ⟨areaIndex (0,1,6),true,(23/64)⟩, ⟨areaIndex (0,6,9),false,(142417/500000)⟩, ⟨areaIndex (0,5,9),true,(46161/100000)⟩,
    ⟨areaIndex (0,5,9),false,(136553/250000)⟩, ⟨areaIndex (0,6,8),false,(235601/500000)⟩, ⟨areaIndex (0,5,8),true,(729867/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 37,[539, 577, 29],⟨areaIndex (4,8,9),false,(31587/250000)⟩⟩, ⟨.polynomial 73,[577, 21, 562],⟨areaIndex (3,5,9),true,(70293/200000)⟩⟩,
    ⟨.polynomial 50,[576, 34, 560],⟨areaIndex (3,1,6),true,(372517/1000000)⟩⟩, ⟨.polynomial 51,[23, 32, 557],⟨areaIndex (3,6,8),true,(380117/1000000)⟩⟩,
    ⟨.polynomial 38,[26, 33, 557],⟨areaIndex (3,7,8),true,(147279/250000)⟩⟩, ⟨.polynomial 38,[541, 34, 558],⟨areaIndex (3,7,9),false,(237251/500000)⟩⟩,
    ⟨.polynomial 5,[608, 601, 606, 59, 555],⟨areaIndex (0,2,4),true,(35459/200000)⟩⟩, ⟨.polynomial 59,[609, 12, 607, 38, 556],⟨areaIndex (0,2,8),true,(79107/500000)⟩⟩,
    ⟨.polynomial 59,[610, 13, 608, 39, 38],⟨areaIndex (0,3,1),true,(48539/200000)⟩⟩, ⟨.polynomial 7,[609, 20, 1, 21, 554],⟨areaIndex (0,2,5),true,(27577/200000)⟩⟩,
    ⟨.polynomial 78,[610, 14, 2, 16, 555],⟨areaIndex (0,2,6),true,(22671/200000)⟩⟩, ⟨.polynomial 40,[2, 24, 42, 606, 556],⟨areaIndex (0,3,4),true,(276569/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(276569/1000000)⟩, ⟨areaIndex (0,2,6),true,(22671/200000)⟩, ⟨areaIndex (0,2,5),true,(27577/200000)⟩,
    ⟨areaIndex (0,3,1),true,(48539/200000)⟩, ⟨areaIndex (0,2,8),true,(79107/500000)⟩, ⟨areaIndex (0,2,4),true,(35459/200000)⟩,
    ⟨areaIndex (3,7,9),false,(237251/500000)⟩, ⟨areaIndex (3,7,8),true,(147279/250000)⟩, ⟨areaIndex (3,6,8),true,(380117/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(372517/1000000)⟩, ⟨areaIndex (3,5,9),true,(70293/200000)⟩, ⟨areaIndex (4,8,9),false,(31587/250000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 41,[3, 16, 43, 18, 557],⟨areaIndex (0,3,6),true,(200891/1000000)⟩⟩, ⟨.polynomial 9,[615, 15, 3, 596, 557],⟨areaIndex (0,2,8),true,(160297/1000000)⟩⟩,
    ⟨.polynomial 10,[616, 589, 56, 597, 42],⟨areaIndex (2,3,5),true,(297859/1000000)⟩⟩, ⟨.polynomial 54,[617, 11, 2, 598, 43],⟨areaIndex (2,3,6),true,(168049/1000000)⟩⟩,
    ⟨.polynomial 61,[618, 11, 50, 599, 44],⟨areaIndex (2,3,7),true,(232757/1000000)⟩⟩, ⟨.polynomial 55,[8, 13, 48, 14, 554],⟨areaIndex (0,3,6),true,(206869/1000000)⟩⟩,
    ⟨.polynomial 14,[6, 39, 31, 595, 557],⟨areaIndex (0,4,9),true,(22787/125000)⟩⟩, ⟨.polynomial 15,[614, 587, 613, 55, 33],⟨areaIndex (4,1,6),true,(64819/500000)⟩⟩,
    ⟨.polynomial 16,[10, 595, 31, 5, 562],⟨areaIndex (0,3,5),true,(349313/1000000)⟩⟩, ⟨.polynomial 43,[0, 60, 32, 597, 559],⟨areaIndex (0,5,6),true,(86661/500000)⟩⟩,
    ⟨.polynomial 82,[0, 47, 33, 583, 31],⟨areaIndex (5,6,8),true,(181149/1000000)⟩⟩, ⟨.polynomial 62,[8, 0, 25, 599, 561],⟨areaIndex (2,5,6),true,(40967/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(40967/250000)⟩, ⟨areaIndex (5,6,8),true,(181149/1000000)⟩, ⟨areaIndex (0,5,6),true,(86661/500000)⟩,
    ⟨areaIndex (0,3,5),true,(349313/1000000)⟩, ⟨areaIndex (4,1,6),true,(64819/500000)⟩, ⟨areaIndex (0,4,9),true,(22787/125000)⟩,
    ⟨areaIndex (0,3,6),true,(206869/1000000)⟩, ⟨areaIndex (2,3,7),true,(232757/1000000)⟩, ⟨areaIndex (2,3,6),true,(168049/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(297859/1000000)⟩, ⟨areaIndex (0,2,8),true,(160297/1000000)⟩, ⟨areaIndex (0,3,6),true,(200891/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 64,[15, 60, 619, 598, 564],⟨areaIndex (0,1,7),true,(49699/500000)⟩⟩, ⟨.polynomial 19,[620, 583, 0, 5, 40],⟨areaIndex (4,1,7),true,(6493/50000)⟩⟩,
    ⟨.polynomial 80,[15, 53, 620, 27, 36],⟨areaIndex (2,4,6),true,(27899/250000)⟩⟩, ⟨.polynomial 83,[5, 581, 31, 588, 34],⟨areaIndex (5,6,8),true,(182697/1000000)⟩⟩,
    ⟨.polynomial 65,[627, 23, 31, 11, 569],⟨areaIndex (0,3,7),true,(112629/500000)⟩⟩, ⟨.polynomial 20,[15, 604, 40, 612, 571],⟨areaIndex (0,3,8),true,(199847/1000000)⟩⟩,
    ⟨.polynomial 20,[58, 572, 41, 613, 605],⟨areaIndex (0,2,8),false,(63491/200000)⟩⟩, ⟨.polynomial 22,[1, 56, 617, 606, 577],⟨areaIndex (3,8,9),true,(61313/500000)⟩⟩,
    ⟨.polynomial 22,[578, 32, 618, 607, 57],⟨areaIndex (0,3,8),false,(157251/500000)⟩⟩, ⟨.polynomial 74,[579, 32, 619, 604, 46],⟨areaIndex (5,8,9),false,(127971/500000)⟩⟩,
    ⟨.polynomial 25,[15, 587, 620, 53, 33],⟨areaIndex (0,7,9),true,(46371/125000)⟩⟩, ⟨.polynomial 84,[43, 589, 621, 596, 42],⟨areaIndex (5,8,9),true,(181083/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(181083/1000000)⟩, ⟨areaIndex (0,7,9),true,(46371/125000)⟩, ⟨areaIndex (5,8,9),false,(127971/500000)⟩,
    ⟨areaIndex (0,3,8),false,(157251/500000)⟩, ⟨areaIndex (3,8,9),true,(61313/500000)⟩, ⟨areaIndex (0,2,8),false,(63491/200000)⟩,
    ⟨areaIndex (0,3,8),true,(199847/1000000)⟩, ⟨areaIndex (0,3,7),true,(112629/500000)⟩, ⟨areaIndex (5,6,8),true,(182697/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(27899/250000)⟩, ⟨areaIndex (4,1,7),true,(6493/50000)⟩, ⟨areaIndex (0,1,7),true,(49699/500000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 26,[613, 589, 4, 55, 35],⟨areaIndex (3,7,9),true,(5948/15625)⟩⟩, ⟨.polynomial 26,[614, 590, 5, 56, 31],⟨areaIndex (4,8,9),true,(101363/1000000)⟩⟩,
    ⟨.polynomial 75,[36, 592, 6, 599, 4],⟨areaIndex (3,6,9),true,(172267/1000000)⟩⟩, ⟨.polynomial 31,[38],⟨areaIndex (4,7,9),true,(80663/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[642, 33, 26, 571, 570, 569, 568],⟨areaIndex (0,2,9),true,(134343/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[32, 636, 46, 572, 571, 570, 569],⟨areaIndex (0,1,9),true,(119967/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[24, 636, 46, 573, 572, 571, 570],⟨areaIndex (0,6,9),true,(204027/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[27, 16, 44, 574, 573, 572, 571],⟨areaIndex (2,6,9),true,(209863/1000000)⟩⟩,
    ⟨.polynomial 48,[25, 630, 6],⟨areaIndex (0,4,8),true,(376659/1000000)⟩⟩, ⟨.polynomial 66,[635, 20, 609],⟨areaIndex (0,5,1),true,(142699/500000)⟩⟩,
    ⟨.polynomial 71,[24, 50, 18],⟨areaIndex (0,5,8),true,(742251/1000000)⟩⟩, ⟨.polynomial 71,[593, 25, 19],⟨areaIndex (0,6,8),false,(462447/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,6,8),false,(462447/1000000)⟩, ⟨areaIndex (0,5,8),true,(742251/1000000)⟩, ⟨areaIndex (0,5,1),true,(142699/500000)⟩,
    ⟨areaIndex (0,4,8),true,(376659/1000000)⟩, ⟨areaIndex (2,6,9),true,(209863/1000000)⟩, ⟨areaIndex (0,6,9),true,(204027/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(119967/250000)⟩, ⟨areaIndex (0,2,9),true,(134343/1000000)⟩, ⟨areaIndex (4,7,9),true,(80663/250000)⟩,
    ⟨areaIndex (3,6,9),true,(172267/1000000)⟩, ⟨areaIndex (4,8,9),true,(101363/1000000)⟩, ⟨areaIndex (3,7,9),true,(5948/15625)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 67,[594, 634, 12],⟨areaIndex (0,5,9),false,(544383/1000000)⟩⟩, ⟨.polynomial 81,[27, 6, 610],⟨areaIndex (0,5,9),true,(470349/1000000)⟩⟩,
    ⟨.polynomial 33,[8, 636, 607],⟨areaIndex (0,1,8),true,(166467/250000)⟩⟩, ⟨.polynomial 34,[8, 637, 605],⟨areaIndex (0,6,8),true,(390027/1000000)⟩⟩,
    ⟨.polynomial 34,[4, 638, 606],⟨areaIndex (0,6,9),false,(276447/1000000)⟩⟩, ⟨.polynomial 35,[18, 639, 606],⟨areaIndex (0,7,8),true,(69621/125000)⟩⟩,
    ⟨.polynomial 72,[30, 55, 26],⟨areaIndex (2,5,8),true,(381011/500000)⟩⟩, ⟨.polynomial 68,[31, 11, 616],⟨areaIndex (2,5,9),true,(466731/1000000)⟩⟩,
    ⟨.polynomial 37,[595, 633, 18],⟨areaIndex (3,8,9),false,(146637/1000000)⟩⟩, ⟨.polynomial 37,[596, 634, 25],⟨areaIndex (4,8,9),false,(62687/500000)⟩⟩,
    ⟨.polynomial 73,[634, 19, 619],⟨areaIndex (3,5,9),true,(358267/1000000)⟩⟩, ⟨.polynomial 38,[22, 27, 612],⟨areaIndex (3,7,8),true,(298149/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(298149/500000)⟩, ⟨areaIndex (3,5,9),true,(358267/1000000)⟩, ⟨areaIndex (4,8,9),false,(62687/500000)⟩,
    ⟨areaIndex (3,8,9),false,(146637/1000000)⟩, ⟨areaIndex (2,5,9),true,(466731/1000000)⟩, ⟨areaIndex (2,5,8),true,(381011/500000)⟩,
    ⟨areaIndex (0,7,8),true,(69621/125000)⟩, ⟨areaIndex (0,6,9),false,(276447/1000000)⟩, ⟨areaIndex (0,6,8),true,(390027/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(166467/250000)⟩, ⟨areaIndex (0,5,9),true,(470349/1000000)⟩, ⟨areaIndex (0,5,9),false,(544383/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 38,[596, 28, 613],⟨areaIndex (3,7,9),false,(59191/125000)⟩⟩, ⟨.polynomial 5,[663, 656, 661, 49, 610],⟨areaIndex (0,2,4),true,(17903/100000)⟩⟩,
    ⟨.polynomial 59,[664, 11, 662, 32, 31],⟨areaIndex (0,3,1),true,(50723/200000)⟩⟩, ⟨.polynomial 7,[663, 16, 49, 17, 608],⟨areaIndex (0,2,5),true,(28047/200000)⟩⟩,
    ⟨.polynomial 9,[666, 9, 0, 647, 608],⟨areaIndex (0,2,8),true,(16379/100000)⟩⟩, ⟨.polynomial 10,[667, 640, 44, 648, 32],⟨areaIndex (2,3,5),true,(308513/1000000)⟩⟩,
    ⟨.polynomial 61,[668, 6, 37, 649, 33],⟨areaIndex (2,3,7),true,(121469/500000)⟩⟩, ⟨.polynomial 16,[3, 642, 20, 1, 609],⟨areaIndex (0,3,5),true,(364071/1000000)⟩⟩,
    ⟨.polynomial 43,[0, 40, 21, 644, 606],⟨areaIndex (0,5,6),true,(11263/62500)⟩⟩, ⟨.polynomial 64,[6, 43, 664, 643, 609],⟨areaIndex (0,1,7),true,(100969/1000000)⟩⟩,
    ⟨.polynomial 83,[1, 624, 18, 631, 17],⟨areaIndex (5,6,8),true,(191833/1000000)⟩⟩, ⟨.polynomial 65,[670, 11, 17, 4, 612],⟨areaIndex (0,3,7),true,(11759/50000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11759/50000)⟩, ⟨areaIndex (5,6,8),true,(191833/1000000)⟩, ⟨areaIndex (0,1,7),true,(100969/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(11263/62500)⟩, ⟨areaIndex (0,3,5),true,(364071/1000000)⟩, ⟨areaIndex (2,3,7),true,(121469/500000)⟩,
    ⟨areaIndex (2,3,5),true,(308513/1000000)⟩, ⟨areaIndex (0,2,8),true,(16379/100000)⟩, ⟨areaIndex (0,2,5),true,(28047/200000)⟩,
    ⟨areaIndex (0,3,1),true,(50723/200000)⟩, ⟨areaIndex (0,2,4),true,(17903/100000)⟩, ⟨areaIndex (3,7,9),false,(59191/125000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 20,[7, 647, 25, 655, 614],⟨areaIndex (0,3,8),true,(203837/1000000)⟩⟩, ⟨.polynomial 22,[0, 37, 659, 648, 619],⟨areaIndex (3,8,9),true,(24791/200000)⟩⟩,
    ⟨.polynomial 22,[620, 17, 660, 649, 38],⟨areaIndex (0,3,8),false,(153177/500000)⟩⟩, ⟨.polynomial 74,[621, 17, 661, 646, 30],⟨areaIndex (5,8,9),false,(249471/1000000)⟩⟩,
    ⟨.polynomial 85,[29, 630, 662, 5, 28],⟨areaIndex (5,8,9),true,(23481/125000)⟩⟩, ⟨.polynomial 70,[36, 0, 663, 21, 28],⟨areaIndex (2,8,9),true,(126091/1000000)⟩⟩,
    ⟨.polynomial 84,[28, 632, 664, 639, 2],⟨areaIndex (0,6,9),true,(21001/100000)⟩⟩, ⟨.polynomial 84,[29, 633, 665, 640, 26],⟨areaIndex (5,8,9),true,(189517/1000000)⟩⟩,
    ⟨.polynomial 26,[657, 633, 6, 40, 22],⟨areaIndex (3,7,9),true,(77597/200000)⟩⟩, ⟨.polynomial 26,[658, 634, 7, 41, 20],⟨areaIndex (4,8,9),true,(4109/40000)⟩⟩,
    ⟨.polynomial 75,[23, 636, 8, 643, 6],⟨areaIndex (3,6,9),true,(89883/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[685, 21, 18, 614, 613, 612, 611],⟨areaIndex (0,2,9),true,(135769/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(135769/1000000)⟩, ⟨areaIndex (3,6,9),true,(89883/500000)⟩, ⟨areaIndex (4,8,9),true,(4109/40000)⟩,
    ⟨areaIndex (3,7,9),true,(77597/200000)⟩, ⟨areaIndex (5,8,9),true,(189517/1000000)⟩, ⟨areaIndex (0,6,9),true,(21001/100000)⟩,
    ⟨areaIndex (2,8,9),true,(126091/1000000)⟩, ⟨areaIndex (5,8,9),true,(23481/125000)⟩, ⟨areaIndex (5,8,9),false,(249471/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(153177/500000)⟩, ⟨areaIndex (3,8,9),true,(24791/200000)⟩, ⟨areaIndex (0,3,8),true,(203837/1000000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 66,[674, 14, 648],⟨areaIndex (0,5,1),true,(286969/1000000)⟩⟩, ⟨.polynomial 71,[16, 33, 14],⟨areaIndex (0,5,8),true,(190517/250000)⟩⟩,
    ⟨.polynomial 71,[632, 17, 15],⟨areaIndex (0,6,8),false,(17857/40000)⟩⟩, ⟨.polynomial 71,[633, 18, 35],⟨areaIndex (5,6,8),false,(248231/1000000)⟩⟩,
    ⟨.polynomial 81,[19, 9, 649],⟨areaIndex (0,5,9),true,(241609/500000)⟩⟩, ⟨.polynomial 34,[10, 675, 643],⟨areaIndex (0,6,8),true,(39601/100000)⟩⟩,
    ⟨.polynomial 34,[3, 676, 644],⟨areaIndex (0,6,9),false,(10417/40000)⟩⟩, ⟨.polynomial 86,[633, 13, 11],⟨areaIndex (2,5,9),false,(145173/250000)⟩⟩,
    ⟨.polynomial 37,[631, 669, 10],⟨areaIndex (3,8,9),false,(5811/40000)⟩⟩, ⟨.polynomial 73,[669, 10, 654],⟨areaIndex (3,5,9),true,(182883/500000)⟩⟩,
    ⟨.polynomial 51,[11, 20, 648],⟨areaIndex (3,6,8),true,(396721/1000000)⟩⟩, ⟨.polynomial 38,[14, 21, 648],⟨areaIndex (3,7,8),true,(30247/50000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(30247/50000)⟩, ⟨areaIndex (3,6,8),true,(396721/1000000)⟩, ⟨areaIndex (3,5,9),true,(182883/500000)⟩,
    ⟨areaIndex (3,8,9),false,(5811/40000)⟩, ⟨areaIndex (2,5,9),false,(145173/250000)⟩, ⟨areaIndex (0,6,9),false,(10417/40000)⟩,
    ⟨areaIndex (0,6,8),true,(39601/100000)⟩, ⟨areaIndex (0,5,9),true,(241609/500000)⟩, ⟨areaIndex (5,6,8),false,(248231/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(17857/40000)⟩, ⟨areaIndex (0,5,8),true,(190517/250000)⟩, ⟨areaIndex (0,5,1),true,(286969/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 7,[696, 10, 31, 11, 641],⟨areaIndex (0,2,5),true,(144019/1000000)⟩⟩, ⟨.polynomial 10,[699, 672, 29, 680, 22],⟨areaIndex (2,3,5),true,(321199/1000000)⟩⟩,
    ⟨.polynomial 61,[700, 2, 26, 681, 23],⟨areaIndex (2,3,7),true,(51007/200000)⟩⟩, ⟨.polynomial 87,[0, 25, 682, 18, 635],⟨areaIndex (2,3,9),true,(98229/1000000)⟩⟩,
    ⟨.polynomial 16,[3, 675, 14, 2, 642],⟨areaIndex (0,3,5),true,(12019/31250)⟩⟩, ⟨.polynomial 43,[0, 30, 15, 677, 639],⟨areaIndex (0,5,6),true,(96159/500000)⟩⟩,
    ⟨.polynomial 83,[0, 656, 12, 663, 11],⟨areaIndex (5,6,8),true,(13131/62500)⟩⟩, ⟨.polynomial 88,[679, 657, 8, 664, 15],⟨areaIndex (3,6,9),true,(91737/500000)⟩⟩,
    ⟨.polynomial 89,[20, 10, 15, 4, 12],⟨areaIndex (0,3,9),true,(83629/500000)⟩⟩, ⟨.polynomial 90,[0, 659, 691, 1, 12],⟨areaIndex (0,6,9),true,(112263/500000)⟩⟩,
    ⟨.polynomial 84,[17, 660, 692, 667, 15],⟨areaIndex (5,8,9),true,(51443/250000)⟩⟩, ⟨.polynomial 71,[653, 5, 4],⟨areaIndex (0,6,8),false,(104013/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,6,8),false,(104013/250000)⟩, ⟨areaIndex (5,8,9),true,(51443/250000)⟩, ⟨areaIndex (0,6,9),true,(112263/500000)⟩,
    ⟨areaIndex (0,3,9),true,(83629/500000)⟩, ⟨areaIndex (3,6,9),true,(91737/500000)⟩, ⟨areaIndex (5,6,8),true,(13131/62500)⟩,
    ⟨areaIndex (0,5,6),true,(96159/500000)⟩, ⟨areaIndex (0,3,5),true,(12019/31250)⟩, ⟨areaIndex (2,3,9),true,(98229/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(51007/200000)⟩, ⟨areaIndex (2,3,5),true,(321199/1000000)⟩, ⟨areaIndex (0,2,5),true,(144019/1000000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 67,[654, 694, 1],⟨areaIndex (0,5,9),false,(259847/500000)⟩⟩, ⟨.polynomial 81,[7, 3, 670],⟨areaIndex (0,5,9),true,(127461/250000)⟩⟩,
    ⟨.polynomial 81,[1, 4, 671],⟨areaIndex (0,5,6),false,(25271/125000)⟩⟩, ⟨.polynomial 34,[5, 697, 665],⟨areaIndex (0,6,8),true,(205263/500000)⟩⟩,
    ⟨.polynomial 34,[4, 698, 666],⟨areaIndex (0,6,9),false,(57513/250000)⟩⟩, ⟨.polynomial 34,[5, 7, 667],⟨areaIndex (0,8,9),false,(49263/500000)⟩⟩,
    ⟨.polynomial 91,[3, 0, 660, 1, 2],⟨areaIndex (0,5,9),false,(20287/40000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,9),false,(20287/40000)⟩, ⟨areaIndex (0,8,9),false,(49263/500000)⟩, ⟨areaIndex (0,6,9),false,(57513/250000)⟩,
    ⟨areaIndex (0,6,8),true,(205263/500000)⟩, ⟨areaIndex (0,5,6),false,(25271/125000)⟩, ⟨areaIndex (0,5,9),true,(127461/250000)⟩,
    ⟨areaIndex (0,5,9),false,(259847/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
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
  exact false_of_endpoints (l := 5) (u := 0)
    (index := areaIndex (0,5,9)) (low := (127461/250000)) (high := (20287/40000)) hb53
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmppmmmppppp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
