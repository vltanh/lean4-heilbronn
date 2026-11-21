module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmppmmmppp

/-! Scalar-area row `rmmppmppmmmppp` of the six-contact IIRR proof. -/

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


namespace rmmppmppmmmppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,7,8),false,(453670419089/658301000000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,7,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC016 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,1,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨5,0,2,3,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,0,3,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.quad (3,8,5,1) [6, 7, 9] true)

def clause23 : Clause := [(rel23.index facts true).getD []]

def terms24 : SignedPoly := [(3,[(0,8,3)]), (5,[(0,8,4)]), (-11,[(0,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply signed_clause hs terms24 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).2
  change 11*sarea (W 0) (W 8) (W 9) ≤ max (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + max (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + max (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel25 : Relation := (.fan (0,4,5) 6)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.fan (0,5,1) 7)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.fan (0,1,6) 7)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.fan (0,6,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (0,7,8) 9)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨4,0,1,7,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨7,0,4,6,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (0,4,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (5,7,8) 6)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨0,5,6,7,8⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨0,2,3,7,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨0,3,5,6,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨7,0,4,1,6⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (4,1,7) 6)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (3,4,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.fan (3,4,1) 7)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.fan (2,4,1) 7)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.fan (3,4,5) 6)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨8,0,4,5,7⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨0,3,1,7,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨7,0,3,4,1⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,0,6,7,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (0,5,8) 9)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨0,4,1,7,8⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨3,0,2,7,8⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨7,2,3,4,1⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨7,0,2,3,4⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨0,4,5,1,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,5,1) [6, 7, 9] true (by decide +kernel),
    clause24_holds p hs,
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 53, 33],⟨areaIndex (0,4,7),false,(223233/500000)⟩⟩, ⟨.polynomial 0,[18, 58, 54],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 1,[9, 40, 27],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 2,[69, 57, 68, 63, 23],⟨areaIndex (0,2,8),true,(3713/31250)⟩⟩,
    ⟨.polynomial 2,[70, 58, 69, 64, 25],⟨areaIndex (0,3,5),true,(124191/1000000)⟩⟩, ⟨.polynomial 3,[69, 59, 1, 61, 19],⟨areaIndex (0,2,5),true,(119359/1000000)⟩⟩,
    ⟨.polynomial 4,[65, 59, 64, 61, 22],⟨areaIndex (0,4,7),true,(179479/1000000)⟩⟩, ⟨.polynomial 5,[73, 53, 71, 56, 29],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 6,[74, 53, 2, 56, 21],⟨areaIndex (0,2,8),true,(36913/250000)⟩⟩, ⟨.polynomial 7,[75, 50, 4, 57, 27],⟨areaIndex (2,3,5),true,(137987/1000000)⟩⟩,
    ⟨.polynomial 8,[2, 53, 57, 54, 7],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩, ⟨.polynomial 9,[69, 43, 4, 45, 9],⟨areaIndex (0,4,6),true,(128439/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(128439/1000000)⟩, ⟨areaIndex (2,3,4),true,(12151/100000)⟩, ⟨areaIndex (2,3,5),true,(137987/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(36913/250000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,4,7),true,(179479/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(119359/1000000)⟩, ⟨areaIndex (0,3,5),true,(124191/1000000)⟩, ⟨areaIndex (0,2,8),true,(3713/31250)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,4,7),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[6, 53, 66, 2, 23],⟨areaIndex (0,3,5),true,(199261/1000000)⟩⟩, ⟨.polynomial 11,[0, 42, 67, 55, 21],⟨areaIndex (0,5,6),true,(110447/1000000)⟩⟩,
    ⟨.polynomial 12,[78, 58, 72, 6, 26],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 13,[0, 48, 73, 55, 25],⟨areaIndex (0,1,7),true,(107643/1000000)⟩⟩,
    ⟨.polynomial 14,[71, 49, 0, 52, 15],⟨areaIndex (5,1,7),true,(125383/1000000)⟩⟩, ⟨.polynomial 15,[8, 58, 71, 65, 28],⟨areaIndex (0,3,8),true,(37267/200000)⟩⟩,
    ⟨.polynomial 16,[0, 46, 69, 59, 33],⟨areaIndex (3,7,8),true,(30009/100000)⟩⟩, ⟨.polynomial 17,[1, 46, 69, 60, 34],⟨areaIndex (3,8,9),true,(10003/100000)⟩⟩,
    ⟨.polynomial 18,[2, 44, 70, 59, 25],⟨areaIndex (0,6,8),true,(279201/1000000)⟩⟩, ⟨.polynomial 19,[3, 44, 71, 2, 26],⟨areaIndex (0,7,8),true,(58371/200000)⟩⟩,
    ⟨.polynomial 20,[63, 45, 2, 50, 28],⟨areaIndex (5,8,9),true,(2683/20000)⟩⟩, ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (5,8,9),true,(2683/20000)⟩, ⟨areaIndex (0,7,8),true,(58371/200000)⟩,
    ⟨areaIndex (0,6,8),true,(279201/1000000)⟩, ⟨areaIndex (3,8,9),true,(10003/100000)⟩, ⟨areaIndex (3,7,8),true,(30009/100000)⟩,
    ⟨areaIndex (0,3,8),true,(37267/200000)⟩, ⟨areaIndex (5,1,7),true,(125383/1000000)⟩, ⟨areaIndex (0,1,7),true,(107643/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(141137/1000000)⟩, ⟨areaIndex (0,5,6),true,(110447/1000000)⟩, ⟨areaIndex (0,3,5),true,(199261/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[31],⟨areaIndex (4,1,8),true,(221841/1000000)⟩⟩, ⟨.polynomial 23,[29],⟨areaIndex (3,1,8),true,(107783/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[88, 14, 5, 29, 28, 27, 26],⟨areaIndex (0,6,9),true,(153447/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[88, 20, 5, 30, 29, 28, 27],⟨areaIndex (0,7,9),true,(85409/500000)⟩⟩,
    ⟨.polynomial 24,[10, 78],⟨areaIndex (0,4,8),true,(316401/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[73, 3, 32, 31, 30, 29],⟨areaIndex (3,1,9),true,(153427/500000)⟩⟩,
    ⟨.polynomial 25,[18, 16, 67],⟨areaIndex (0,4,5),true,(165943/500000)⟩⟩, ⟨.polynomial 0,[48, 15, 64],⟨areaIndex (0,4,7),false,(431823/1000000)⟩⟩,
    ⟨.polynomial 0,[49, 25, 16],⟨areaIndex (4,1,7),false,(33209/62500)⟩⟩, ⟨.polynomial 26,[88, 17, 16],⟨areaIndex (0,5,1),true,(163013/500000)⟩⟩,
    ⟨.polynomial 27,[18, 86, 60],⟨areaIndex (0,1,6),true,(293643/1000000)⟩⟩, ⟨.polynomial 28,[8, 85, 59],⟨areaIndex (0,6,8),true,(339447/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(339447/1000000)⟩, ⟨areaIndex (0,1,6),true,(293643/1000000)⟩, ⟨areaIndex (0,5,1),true,(163013/500000)⟩,
    ⟨areaIndex (4,1,7),false,(33209/62500)⟩, ⟨areaIndex (0,4,7),false,(431823/1000000)⟩, ⟨areaIndex (0,4,5),true,(165943/500000)⟩,
    ⟨areaIndex (3,1,9),true,(153427/500000)⟩, ⟨areaIndex (0,4,8),true,(316401/1000000)⟩, ⟨areaIndex (0,7,9),true,(85409/500000)⟩,
    ⟨areaIndex (0,6,9),true,(153447/1000000)⟩, ⟨areaIndex (3,1,8),true,(107783/250000)⟩, ⟨areaIndex (4,1,8),true,(221841/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 29,[8, 86, 59],⟨areaIndex (0,7,8),true,(178409/500000)⟩⟩, ⟨.polynomial 1,[7, 17, 62],⟨areaIndex (3,1,8),true,(124971/250000)⟩⟩,
    ⟨.polynomial 3,[102, 92, 29, 4, 52],⟨areaIndex (0,2,5),true,(17209/125000)⟩⟩, ⟨.polynomial 30,[24, 10, 21, 97, 53],⟨areaIndex (0,3,4),true,(212559/1000000)⟩⟩,
    ⟨.polynomial 31,[25, 4, 22, 5, 54],⟨areaIndex (0,3,6),true,(62693/500000)⟩⟩, ⟨.polynomial 4,[10, 25, 99, 96, 57],⟨areaIndex (0,4,7),true,(198873/1000000)⟩⟩,
    ⟨.polynomial 5,[108, 88, 106, 31, 64],⟨areaIndex (2,3,1),true,(56167/500000)⟩⟩, ⟨.polynomial 6,[109, 88, 4, 91, 56],⟨areaIndex (0,2,8),true,(2359/15625)⟩⟩,
    ⟨.polynomial 7,[110, 85, 31, 92, 62],⟨areaIndex (2,3,5),true,(150647/1000000)⟩⟩, ⟨.polynomial 32,[89, 25, 88, 7, 54],⟨areaIndex (3,1,9),true,(42489/125000)⟩⟩,
    ⟨.polynomial 33,[6, 77, 17, 89, 55],⟨areaIndex (0,4,9),true,(144261/1000000)⟩⟩, ⟨.polynomial 9,[105, 79, 5, 81, 14],⟨areaIndex (0,4,6),true,(156277/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(156277/1000000)⟩, ⟨areaIndex (0,4,9),true,(144261/1000000)⟩, ⟨areaIndex (3,1,9),true,(42489/125000)⟩,
    ⟨areaIndex (2,3,5),true,(150647/1000000)⟩, ⟨areaIndex (0,2,8),true,(2359/15625)⟩, ⟨areaIndex (2,3,1),true,(56167/500000)⟩,
    ⟨areaIndex (0,4,7),true,(198873/1000000)⟩, ⟨areaIndex (0,3,6),true,(62693/500000)⟩, ⟨areaIndex (0,3,4),true,(212559/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(17209/125000)⟩, ⟨areaIndex (3,1,8),true,(124971/250000)⟩, ⟨areaIndex (0,7,8),true,(178409/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 34,[6, 23, 19, 81, 65],⟨areaIndex (4,7,8),true,(80879/500000)⟩⟩, ⟨.polynomial 10,[10, 90, 103, 4, 60],⟨areaIndex (0,3,5),true,(223243/1000000)⟩⟩,
    ⟨.polynomial 11,[0, 79, 104, 92, 58],⟨areaIndex (0,5,6),true,(28353/250000)⟩⟩, ⟨.polynomial 12,[115, 95, 109, 8, 63],⟨areaIndex (0,3,1),true,(143889/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 85, 110, 92, 62],⟨areaIndex (0,1,7),true,(54219/500000)⟩⟩, ⟨.polynomial 14,[108, 86, 0, 89, 21],⟨areaIndex (5,1,7),true,(32537/250000)⟩⟩,
    ⟨.polynomial 35,[106, 5, 17, 86, 22],⟨areaIndex (6,7,8),true,(111683/1000000)⟩⟩, ⟨.polynomial 15,[11, 96, 109, 103, 66],⟨areaIndex (0,3,8),true,(188909/1000000)⟩⟩,
    ⟨.polynomial 17,[0, 33, 106, 97, 71],⟨areaIndex (3,8,9),true,(5491/50000)⟩⟩, ⟨.polynomial 17,[72, 62, 107, 98, 34],⟨areaIndex (0,3,8),false,(464557/1000000)⟩⟩,
    ⟨.polynomial 20,[99, 81, 1, 86, 64],⟨areaIndex (5,8,9),true,(69057/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[18, 11, 23, 62, 61, 60, 59],⟨areaIndex (0,6,9),true,(192191/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(192191/1000000)⟩, ⟨areaIndex (5,8,9),true,(69057/500000)⟩, ⟨areaIndex (0,3,8),false,(464557/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(5491/50000)⟩, ⟨areaIndex (0,3,8),true,(188909/1000000)⟩, ⟨areaIndex (6,7,8),true,(111683/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(32537/250000)⟩, ⟨areaIndex (0,1,7),true,(54219/500000)⟩, ⟨areaIndex (0,3,1),true,(143889/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(28353/250000)⟩, ⟨areaIndex (0,3,5),true,(223243/1000000)⟩, ⟨areaIndex (4,7,8),true,(80879/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[121, 18, 23, 63, 62, 61, 60],⟨areaIndex (0,7,9),true,(6057/31250)⟩⟩, ⟨.polynomial 25,[13, 10, 98],⟨areaIndex (0,4,5),true,(362689/1000000)⟩⟩,
    ⟨.polynomial 0,[79, 9, 95],⟨areaIndex (0,4,7),false,(107757/250000)⟩⟩, ⟨.polynomial 0,[80, 21, 10],⟨areaIndex (4,1,7),false,(102231/200000)⟩⟩,
    ⟨.polynomial 36,[17, 114, 95],⟨areaIndex (0,4,8),true,(330261/1000000)⟩⟩, ⟨.polynomial 26,[120, 12, 11],⟨areaIndex (0,5,1),true,(165793/500000)⟩⟩,
    ⟨.polynomial 27,[13, 118, 92],⟨areaIndex (0,1,6),true,(147219/500000)⟩⟩, ⟨.polynomial 28,[7, 117, 91],⟨areaIndex (0,6,8),true,(378191/1000000)⟩⟩,
    ⟨.polynomial 29,[7, 118, 91],⟨areaIndex (0,7,8),true,(23739/62500)⟩⟩, ⟨.polynomial 1,[23, 12, 94],⟨areaIndex (3,1,8),true,(135683/250000)⟩⟩,
    ⟨.polynomial 37,[100, 99, 15],⟨areaIndex (5,7,8),true,(297683/1000000)⟩⟩, ⟨.polynomial 3,[135, 125, 27, 5, 85],⟨areaIndex (0,2,5),true,(70011/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(70011/500000)⟩, ⟨areaIndex (5,7,8),true,(297683/1000000)⟩, ⟨areaIndex (3,1,8),true,(135683/250000)⟩,
    ⟨areaIndex (0,7,8),true,(23739/62500)⟩, ⟨areaIndex (0,6,8),true,(378191/1000000)⟩, ⟨areaIndex (0,1,6),true,(147219/500000)⟩,
    ⟨areaIndex (0,5,1),true,(165793/500000)⟩, ⟨areaIndex (0,4,8),true,(330261/1000000)⟩, ⟨areaIndex (4,1,7),false,(102231/200000)⟩,
    ⟨areaIndex (0,4,7),false,(107757/250000)⟩, ⟨areaIndex (0,4,5),true,(362689/1000000)⟩, ⟨areaIndex (0,7,9),true,(6057/31250)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 30,[20, 7, 16, 130, 86],⟨areaIndex (0,3,4),true,(109121/500000)⟩⟩, ⟨.polynomial 31,[21, 5, 17, 6, 87],⟨areaIndex (0,3,6),true,(67223/500000)⟩⟩,
    ⟨.polynomial 4,[12, 21, 132, 129, 90],⟨areaIndex (0,4,7),true,(103011/500000)⟩⟩, ⟨.polynomial 38,[24, 6, 130, 7, 90],⟨areaIndex (0,6,7),true,(95603/1000000)⟩⟩,
    ⟨.polynomial 6,[142, 121, 4, 124, 89],⟨areaIndex (0,2,8),true,(151403/1000000)⟩⟩, ⟨.polynomial 7,[143, 118, 27, 125, 19],⟨areaIndex (2,3,5),true,(183623/1000000)⟩⟩,
    ⟨.polynomial 39,[144, 8, 26, 126, 20],⟨areaIndex (2,3,1),true,(27491/200000)⟩⟩, ⟨.polynomial 32,[123, 22, 122, 9, 88],⟨areaIndex (3,1,9),true,(185761/500000)⟩⟩,
    ⟨.polynomial 33,[7, 111, 15, 123, 89],⟨areaIndex (0,4,9),true,(149591/1000000)⟩⟩, ⟨.polynomial 9,[139, 113, 6, 115, 17],⟨areaIndex (0,4,6),true,(131/800)⟩⟩,
    ⟨.polynomial 34,[7, 57, 17, 115, 99],⟨areaIndex (4,7,8),true,(168421/1000000)⟩⟩, ⟨.polynomial 10,[11, 124, 137, 5, 94],⟨areaIndex (0,3,5),true,(62649/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(62649/250000)⟩, ⟨areaIndex (4,7,8),true,(168421/1000000)⟩, ⟨areaIndex (0,4,6),true,(131/800)⟩,
    ⟨areaIndex (0,4,9),true,(149591/1000000)⟩, ⟨areaIndex (3,1,9),true,(185761/500000)⟩, ⟨areaIndex (2,3,1),true,(27491/200000)⟩,
    ⟨areaIndex (2,3,5),true,(183623/1000000)⟩, ⟨areaIndex (0,2,8),true,(151403/1000000)⟩, ⟨areaIndex (0,6,7),true,(95603/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(103011/500000)⟩, ⟨areaIndex (0,3,6),true,(67223/500000)⟩, ⟨areaIndex (0,3,4),true,(109121/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 11,[0, 113, 138, 126, 92],⟨areaIndex (0,5,6),true,(58397/500000)⟩⟩, ⟨.polynomial 12,[149, 129, 143, 6, 97],⟨areaIndex (0,3,1),true,(161493/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 119, 144, 126, 96],⟨areaIndex (0,1,7),true,(56763/500000)⟩⟩, ⟨.polynomial 14,[142, 120, 0, 123, 24],⟨areaIndex (5,1,7),true,(66841/500000)⟩⟩,
    ⟨.polynomial 35,[12, 5, 19, 120, 25],⟨areaIndex (6,7,8),true,(29827/250000)⟩⟩, ⟨.polynomial 15,[12, 130, 143, 137, 100],⟨areaIndex (0,3,8),true,(189239/1000000)⟩⟩,
    ⟨.polynomial 15,[32, 101, 144, 138, 131],⟨areaIndex (0,2,8),false,(20279/40000)⟩⟩, ⟨.polynomial 17,[1, 32, 141, 132, 106],⟨areaIndex (3,8,9),true,(11079/100000)⟩⟩,
    ⟨.polynomial 17,[107, 97, 142, 133, 33],⟨areaIndex (0,3,8),false,(451223/1000000)⟩⟩, ⟨.polynomial 20,[134, 116, 1, 22, 99],⟨areaIndex (5,8,9),true,(14151/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[20, 12, 26, 97, 96, 95, 94],⟨areaIndex (0,6,9),true,(208913/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[156, 20, 26, 98, 97, 96, 95],⟨areaIndex (0,7,9),true,(3157/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3157/15625)⟩, ⟨areaIndex (0,6,9),true,(208913/1000000)⟩, ⟨areaIndex (5,8,9),true,(14151/100000)⟩,
    ⟨areaIndex (0,3,8),false,(451223/1000000)⟩, ⟨areaIndex (3,8,9),true,(11079/100000)⟩, ⟨areaIndex (0,2,8),false,(20279/40000)⟩,
    ⟨areaIndex (0,3,8),true,(189239/1000000)⟩, ⟨areaIndex (6,7,8),true,(29827/250000)⟩, ⟨areaIndex (5,1,7),true,(66841/500000)⟩,
    ⟨areaIndex (0,1,7),true,(56763/500000)⟩, ⟨areaIndex (0,3,1),true,(161493/1000000)⟩, ⟨areaIndex (0,5,6),true,(58397/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 25,[14, 11, 133],⟨areaIndex (0,4,5),true,(46693/125000)⟩⟩, ⟨.polynomial 0,[114, 10, 130],⟨areaIndex (0,4,7),false,(21297/50000)⟩⟩,
    ⟨.polynomial 0,[115, 23, 11],⟨areaIndex (4,1,7),false,(249459/500000)⟩⟩, ⟨.polynomial 36,[18, 149, 130],⟨areaIndex (0,4,8),true,(335591/1000000)⟩⟩,
    ⟨.polynomial 26,[155, 13, 12],⟨areaIndex (0,5,1),true,(21263/62500)⟩⟩, ⟨.polynomial 28,[6, 151, 125],⟨areaIndex (0,6,8),true,(394913/1000000)⟩⟩,
    ⟨.polynomial 29,[6, 152, 125],⟨areaIndex (0,7,8),true,(24253/62500)⟩⟩, ⟨.polynomial 1,[23, 11, 128],⟨areaIndex (3,1,8),true,(35957/62500)⟩⟩,
    ⟨.polynomial 37,[134, 133, 15],⟨areaIndex (5,7,8),true,(76327/250000)⟩⟩, ⟨.polynomial 40,[171, 2, 168, 15, 14],⟨areaIndex (0,3,7),true,(52949/500000)⟩⟩,
    ⟨.polynomial 3,[170, 160, 29, 5, 120],⟨areaIndex (0,2,5),true,(14179/100000)⟩⟩, ⟨.polynomial 30,[21, 7, 17, 165, 121],⟨areaIndex (0,3,4),true,(226677/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(226677/1000000)⟩, ⟨areaIndex (0,2,5),true,(14179/100000)⟩, ⟨areaIndex (0,3,7),true,(52949/500000)⟩,
    ⟨areaIndex (5,7,8),true,(76327/250000)⟩, ⟨areaIndex (3,1,8),true,(35957/62500)⟩, ⟨areaIndex (0,7,8),true,(24253/62500)⟩,
    ⟨areaIndex (0,6,8),true,(394913/1000000)⟩, ⟨areaIndex (0,5,1),true,(21263/62500)⟩, ⟨areaIndex (0,4,8),true,(335591/1000000)⟩,
    ⟨areaIndex (4,1,7),false,(249459/500000)⟩, ⟨areaIndex (0,4,7),false,(21297/50000)⟩, ⟨areaIndex (0,4,5),true,(46693/125000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 41,[24, 6, 18, 23, 123],⟨areaIndex (0,3,6),true,(147917/1000000)⟩⟩, ⟨.polynomial 42,[12, 6, 9, 164, 124],⟨areaIndex (0,4,7),true,(43047/200000)⟩⟩,
    ⟨.polynomial 38,[25, 7, 165, 8, 125],⟨areaIndex (0,6,7),true,(50123/500000)⟩⟩, ⟨.polynomial 6,[177, 156, 4, 159, 124],⟨areaIndex (0,2,8),true,(37931/250000)⟩⟩,
    ⟨.polynomial 7,[178, 153, 28, 160, 19],⟨areaIndex (2,3,5),true,(194687/1000000)⟩⟩, ⟨.polynomial 39,[179, 9, 27, 161, 20],⟨areaIndex (2,3,1),true,(7593/50000)⟩⟩,
    ⟨.polynomial 32,[158, 22, 157, 10, 123],⟨areaIndex (3,1,9),true,(191191/500000)⟩⟩, ⟨.polynomial 33,[7, 146, 15, 158, 124],⟨areaIndex (0,4,9),true,(30669/200000)⟩⟩,
    ⟨.polynomial 9,[174, 148, 6, 150, 17],⟨areaIndex (0,4,6),true,(42371/250000)⟩⟩, ⟨.polynomial 34,[7, 92, 17, 150, 134],⟨areaIndex (4,7,8),true,(34547/200000)⟩⟩,
    ⟨.polynomial 10,[11, 159, 172, 5, 129],⟨areaIndex (0,3,5),true,(65133/250000)⟩⟩, ⟨.polynomial 11,[0, 148, 173, 161, 127],⟨areaIndex (0,5,6),true,(118023/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(118023/1000000)⟩, ⟨areaIndex (0,3,5),true,(65133/250000)⟩, ⟨areaIndex (4,7,8),true,(34547/200000)⟩,
    ⟨areaIndex (0,4,6),true,(42371/250000)⟩, ⟨areaIndex (0,4,9),true,(30669/200000)⟩, ⟨areaIndex (3,1,9),true,(191191/500000)⟩,
    ⟨areaIndex (2,3,1),true,(7593/50000)⟩, ⟨areaIndex (2,3,5),true,(194687/1000000)⟩, ⟨areaIndex (0,2,8),true,(37931/250000)⟩,
    ⟨areaIndex (0,6,7),true,(50123/500000)⟩, ⟨areaIndex (0,4,7),true,(43047/200000)⟩, ⟨areaIndex (0,3,6),true,(147917/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 12,[184, 164, 178, 6, 132],⟨areaIndex (0,3,1),true,(171587/1000000)⟩⟩, ⟨.polynomial 13,[0, 154, 179, 161, 131],⟨areaIndex (0,1,7),true,(116443/1000000)⟩⟩,
    ⟨.polynomial 14,[177, 155, 0, 158, 24],⟨areaIndex (5,1,7),true,(137189/1000000)⟩⟩, ⟨.polynomial 35,[12, 5, 20, 155, 25],⟨areaIndex (6,7,8),true,(6269/50000)⟩⟩,
    ⟨.polynomial 15,[12, 165, 178, 172, 135],⟨areaIndex (0,3,8),true,(11843/62500)⟩⟩, ⟨.polynomial 15,[32, 136, 179, 173, 166],⟨areaIndex (0,2,8),false,(244877/500000)⟩⟩,
    ⟨.polynomial 17,[1, 32, 176, 167, 141],⟨areaIndex (3,8,9),true,(111619/1000000)⟩⟩, ⟨.polynomial 17,[142, 132, 177, 168, 33],⟨areaIndex (0,3,8),false,(88079/200000)⟩⟩,
    ⟨.polynomial 20,[169, 151, 1, 23, 134],⟨areaIndex (5,8,9),true,(143103/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[20, 12, 27, 132, 131, 130, 129],⟨areaIndex (0,6,9),true,(221161/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[24, 20, 27, 133, 132, 131, 130],⟨areaIndex (0,7,9),true,(212667/1000000)⟩⟩, ⟨.polynomial 25,[14, 11, 168],⟨areaIndex (0,4,5),true,(380507/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(380507/1000000)⟩, ⟨areaIndex (0,7,9),true,(212667/1000000)⟩, ⟨areaIndex (0,6,9),true,(221161/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(143103/1000000)⟩, ⟨areaIndex (0,3,8),false,(88079/200000)⟩, ⟨areaIndex (3,8,9),true,(111619/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(244877/500000)⟩, ⟨areaIndex (0,3,8),true,(11843/62500)⟩, ⟨areaIndex (6,7,8),true,(6269/50000)⟩,
    ⟨areaIndex (5,1,7),true,(137189/1000000)⟩, ⟨areaIndex (0,1,7),true,(116443/1000000)⟩, ⟨areaIndex (0,3,1),true,(171587/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 0,[149, 10, 165],⟨areaIndex (0,4,7),false,(423023/1000000)⟩⟩, ⟨.polynomial 0,[150, 23, 11],⟨areaIndex (4,1,7),false,(121697/250000)⟩⟩,
    ⟨.polynomial 36,[18, 184, 165],⟨areaIndex (0,4,8),true,(67869/200000)⟩⟩, ⟨.polynomial 26,[190, 13, 12],⟨areaIndex (0,5,1),true,(43329/125000)⟩⟩,
    ⟨.polynomial 27,[14, 25, 162],⟨areaIndex (0,1,6),true,(309689/1000000)⟩⟩, ⟨.polynomial 28,[7, 187, 161],⟨areaIndex (0,6,8),true,(407161/1000000)⟩⟩,
    ⟨.polynomial 29,[7, 188, 161],⟨areaIndex (0,7,8),true,(398667/1000000)⟩⟩, ⟨.polynomial 1,[24, 12, 164],⟨areaIndex (3,1,8),true,(587001/1000000)⟩⟩,
    ⟨.polynomial 37,[170, 169, 16],⟨areaIndex (5,7,8),true,(15569/50000)⟩⟩, ⟨.polynomial 40,[207, 2, 204, 16, 15],⟨areaIndex (0,3,7),true,(22337/200000)⟩⟩,
    ⟨.polynomial 3,[206, 196, 30, 6, 156],⟨areaIndex (0,2,5),true,(71557/500000)⟩⟩, ⟨.polynomial 30,[22, 8, 18, 201, 157],⟨areaIndex (0,3,4),true,(115907/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(115907/500000)⟩, ⟨areaIndex (0,2,5),true,(71557/500000)⟩, ⟨areaIndex (0,3,7),true,(22337/200000)⟩,
    ⟨areaIndex (5,7,8),true,(15569/50000)⟩, ⟨areaIndex (3,1,8),true,(587001/1000000)⟩, ⟨areaIndex (0,7,8),true,(398667/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(407161/1000000)⟩, ⟨areaIndex (0,1,6),true,(309689/1000000)⟩, ⟨areaIndex (0,5,1),true,(43329/125000)⟩,
    ⟨areaIndex (0,4,8),true,(67869/200000)⟩, ⟨areaIndex (4,1,7),false,(121697/250000)⟩, ⟨areaIndex (0,4,7),false,(423023/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 31,[23, 6, 19, 7, 158],⟨areaIndex (0,3,6),true,(157057/1000000)⟩⟩, ⟨.polynomial 42,[13, 6, 10, 200, 160],⟨areaIndex (0,4,7),true,(2239/10000)⟩⟩,
    ⟨.polynomial 38,[26, 7, 201, 8, 161],⟨areaIndex (0,6,7),true,(12969/125000)⟩⟩, ⟨.polynomial 6,[213, 192, 4, 195, 160],⟨areaIndex (0,2,8),true,(37991/250000)⟩⟩,
    ⟨.polynomial 7,[214, 189, 29, 196, 20],⟨areaIndex (2,3,5),true,(50393/250000)⟩⟩, ⟨.polynomial 39,[215, 9, 28, 197, 21],⟨areaIndex (2,3,1),true,(80097/500000)⟩⟩,
    ⟨.polynomial 32,[194, 23, 193, 10, 159],⟨areaIndex (3,1,9),true,(387257/1000000)⟩⟩, ⟨.polynomial 33,[7, 182, 16, 194, 160],⟨areaIndex (0,4,9),true,(15577/100000)⟩⟩,
    ⟨.polynomial 9,[210, 184, 6, 186, 18],⟨areaIndex (0,4,6),true,(175363/1000000)⟩⟩, ⟨.polynomial 34,[7, 128, 18, 186, 170],⟨areaIndex (4,7,8),true,(176363/1000000)⟩⟩,
    ⟨.polynomial 10,[11, 195, 208, 5, 165],⟨areaIndex (0,3,5),true,(33361/125000)⟩⟩, ⟨.polynomial 11,[0, 184, 209, 197, 163],⟨areaIndex (0,5,6),true,(118809/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(118809/1000000)⟩, ⟨areaIndex (0,3,5),true,(33361/125000)⟩, ⟨areaIndex (4,7,8),true,(176363/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(175363/1000000)⟩, ⟨areaIndex (0,4,9),true,(15577/100000)⟩, ⟨areaIndex (3,1,9),true,(387257/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(80097/500000)⟩, ⟨areaIndex (2,3,5),true,(50393/250000)⟩, ⟨areaIndex (0,2,8),true,(37991/250000)⟩,
    ⟨areaIndex (0,6,7),true,(12969/125000)⟩, ⟨areaIndex (0,4,7),true,(2239/10000)⟩, ⟨areaIndex (0,3,6),true,(157057/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 12,[220, 200, 214, 6, 168],⟨areaIndex (0,3,1),true,(177427/1000000)⟩⟩, ⟨.polynomial 13,[0, 190, 215, 197, 167],⟨areaIndex (0,1,7),true,(11813/100000)⟩⟩,
    ⟨.polynomial 14,[213, 191, 0, 194, 25],⟨areaIndex (5,1,7),true,(8703/62500)⟩⟩, ⟨.polynomial 43,[1, 191, 12, 192, 26],⟨areaIndex (1,6,7),true,(47199/500000)⟩⟩,
    ⟨.polynomial 35,[13, 6, 21, 192, 27],⟨areaIndex (6,7,8),true,(1309/10000)⟩⟩, ⟨.polynomial 15,[13, 202, 215, 209, 172],⟨areaIndex (0,3,8),true,(94837/500000)⟩⟩,
    ⟨.polynomial 15,[34, 173, 216, 210, 203],⟨areaIndex (0,2,8),false,(47577/100000)⟩⟩, ⟨.polynomial 17,[1, 34, 213, 204, 178],⟨areaIndex (3,8,9),true,(5601/50000)⟩⟩,
    ⟨.polynomial 17,[179, 169, 214, 205, 35],⟨areaIndex (0,3,8),false,(108873/250000)⟩⟩, ⟨.polynomial 20,[206, 188, 1, 24, 171],⟨areaIndex (5,8,9),true,(144267/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 13, 28, 169, 168, 167, 166],⟨areaIndex (0,6,9),true,(230259/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 21, 28, 170, 169, 168, 167],⟨areaIndex (0,7,9),true,(55139/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(55139/250000)⟩, ⟨areaIndex (0,6,9),true,(230259/1000000)⟩, ⟨areaIndex (5,8,9),true,(144267/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(108873/250000)⟩, ⟨areaIndex (3,8,9),true,(5601/50000)⟩, ⟨areaIndex (0,2,8),false,(47577/100000)⟩,
    ⟨areaIndex (0,3,8),true,(94837/500000)⟩, ⟨areaIndex (6,7,8),true,(1309/10000)⟩, ⟨areaIndex (1,6,7),true,(47199/500000)⟩,
    ⟨areaIndex (5,1,7),true,(8703/62500)⟩, ⟨areaIndex (0,1,7),true,(11813/100000)⟩, ⟨areaIndex (0,3,1),true,(177427/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 25,[15, 12, 205],⟨areaIndex (0,4,5),true,(96793/250000)⟩⟩, ⟨.polynomial 0,[186, 11, 202],⟨areaIndex (0,4,7),false,(52667/125000)⟩⟩,
    ⟨.polynomial 0,[187, 24, 12],⟨areaIndex (4,1,7),false,(119109/250000)⟩⟩, ⟨.polynomial 36,[19, 221, 202],⟨areaIndex (0,4,8),true,(34177/100000)⟩⟩,
    ⟨.polynomial 26,[227, 14, 13],⟨areaIndex (0,5,1),true,(175189/500000)⟩⟩, ⟨.polynomial 27,[15, 26, 13],⟨areaIndex (0,1,6),true,(7907/25000)⟩⟩,
    ⟨.polynomial 28,[7, 224, 198],⟨areaIndex (0,6,8),true,(416259/1000000)⟩⟩, ⟨.polynomial 29,[7, 225, 198],⟨areaIndex (0,7,8),true,(101639/250000)⟩⟩,
    ⟨.polynomial 1,[25, 12, 201],⟨areaIndex (3,1,8),true,(592277/1000000)⟩⟩, ⟨.polynomial 44,[211, 209, 17],⟨areaIndex (4,1,7),true,(140199/500000)⟩⟩,
    ⟨.polynomial 37,[208, 207, 17],⟨areaIndex (5,7,8),true,(3169/10000)⟩⟩, ⟨.polynomial 40,[245, 3, 242, 17, 16],⟨areaIndex (0,3,7),true,(58273/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(58273/500000)⟩, ⟨areaIndex (5,7,8),true,(3169/10000)⟩, ⟨areaIndex (4,1,7),true,(140199/500000)⟩,
    ⟨areaIndex (3,1,8),true,(592277/1000000)⟩, ⟨areaIndex (0,7,8),true,(101639/250000)⟩, ⟨areaIndex (0,6,8),true,(416259/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(7907/25000)⟩, ⟨areaIndex (0,5,1),true,(175189/500000)⟩, ⟨areaIndex (0,4,8),true,(34177/100000)⟩,
    ⟨areaIndex (4,1,7),false,(119109/250000)⟩, ⟨areaIndex (0,4,7),false,(52667/125000)⟩, ⟨areaIndex (0,4,5),true,(96793/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 3,[244, 234, 32, 7, 194],⟨areaIndex (0,2,5),true,(143911/1000000)⟩⟩, ⟨.polynomial 30,[24, 9, 19, 239, 195],⟨areaIndex (0,3,4),true,(117459/500000)⟩⟩,
    ⟨.polynomial 31,[25, 7, 20, 8, 196],⟨areaIndex (0,3,6),true,(40883/250000)⟩⟩, ⟨.polynomial 42,[14, 7, 11, 238, 198],⟨areaIndex (0,4,7),true,(115577/500000)⟩⟩,
    ⟨.polynomial 38,[28, 8, 239, 9, 199],⟨areaIndex (0,6,7),true,(53157/500000)⟩⟩, ⟨.polynomial 6,[251, 230, 4, 233, 198],⟨areaIndex (0,2,8),true,(152109/1000000)⟩⟩,
    ⟨.polynomial 7,[252, 227, 31, 234, 21],⟨areaIndex (2,3,5),true,(205199/1000000)⟩⟩, ⟨.polynomial 39,[253, 10, 30, 235, 22],⟨areaIndex (2,3,1),true,(164371/1000000)⟩⟩,
    ⟨.polynomial 32,[232, 24, 231, 11, 197],⟨areaIndex (3,1,9),true,(48689/125000)⟩⟩, ⟨.polynomial 33,[7, 220, 17, 232, 198],⟨areaIndex (0,4,9),true,(78639/500000)⟩⟩,
    ⟨.polynomial 9,[248, 222, 6, 224, 19],⟨areaIndex (0,4,6),true,(180589/1000000)⟩⟩, ⟨.polynomial 34,[7, 166, 19, 13, 208],⟨areaIndex (4,7,8),true,(8987/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(8987/50000)⟩, ⟨areaIndex (0,4,6),true,(180589/1000000)⟩, ⟨areaIndex (0,4,9),true,(78639/500000)⟩,
    ⟨areaIndex (3,1,9),true,(48689/125000)⟩, ⟨areaIndex (2,3,1),true,(164371/1000000)⟩, ⟨areaIndex (2,3,5),true,(205199/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(152109/1000000)⟩, ⟨areaIndex (0,6,7),true,(53157/500000)⟩, ⟨areaIndex (0,4,7),true,(115577/500000)⟩,
    ⟨areaIndex (0,3,6),true,(40883/250000)⟩, ⟨areaIndex (0,3,4),true,(117459/500000)⟩, ⟨areaIndex (0,2,5),true,(143911/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 10,[11, 233, 246, 5, 203],⟨areaIndex (0,3,5),true,(270313/1000000)⟩⟩, ⟨.polynomial 11,[0, 222, 247, 235, 201],⟨areaIndex (0,5,6),true,(1863/15625)⟩⟩,
    ⟨.polynomial 12,[258, 238, 252, 6, 206],⟨areaIndex (0,3,1),true,(90177/500000)⟩⟩, ⟨.polynomial 13,[0, 17, 253, 235, 205],⟨areaIndex (0,1,7),true,(59619/500000)⟩⟩,
    ⟨.polynomial 14,[251, 18, 0, 232, 26],⟨areaIndex (5,1,7),true,(8803/62500)⟩⟩, ⟨.polynomial 43,[1, 229, 12, 19, 27],⟨areaIndex (1,6,7),true,(9707/100000)⟩⟩,
    ⟨.polynomial 35,[13, 6, 22, 230, 28],⟨areaIndex (6,7,8),true,(13509/100000)⟩⟩, ⟨.polynomial 15,[13, 240, 253, 247, 210],⟨areaIndex (0,3,8),true,(94893/500000)⟩⟩,
    ⟨.polynomial 15,[35, 211, 254, 248, 241],⟨areaIndex (0,2,8),false,(234719/500000)⟩⟩, ⟨.polynomial 17,[1, 35, 251, 242, 216],⟨areaIndex (3,8,9),true,(112309/1000000)⟩⟩,
    ⟨.polynomial 17,[217, 207, 252, 243, 36],⟨areaIndex (0,3,8),false,(431979/1000000)⟩⟩, ⟨.polynomial 20,[244, 226, 1, 24, 209],⟨areaIndex (5,8,9),true,(72649/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(72649/500000)⟩, ⟨areaIndex (0,3,8),false,(431979/1000000)⟩, ⟨areaIndex (3,8,9),true,(112309/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(234719/500000)⟩, ⟨areaIndex (0,3,8),true,(94893/500000)⟩, ⟨areaIndex (6,7,8),true,(13509/100000)⟩,
    ⟨areaIndex (1,6,7),true,(9707/100000)⟩, ⟨areaIndex (5,1,7),true,(8803/62500)⟩, ⟨areaIndex (0,1,7),true,(59619/500000)⟩,
    ⟨areaIndex (0,3,1),true,(90177/500000)⟩, ⟨areaIndex (0,5,6),true,(1863/15625)⟩, ⟨areaIndex (0,3,5),true,(270313/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 13, 29, 207, 206, 205, 204],⟨areaIndex (0,6,9),true,(237109/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 21, 29, 208, 207, 206, 205],⟨areaIndex (0,7,9),true,(14181/62500)⟩⟩,
    ⟨.polynomial 25,[15, 12, 243],⟨areaIndex (0,4,5),true,(392821/1000000)⟩⟩, ⟨.polynomial 0,[224, 11, 29],⟨areaIndex (0,4,7),false,(41883/100000)⟩⟩,
    ⟨.polynomial 0,[225, 24, 12],⟨areaIndex (4,1,7),false,(234037/500000)⟩⟩, ⟨.polynomial 36,[19, 259, 240],⟨areaIndex (0,4,8),true,(171639/500000)⟩⟩,
    ⟨.polynomial 26,[265, 14, 13],⟨areaIndex (0,5,1),true,(176543/500000)⟩⟩, ⟨.polynomial 27,[15, 26, 13],⟨areaIndex (0,1,6),true,(161311/500000)⟩⟩,
    ⟨.polynomial 28,[7, 262, 236],⟨areaIndex (0,6,8),true,(423109/1000000)⟩⟩, ⟨.polynomial 29,[7, 263, 236],⟨areaIndex (0,7,8),true,(12903/31250)⟩⟩,
    ⟨.polynomial 1,[25, 12, 239],⟨areaIndex (3,1,8),true,(594821/1000000)⟩⟩, ⟨.polynomial 44,[249, 247, 17],⟨areaIndex (4,1,7),true,(28307/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(28307/100000)⟩, ⟨areaIndex (3,1,8),true,(594821/1000000)⟩, ⟨areaIndex (0,7,8),true,(12903/31250)⟩,
    ⟨areaIndex (0,6,8),true,(423109/1000000)⟩, ⟨areaIndex (0,1,6),true,(161311/500000)⟩, ⟨areaIndex (0,5,1),true,(176543/500000)⟩,
    ⟨areaIndex (0,4,8),true,(171639/500000)⟩, ⟨areaIndex (4,1,7),false,(234037/500000)⟩, ⟨areaIndex (0,4,7),false,(41883/100000)⟩,
    ⟨areaIndex (0,4,5),true,(392821/1000000)⟩, ⟨areaIndex (0,7,9),true,(14181/62500)⟩, ⟨areaIndex (0,6,9),true,(237109/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 37,[246, 245, 17],⟨areaIndex (5,7,8),true,(32109/100000)⟩⟩, ⟨.polynomial 40,[283, 3, 280, 17, 16],⟨areaIndex (0,3,7),true,(29849/250000)⟩⟩,
    ⟨.polynomial 3,[282, 272, 32, 7, 232],⟨areaIndex (0,2,5),true,(144477/1000000)⟩⟩, ⟨.polynomial 30,[24, 9, 19, 277, 233],⟨areaIndex (0,3,4),true,(29571/125000)⟩⟩,
    ⟨.polynomial 31,[25, 7, 20, 8, 234],⟨areaIndex (0,3,6),true,(42011/250000)⟩⟩, ⟨.polynomial 42,[14, 7, 11, 276, 236],⟨areaIndex (0,4,7),true,(118587/500000)⟩⟩,
    ⟨.polynomial 38,[28, 8, 277, 9, 237],⟨areaIndex (0,6,7),true,(54113/500000)⟩⟩, ⟨.polynomial 6,[289, 268, 4, 271, 236],⟨areaIndex (0,2,8),true,(38053/250000)⟩⟩,
    ⟨.polynomial 7,[290, 265, 31, 272, 21],⟨areaIndex (2,3,5),true,(41521/200000)⟩⟩, ⟨.polynomial 39,[291, 10, 30, 273, 22],⟨areaIndex (2,3,1),true,(83443/500000)⟩⟩,
    ⟨.polynomial 32,[270, 24, 269, 11, 235],⟨areaIndex (3,1,9),true,(195397/500000)⟩⟩, ⟨.polynomial 33,[7, 258, 17, 270, 236],⟨areaIndex (0,4,9),true,(158139/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(158139/1000000)⟩, ⟨areaIndex (3,1,9),true,(195397/500000)⟩, ⟨areaIndex (2,3,1),true,(83443/500000)⟩,
    ⟨areaIndex (2,3,5),true,(41521/200000)⟩, ⟨areaIndex (0,2,8),true,(38053/250000)⟩, ⟨areaIndex (0,6,7),true,(54113/500000)⟩,
    ⟨areaIndex (0,4,7),true,(118587/500000)⟩, ⟨areaIndex (0,3,6),true,(42011/250000)⟩, ⟨areaIndex (0,3,4),true,(29571/125000)⟩,
    ⟨areaIndex (0,2,5),true,(144477/1000000)⟩, ⟨areaIndex (0,3,7),true,(29849/250000)⟩, ⟨areaIndex (5,7,8),true,(32109/100000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 9,[286, 260, 6, 262, 19],⟨areaIndex (0,4,6),true,(185011/1000000)⟩⟩, ⟨.polynomial 34,[7, 204, 19, 13, 246],⟨areaIndex (4,7,8),true,(183009/1000000)⟩⟩,
    ⟨.polynomial 10,[11, 271, 284, 5, 241],⟨areaIndex (0,3,5),true,(54523/200000)⟩⟩, ⟨.polynomial 11,[0, 260, 285, 273, 239],⟨areaIndex (0,5,6),true,(119517/1000000)⟩⟩,
    ⟨.polynomial 12,[296, 276, 290, 6, 244],⟨areaIndex (0,3,1),true,(182117/1000000)⟩⟩, ⟨.polynomial 13,[0, 17, 291, 273, 243],⟨areaIndex (0,1,7),true,(60127/500000)⟩⟩,
    ⟨.polynomial 14,[289, 18, 0, 270, 26],⟨areaIndex (5,1,7),true,(142961/1000000)⟩⟩, ⟨.polynomial 43,[1, 267, 12, 19, 27],⟨areaIndex (1,6,7),true,(99847/1000000)⟩⟩,
    ⟨.polynomial 35,[13, 6, 22, 268, 28],⟨areaIndex (6,7,8),true,(34743/250000)⟩⟩, ⟨.polynomial 15,[13, 278, 291, 285, 248],⟨areaIndex (0,3,8),true,(94933/500000)⟩⟩,
    ⟨.polynomial 15,[35, 249, 292, 286, 279],⟨areaIndex (0,2,8),false,(464901/1000000)⟩⟩, ⟨.polynomial 17,[1, 35, 289, 280, 254],⟨areaIndex (3,8,9),true,(112563/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(112563/1000000)⟩, ⟨areaIndex (0,2,8),false,(464901/1000000)⟩, ⟨areaIndex (0,3,8),true,(94933/500000)⟩,
    ⟨areaIndex (6,7,8),true,(34743/250000)⟩, ⟨areaIndex (1,6,7),true,(99847/1000000)⟩, ⟨areaIndex (5,1,7),true,(142961/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(60127/500000)⟩, ⟨areaIndex (0,3,1),true,(182117/1000000)⟩, ⟨areaIndex (0,5,6),true,(119517/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(54523/200000)⟩, ⟨areaIndex (4,7,8),true,(183009/1000000)⟩, ⟨areaIndex (0,4,6),true,(185011/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 17,[255, 245, 290, 281, 36],⟨areaIndex (0,3,8),false,(428913/1000000)⟩⟩, ⟨.polynomial 20,[282, 264, 1, 24, 247],⟨areaIndex (5,8,9),true,(146099/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 13, 29, 245, 244, 243, 242],⟨areaIndex (0,6,9),true,(121117/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 21, 29, 246, 245, 244, 243],⟨areaIndex (0,7,9),true,(115781/500000)⟩⟩,
    ⟨.polynomial 25,[15, 12, 281],⟨areaIndex (0,4,5),true,(49691/125000)⟩⟩, ⟨.polynomial 0,[262, 11, 29],⟨areaIndex (0,4,7),false,(207571/500000)⟩⟩,
    ⟨.polynomial 0,[263, 24, 12],⟨areaIndex (4,1,7),false,(230519/500000)⟩⟩, ⟨.polynomial 36,[19, 297, 278],⟨areaIndex (0,4,8),true,(344139/1000000)⟩⟩,
    ⟨.polynomial 26,[303, 14, 13],⟨areaIndex (0,5,1),true,(71243/200000)⟩⟩, ⟨.polynomial 27,[15, 26, 13],⟨areaIndex (0,1,6),true,(328327/1000000)⟩⟩,
    ⟨.polynomial 28,[7, 300, 274],⟨areaIndex (0,6,8),true,(214117/500000)⟩⟩, ⟨.polynomial 29,[7, 301, 274],⟨areaIndex (0,7,8),true,(208781/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(208781/500000)⟩, ⟨areaIndex (0,6,8),true,(214117/500000)⟩, ⟨areaIndex (0,1,6),true,(328327/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(71243/200000)⟩, ⟨areaIndex (0,4,8),true,(344139/1000000)⟩, ⟨areaIndex (4,1,7),false,(230519/500000)⟩,
    ⟨areaIndex (0,4,7),false,(207571/500000)⟩, ⟨areaIndex (0,4,5),true,(49691/125000)⟩, ⟨areaIndex (0,7,9),true,(115781/500000)⟩,
    ⟨areaIndex (0,6,9),true,(121117/500000)⟩, ⟨areaIndex (5,8,9),true,(146099/1000000)⟩, ⟨areaIndex (0,3,8),false,(428913/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 1,[25, 12, 277],⟨areaIndex (3,1,8),true,(596357/1000000)⟩⟩, ⟨.polynomial 44,[287, 285, 17],⟨areaIndex (4,1,7),true,(285847/1000000)⟩⟩,
    ⟨.polynomial 37,[284, 283, 17],⟨areaIndex (5,7,8),true,(81243/250000)⟩⟩, ⟨.polynomial 40,[321, 3, 318, 17, 16],⟨areaIndex (0,3,7),true,(121511/1000000)⟩⟩,
    ⟨.polynomial 3,[320, 310, 32, 7, 270],⟨areaIndex (0,2,5),true,(145103/1000000)⟩⟩, ⟨.polynomial 30,[24, 9, 19, 315, 271],⟨areaIndex (0,3,4),true,(237567/1000000)⟩⟩,
    ⟨.polynomial 31,[25, 7, 20, 8, 272],⟨areaIndex (0,3,6),true,(171451/1000000)⟩⟩, ⟨.polynomial 42,[14, 7, 11, 314, 274],⟨areaIndex (0,4,7),true,(241913/1000000)⟩⟩,
    ⟨.polynomial 38,[28, 8, 315, 9, 275],⟨areaIndex (0,6,7),true,(109633/1000000)⟩⟩, ⟨.polynomial 6,[327, 306, 4, 309, 274],⟨areaIndex (0,2,8),true,(6093/40000)⟩⟩,
    ⟨.polynomial 7,[328, 303, 31, 310, 21],⟨areaIndex (2,3,5),true,(52397/250000)⟩⟩, ⟨.polynomial 39,[329, 10, 30, 311, 22],⟨areaIndex (2,3,1),true,(84397/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(84397/500000)⟩, ⟨areaIndex (2,3,5),true,(52397/250000)⟩, ⟨areaIndex (0,2,8),true,(6093/40000)⟩,
    ⟨areaIndex (0,6,7),true,(109633/1000000)⟩, ⟨areaIndex (0,4,7),true,(241913/1000000)⟩, ⟨areaIndex (0,3,6),true,(171451/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(237567/1000000)⟩, ⟨areaIndex (0,2,5),true,(145103/1000000)⟩, ⟨areaIndex (0,3,7),true,(121511/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(81243/250000)⟩, ⟨areaIndex (4,1,7),true,(285847/1000000)⟩, ⟨areaIndex (3,1,8),true,(596357/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 32,[308, 24, 307, 11, 273],⟨areaIndex (3,1,9),true,(391729/1000000)⟩⟩, ⟨.polynomial 33,[7, 296, 17, 308, 274],⟨areaIndex (0,4,9),true,(158647/1000000)⟩⟩,
    ⟨.polynomial 9,[324, 298, 6, 300, 19],⟨areaIndex (0,4,6),true,(188791/1000000)⟩⟩, ⟨.polynomial 34,[7, 242, 19, 13, 284],⟨areaIndex (4,7,8),true,(92879/500000)⟩⟩,
    ⟨.polynomial 10,[11, 309, 322, 5, 279],⟨areaIndex (0,3,5),true,(54927/200000)⟩⟩, ⟨.polynomial 11,[0, 298, 323, 311, 277],⟨areaIndex (0,5,6),true,(119767/1000000)⟩⟩,
    ⟨.polynomial 12,[334, 314, 328, 6, 282],⟨areaIndex (0,3,1),true,(91727/500000)⟩⟩, ⟨.polynomial 13,[0, 17, 329, 311, 281],⟨areaIndex (0,1,7),true,(121173/1000000)⟩⟩,
    ⟨.polynomial 14,[327, 18, 0, 308, 26],⟨areaIndex (5,1,7),true,(14547/100000)⟩⟩, ⟨.polynomial 43,[1, 305, 12, 19, 27],⟨areaIndex (1,6,7),true,(102633/1000000)⟩⟩,
    ⟨.polynomial 35,[13, 6, 22, 306, 28],⟨areaIndex (6,7,8),true,(71299/500000)⟩⟩, ⟨.polynomial 15,[13, 316, 329, 323, 286],⟨areaIndex (0,3,8),true,(189953/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(189953/1000000)⟩, ⟨areaIndex (6,7,8),true,(71299/500000)⟩, ⟨areaIndex (1,6,7),true,(102633/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(14547/100000)⟩, ⟨areaIndex (0,1,7),true,(121173/1000000)⟩, ⟨areaIndex (0,3,1),true,(91727/500000)⟩,
    ⟨areaIndex (0,5,6),true,(119767/1000000)⟩, ⟨areaIndex (0,3,5),true,(54927/200000)⟩, ⟨areaIndex (4,7,8),true,(92879/500000)⟩,
    ⟨areaIndex (0,4,6),true,(188791/1000000)⟩, ⟨areaIndex (0,4,9),true,(158647/1000000)⟩, ⟨areaIndex (3,1,9),true,(391729/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 15,[35, 287, 330, 324, 317],⟨areaIndex (0,2,8),false,(460941/1000000)⟩⟩, ⟨.polynomial 17,[1, 35, 327, 318, 292],⟨areaIndex (3,8,9),true,(28191/250000)⟩⟩,
    ⟨.polynomial 17,[293, 283, 328, 319, 36],⟨areaIndex (0,3,8),false,(213281/500000)⟩⟩, ⟨.polynomial 20,[320, 302, 1, 24, 285],⟨areaIndex (5,8,9),true,(36707/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 13, 29, 283, 282, 281, 280],⟨areaIndex (0,6,9),true,(246211/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 21, 29, 284, 283, 282, 281],⟨areaIndex (0,7,9),true,(235089/1000000)⟩⟩,
    ⟨.polynomial 25,[15, 12, 319],⟨areaIndex (0,4,5),true,(200779/500000)⟩⟩, ⟨.polynomial 0,[300, 11, 29],⟨areaIndex (0,4,7),false,(205723/500000)⟩⟩,
    ⟨.polynomial 0,[301, 24, 12],⟨areaIndex (4,1,7),false,(22769/50000)⟩⟩, ⟨.polynomial 36,[19, 335, 316],⟨areaIndex (0,4,8),true,(344647/1000000)⟩⟩,
    ⟨.polynomial 26,[341, 14, 13],⟨areaIndex (0,5,1),true,(359643/1000000)⟩⟩, ⟨.polynomial 27,[15, 26, 13],⟨areaIndex (0,1,6),true,(333439/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(333439/1000000)⟩, ⟨areaIndex (0,5,1),true,(359643/1000000)⟩, ⟨areaIndex (0,4,8),true,(344647/1000000)⟩,
    ⟨areaIndex (4,1,7),false,(22769/50000)⟩, ⟨areaIndex (0,4,7),false,(205723/500000)⟩, ⟨areaIndex (0,4,5),true,(200779/500000)⟩,
    ⟨areaIndex (0,7,9),true,(235089/1000000)⟩, ⟨areaIndex (0,6,9),true,(246211/1000000)⟩, ⟨areaIndex (5,8,9),true,(36707/250000)⟩,
    ⟨areaIndex (0,3,8),false,(213281/500000)⟩, ⟨areaIndex (3,8,9),true,(28191/250000)⟩, ⟨areaIndex (0,2,8),false,(460941/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 28,[7, 338, 312],⟨areaIndex (0,6,8),true,(432211/1000000)⟩⟩, ⟨.polynomial 29,[7, 339, 312],⟨areaIndex (0,7,8),true,(421089/1000000)⟩⟩,
    ⟨.polynomial 1,[25, 12, 315],⟨areaIndex (3,1,8),true,(597493/1000000)⟩⟩, ⟨.polynomial 44,[325, 323, 17],⟨areaIndex (4,1,7),true,(288633/1000000)⟩⟩,
    ⟨.polynomial 37,[322, 321, 17],⟨areaIndex (5,7,8),true,(164299/500000)⟩⟩, ⟨.polynomial 40,[359, 3, 356, 17, 16],⟨areaIndex (0,3,7),true,(30821/250000)⟩⟩,
    ⟨.polynomial 3,[358, 348, 32, 7, 308],⟨areaIndex (0,2,5),true,(14579/100000)⟩⟩, ⟨.polynomial 30,[24, 9, 19, 353, 309],⟨areaIndex (0,3,4),true,(59579/250000)⟩⟩,
    ⟨.polynomial 31,[25, 7, 20, 8, 310],⟨areaIndex (0,3,6),true,(174263/1000000)⟩⟩, ⟨.polynomial 42,[14, 7, 11, 352, 312],⟨areaIndex (0,4,7),true,(245757/1000000)⟩⟩,
    ⟨.polynomial 38,[28, 8, 353, 9, 313],⟨areaIndex (0,6,7),true,(110729/1000000)⟩⟩, ⟨.polynomial 6,[365, 344, 4, 347, 312],⟨areaIndex (0,2,8),true,(3049/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3049/20000)⟩, ⟨areaIndex (0,6,7),true,(110729/1000000)⟩, ⟨areaIndex (0,4,7),true,(245757/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(174263/1000000)⟩, ⟨areaIndex (0,3,4),true,(59579/250000)⟩, ⟨areaIndex (0,2,5),true,(14579/100000)⟩,
    ⟨areaIndex (0,3,7),true,(30821/250000)⟩, ⟨areaIndex (5,7,8),true,(164299/500000)⟩, ⟨areaIndex (4,1,7),true,(288633/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(597493/1000000)⟩, ⟨areaIndex (0,7,8),true,(421089/1000000)⟩, ⟨areaIndex (0,6,8),true,(432211/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 7,[366, 341, 31, 348, 21],⟨areaIndex (2,3,5),true,(211183/1000000)⟩⟩, ⟨.polynomial 39,[367, 10, 30, 349, 22],⟨areaIndex (2,3,1),true,(170263/1000000)⟩⟩,
    ⟨.polynomial 32,[346, 24, 345, 11, 311],⟨areaIndex (3,1,9),true,(6132/15625)⟩⟩, ⟨.polynomial 33,[7, 334, 17, 346, 312],⟨areaIndex (0,4,9),true,(158989/1000000)⟩⟩,
    ⟨.polynomial 9,[362, 336, 6, 338, 19],⟨areaIndex (0,4,6),true,(191921/1000000)⟩⟩, ⟨.polynomial 34,[7, 280, 19, 13, 322],⟨areaIndex (4,7,8),true,(188151/1000000)⟩⟩,
    ⟨.polynomial 10,[11, 347, 360, 5, 317],⟨areaIndex (0,3,5),true,(138201/500000)⟩⟩, ⟨.polynomial 11,[0, 336, 361, 349, 315],⟨areaIndex (0,5,6),true,(23997/200000)⟩⟩,
    ⟨.polynomial 12,[372, 352, 366, 6, 320],⟨areaIndex (0,3,1),true,(184483/1000000)⟩⟩, ⟨.polynomial 13,[0, 17, 367, 349, 319],⟨areaIndex (0,1,7),true,(12201/100000)⟩⟩,
    ⟨.polynomial 14,[365, 18, 0, 346, 26],⟨areaIndex (5,1,7),true,(73987/500000)⟩⟩, ⟨.polynomial 43,[1, 343, 12, 19, 27],⟨areaIndex (1,6,7),true,(21051/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(21051/200000)⟩, ⟨areaIndex (5,1,7),true,(73987/500000)⟩, ⟨areaIndex (0,1,7),true,(12201/100000)⟩,
    ⟨areaIndex (0,3,1),true,(184483/1000000)⟩, ⟨areaIndex (0,5,6),true,(23997/200000)⟩, ⟨areaIndex (0,3,5),true,(138201/500000)⟩,
    ⟨areaIndex (4,7,8),true,(188151/1000000)⟩, ⟨areaIndex (0,4,6),true,(191921/1000000)⟩, ⟨areaIndex (0,4,9),true,(158989/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(6132/15625)⟩, ⟨areaIndex (2,3,1),true,(170263/1000000)⟩, ⟨areaIndex (2,3,5),true,(211183/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 35,[13, 6, 22, 344, 28],⟨areaIndex (6,7,8),true,(29163/200000)⟩⟩, ⟨.polynomial 15,[13, 354, 367, 361, 324],⟨areaIndex (0,3,8),true,(3801/20000)⟩⟩,
    ⟨.polynomial 15,[35, 325, 368, 362, 355],⟨areaIndex (0,2,8),false,(91581/200000)⟩⟩, ⟨.polynomial 17,[1, 35, 365, 356, 330],⟨areaIndex (3,8,9),true,(112951/1000000)⟩⟩,
    ⟨.polynomial 17,[331, 321, 366, 357, 36],⟨areaIndex (0,3,8),false,(106111/250000)⟩⟩, ⟨.polynomial 20,[358, 340, 1, 24, 323],⟨areaIndex (5,8,9),true,(14751/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[21, 13, 29, 321, 320, 319, 318],⟨areaIndex (0,6,9),true,(62357/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 21, 29, 322, 321, 320, 319],⟨areaIndex (0,7,9),true,(47581/200000)⟩⟩,
    ⟨.polynomial 25,[15, 12, 357],⟨areaIndex (0,4,5),true,(202453/500000)⟩⟩, ⟨.polynomial 0,[338, 11, 29],⟨areaIndex (0,4,7),false,(407823/1000000)⟩⟩,
    ⟨.polynomial 0,[339, 24, 12],⟨areaIndex (4,1,7),false,(450699/1000000)⟩⟩, ⟨.polynomial 36,[19, 373, 354],⟨areaIndex (0,4,8),true,(344989/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(344989/1000000)⟩, ⟨areaIndex (4,1,7),false,(450699/1000000)⟩, ⟨areaIndex (0,4,7),false,(407823/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(202453/500000)⟩, ⟨areaIndex (0,7,9),true,(47581/200000)⟩, ⟨areaIndex (0,6,9),true,(62357/250000)⟩,
    ⟨areaIndex (5,8,9),true,(14751/100000)⟩, ⟨areaIndex (0,3,8),false,(106111/250000)⟩, ⟨areaIndex (3,8,9),true,(112951/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(91581/200000)⟩, ⟨areaIndex (0,3,8),true,(3801/20000)⟩, ⟨areaIndex (6,7,8),true,(29163/200000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 26,[379, 14, 13],⟨areaIndex (0,5,1),true,(45373/125000)⟩⟩, ⟨.polynomial 27,[15, 26, 13],⟨areaIndex (0,1,6),true,(168997/500000)⟩⟩,
    ⟨.polynomial 28,[7, 376, 350],⟨areaIndex (0,6,8),true,(108857/250000)⟩⟩, ⟨.polynomial 29,[7, 377, 350],⟨areaIndex (0,7,8),true,(84781/200000)⟩⟩,
    ⟨.polynomial 1,[25, 12, 353],⟨areaIndex (3,1,8),true,(598399/1000000)⟩⟩, ⟨.polynomial 44,[363, 361, 17],⟨areaIndex (4,1,7),true,(58251/200000)⟩⟩,
    ⟨.polynomial 37,[360, 359, 17],⟨areaIndex (5,7,8),true,(66363/200000)⟩⟩, ⟨.polynomial 40,[397, 3, 394, 17, 16],⟨areaIndex (0,3,7),true,(124693/1000000)⟩⟩,
    ⟨.polynomial 3,[396, 386, 32, 7, 346],⟨areaIndex (0,2,5),true,(146467/1000000)⟩⟩, ⟨.polynomial 30,[24, 9, 19, 391, 347],⟨areaIndex (0,3,4),true,(238909/1000000)⟩⟩,
    ⟨.polynomial 31,[25, 7, 20, 8, 348],⟨areaIndex (0,3,6),true,(176629/1000000)⟩⟩, ⟨.polynomial 42,[14, 7, 11, 390, 350],⟨areaIndex (0,4,7),true,(248911/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(248911/1000000)⟩, ⟨areaIndex (0,3,6),true,(176629/1000000)⟩, ⟨areaIndex (0,3,4),true,(238909/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(146467/1000000)⟩, ⟨areaIndex (0,3,7),true,(124693/1000000)⟩, ⟨areaIndex (5,7,8),true,(66363/200000)⟩,
    ⟨areaIndex (4,1,7),true,(58251/200000)⟩, ⟨areaIndex (3,1,8),true,(598399/1000000)⟩, ⟨areaIndex (0,7,8),true,(84781/200000)⟩,
    ⟨areaIndex (0,6,8),true,(108857/250000)⟩, ⟨areaIndex (0,1,6),true,(168997/500000)⟩, ⟨areaIndex (0,5,1),true,(45373/125000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 38,[28, 8, 391, 9, 351],⟨areaIndex (0,6,7),true,(111619/1000000)⟩⟩, ⟨.polynomial 6,[403, 382, 4, 385, 350],⟨areaIndex (0,2,8),true,(152573/1000000)⟩⟩,
    ⟨.polynomial 7,[404, 379, 31, 386, 21],⟨areaIndex (2,3,5),true,(13289/62500)⟩⟩, ⟨.polynomial 39,[405, 10, 30, 387, 22],⟨areaIndex (2,3,1),true,(171537/1000000)⟩⟩,
    ⟨.polynomial 32,[384, 24, 383, 11, 349],⟨areaIndex (3,1,9),true,(98269/250000)⟩⟩, ⟨.polynomial 33,[7, 372, 17, 384, 350],⟨areaIndex (0,4,9),true,(39811/250000)⟩⟩,
    ⟨.polynomial 9,[400, 374, 6, 376, 19],⟨areaIndex (0,4,6),true,(97283/500000)⟩⟩, ⟨.polynomial 34,[7, 318, 19, 13, 360],⟨areaIndex (4,7,8),true,(23779/125000)⟩⟩,
    ⟨.polynomial 10,[11, 385, 398, 5, 355],⟨areaIndex (0,3,5),true,(139021/500000)⟩⟩, ⟨.polynomial 11,[0, 374, 399, 387, 353],⟨areaIndex (0,5,6),true,(30047/250000)⟩⟩,
    ⟨.polynomial 45,[1, 15, 401, 387, 361],⟨areaIndex (3,5,7),true,(95789/500000)⟩⟩, ⟨.polynomial 12,[411, 391, 405, 7, 359],⟨areaIndex (0,3,1),true,(5793/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(5793/31250)⟩, ⟨areaIndex (3,5,7),true,(95789/500000)⟩, ⟨areaIndex (0,5,6),true,(30047/250000)⟩,
    ⟨areaIndex (0,3,5),true,(139021/500000)⟩, ⟨areaIndex (4,7,8),true,(23779/125000)⟩, ⟨areaIndex (0,4,6),true,(97283/500000)⟩,
    ⟨areaIndex (0,4,9),true,(39811/250000)⟩, ⟨areaIndex (3,1,9),true,(98269/250000)⟩, ⟨areaIndex (2,3,1),true,(171537/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(13289/62500)⟩, ⟨areaIndex (0,2,8),true,(152573/1000000)⟩, ⟨areaIndex (0,6,7),true,(111619/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 13,[0, 18, 406, 388, 358],⟨areaIndex (0,1,7),true,(122781/1000000)⟩⟩, ⟨.polynomial 14,[404, 19, 0, 385, 27],⟨areaIndex (5,1,7),true,(75207/500000)⟩⟩,
    ⟨.polynomial 46,[405, 6, 22, 386, 28],⟨areaIndex (5,7,8),true,(166691/500000)⟩⟩, ⟨.polynomial 43,[2, 383, 14, 21, 29],⟨areaIndex (1,6,7),true,(107713/1000000)⟩⟩,
    ⟨.polynomial 35,[15, 8, 24, 384, 30],⟨areaIndex (6,7,8),true,(37183/250000)⟩⟩, ⟨.polynomial 15,[15, 394, 407, 401, 364],⟨areaIndex (0,3,8),true,(38029/200000)⟩⟩,
    ⟨.polynomial 15,[37, 365, 408, 402, 395],⟨areaIndex (0,2,8),false,(455169/1000000)⟩⟩, ⟨.polynomial 16,[1, 4, 27, 396, 370],⟨areaIndex (3,7,8),true,(436891/1000000)⟩⟩,
    ⟨.polynomial 17,[2, 38, 406, 397, 371],⟨areaIndex (3,8,9),true,(56563/500000)⟩⟩, ⟨.polynomial 17,[372, 362, 407, 398, 39],⟨areaIndex (0,3,8),false,(211241/500000)⟩⟩,
    ⟨.polynomial 20,[399, 381, 1, 7, 364],⟨areaIndex (5,8,9),true,(148379/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[24, 16, 32, 362, 361, 360, 359],⟨areaIndex (0,6,9),true,(126051/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(126051/500000)⟩, ⟨areaIndex (5,8,9),true,(148379/1000000)⟩, ⟨areaIndex (0,3,8),false,(211241/500000)⟩,
    ⟨areaIndex (3,8,9),true,(56563/500000)⟩, ⟨areaIndex (3,7,8),true,(436891/1000000)⟩, ⟨areaIndex (0,2,8),false,(455169/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(38029/200000)⟩, ⟨areaIndex (6,7,8),true,(37183/250000)⟩, ⟨areaIndex (1,6,7),true,(107713/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(166691/500000)⟩, ⟨areaIndex (5,1,7),true,(75207/500000)⟩, ⟨areaIndex (0,1,7),true,(122781/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 24, 32, 363, 362, 361, 360],⟨areaIndex (0,7,9),true,(240173/1000000)⟩⟩, ⟨.polynomial 25,[18, 15, 398],⟨areaIndex (0,4,5),true,(203877/500000)⟩⟩,
    ⟨.polynomial 0,[379, 13, 32],⟨areaIndex (0,4,7),false,(40443/100000)⟩⟩, ⟨.polynomial 0,[380, 27, 14],⟨areaIndex (4,1,7),false,(223387/500000)⟩⟩,
    ⟨.polynomial 36,[22, 414, 395],⟨areaIndex (0,4,8),true,(86311/250000)⟩⟩, ⟨.polynomial 26,[420, 16, 15],⟨areaIndex (0,5,1),true,(73239/200000)⟩⟩,
    ⟨.polynomial 27,[17, 29, 14],⟨areaIndex (0,1,6),true,(342113/1000000)⟩⟩, ⟨.polynomial 28,[7, 417, 391],⟨areaIndex (0,6,8),true,(219051/500000)⟩⟩,
    ⟨.polynomial 29,[7, 418, 391],⟨areaIndex (0,7,8),true,(426173/1000000)⟩⟩, ⟨.polynomial 47,[412, 12, 400],⟨areaIndex (3,4,8),true,(149563/500000)⟩⟩,
    ⟨.polynomial 1,[29, 13, 395],⟨areaIndex (3,1,8),true,(299601/500000)⟩⟩, ⟨.polynomial 44,[405, 403, 19],⟨areaIndex (4,1,7),true,(293713/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(293713/1000000)⟩, ⟨areaIndex (3,1,8),true,(299601/500000)⟩, ⟨areaIndex (3,4,8),true,(149563/500000)⟩,
    ⟨areaIndex (0,7,8),true,(426173/1000000)⟩, ⟨areaIndex (0,6,8),true,(219051/500000)⟩, ⟨areaIndex (0,1,6),true,(342113/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(73239/200000)⟩, ⟨areaIndex (0,4,8),true,(86311/250000)⟩, ⟨areaIndex (4,1,7),false,(223387/500000)⟩,
    ⟨areaIndex (0,4,7),false,(40443/100000)⟩, ⟨areaIndex (0,4,5),true,(203877/500000)⟩, ⟨areaIndex (0,7,9),true,(240173/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 37,[402, 401, 19],⟨areaIndex (5,7,8),true,(83683/250000)⟩⟩, ⟨.polynomial 40,[439, 4, 436, 19, 18],⟨areaIndex (0,3,7),true,(5037/40000)⟩⟩,
    ⟨.polynomial 3,[438, 428, 36, 8, 388],⟨areaIndex (0,2,5),true,(1839/12500)⟩⟩, ⟨.polynomial 30,[27, 10, 21, 433, 389],⟨areaIndex (0,3,4),true,(3741/15625)⟩⟩,
    ⟨.polynomial 31,[28, 8, 22, 9, 390],⟨areaIndex (0,3,6),true,(35741/200000)⟩⟩, ⟨.polynomial 42,[15, 8, 12, 432, 392],⟨areaIndex (0,4,7),true,(50309/200000)⟩⟩,
    ⟨.polynomial 38,[32, 9, 433, 10, 393],⟨areaIndex (0,6,7),true,(112361/1000000)⟩⟩, ⟨.polynomial 6,[445, 424, 4, 427, 392],⟨areaIndex (0,2,8),true,(38173/250000)⟩⟩,
    ⟨.polynomial 7,[446, 421, 35, 428, 22],⟨areaIndex (2,3,5),true,(213973/1000000)⟩⟩, ⟨.polynomial 39,[447, 10, 33, 429, 23],⟨areaIndex (2,3,1),true,(172707/1000000)⟩⟩,
    ⟨.polynomial 48,[358, 26, 12, 35, 390],⟨areaIndex (3,4,7),true,(155137/500000)⟩⟩, ⟨.polynomial 32,[427, 26, 426, 12, 392],⟨areaIndex (3,1,9),true,(393651/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(393651/1000000)⟩, ⟨areaIndex (3,4,7),true,(155137/500000)⟩, ⟨areaIndex (2,3,1),true,(172707/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(213973/1000000)⟩, ⟨areaIndex (0,2,8),true,(38173/250000)⟩, ⟨areaIndex (0,6,7),true,(112361/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(50309/200000)⟩, ⟨areaIndex (0,3,6),true,(35741/200000)⟩, ⟨areaIndex (0,3,4),true,(3741/15625)⟩,
    ⟨areaIndex (0,2,5),true,(1839/12500)⟩, ⟨areaIndex (0,3,7),true,(5037/40000)⟩, ⟨areaIndex (5,7,8),true,(83683/250000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 33,[8, 415, 19, 427, 393],⟨areaIndex (0,4,9),true,(79727/500000)⟩⟩, ⟨.polynomial 9,[443, 417, 7, 419, 21],⟨areaIndex (0,4,6),true,(196823/1000000)⟩⟩,
    ⟨.polynomial 34,[8, 361, 21, 14, 403],⟨areaIndex (4,7,8),true,(192073/1000000)⟩⟩, ⟨.polynomial 10,[12, 428, 441, 6, 398],⟨areaIndex (0,3,5),true,(34949/125000)⟩⟩,
    ⟨.polynomial 11,[0, 417, 442, 430, 396],⟨areaIndex (0,5,6),true,(6019/50000)⟩⟩, ⟨.polynomial 45,[1, 16, 444, 430, 404],⟨areaIndex (3,5,7),true,(193203/1000000)⟩⟩,
    ⟨.polynomial 12,[454, 434, 448, 8, 402],⟨areaIndex (0,3,1),true,(46549/250000)⟩⟩, ⟨.polynomial 13,[0, 19, 449, 431, 401],⟨areaIndex (0,1,7),true,(61751/500000)⟩⟩,
    ⟨.polynomial 14,[447, 20, 0, 428, 29],⟨areaIndex (5,1,7),true,(152739/1000000)⟩⟩, ⟨.polynomial 46,[448, 6, 24, 429, 30],⟨areaIndex (5,7,8),true,(338167/1000000)⟩⟩,
    ⟨.polynomial 43,[2, 426, 15, 22, 31],⟨areaIndex (1,6,7),true,(11/100)⟩⟩, ⟨.polynomial 15,[15, 436, 449, 443, 406],⟨areaIndex (0,3,8),true,(190237/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(190237/1000000)⟩, ⟨areaIndex (1,6,7),true,(11/100)⟩, ⟨areaIndex (5,7,8),true,(338167/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(152739/1000000)⟩, ⟨areaIndex (0,1,7),true,(61751/500000)⟩, ⟨areaIndex (0,3,1),true,(46549/250000)⟩,
    ⟨areaIndex (3,5,7),true,(193203/1000000)⟩, ⟨areaIndex (0,5,6),true,(6019/50000)⟩, ⟨areaIndex (0,3,5),true,(34949/125000)⟩,
    ⟨areaIndex (4,7,8),true,(192073/1000000)⟩, ⟨areaIndex (0,4,6),true,(196823/1000000)⟩, ⟨areaIndex (0,4,9),true,(79727/500000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 15,[38, 407, 450, 444, 437],⟨areaIndex (0,2,8),false,(90527/200000)⟩⟩, ⟨.polynomial 16,[1, 3, 28, 438, 412],⟨areaIndex (3,7,8),true,(109991/250000)⟩⟩,
    ⟨.polynomial 17,[2, 39, 448, 439, 413],⟨areaIndex (3,8,9),true,(22669/200000)⟩⟩, ⟨.polynomial 17,[414, 404, 449, 440, 40],⟨areaIndex (0,3,8),false,(420007/1000000)⟩⟩,
    ⟨.polynomial 20,[441, 423, 1, 6, 406],⟨areaIndex (5,8,9),true,(18659/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[24, 15, 33, 404, 403, 402, 401],⟨areaIndex (0,6,9),true,(25439/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 24, 33, 405, 404, 403, 402],⟨areaIndex (0,7,9),true,(24207/100000)⟩⟩, ⟨.polynomial 25,[17, 14, 440],⟨areaIndex (0,4,5),true,(410203/1000000)⟩⟩,
    ⟨.polynomial 0,[421, 12, 32],⟨areaIndex (0,4,7),false,(401251/1000000)⟩⟩, ⟨.polynomial 0,[422, 27, 13],⟨areaIndex (4,1,7),false,(443419/1000000)⟩⟩,
    ⟨.polynomial 36,[21, 456, 437],⟨areaIndex (0,4,8),true,(172727/500000)⟩⟩, ⟨.polynomial 26,[462, 15, 14],⟨areaIndex (0,5,1),true,(369241/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(369241/1000000)⟩, ⟨areaIndex (0,4,8),true,(172727/500000)⟩, ⟨areaIndex (4,1,7),false,(443419/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(401251/1000000)⟩, ⟨areaIndex (0,4,5),true,(410203/1000000)⟩, ⟨areaIndex (0,7,9),true,(24207/100000)⟩,
    ⟨areaIndex (0,6,9),true,(25439/100000)⟩, ⟨areaIndex (5,8,9),true,(18659/125000)⟩, ⟨areaIndex (0,3,8),false,(420007/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(22669/200000)⟩, ⟨areaIndex (3,7,8),true,(109991/250000)⟩, ⟨areaIndex (0,2,8),false,(90527/200000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 27,[16, 29, 13],⟨areaIndex (0,1,6),true,(345863/1000000)⟩⟩, ⟨.polynomial 28,[7, 459, 433],⟨areaIndex (0,6,8),true,(44039/100000)⟩⟩,
    ⟨.polynomial 29,[7, 460, 433],⟨areaIndex (0,7,8),true,(42807/100000)⟩⟩, ⟨.polynomial 49,[28, 451, 39],⟨areaIndex (3,4,1),true,(696987/1000000)⟩⟩,
    ⟨.polynomial 47,[455, 13, 443],⟨areaIndex (3,4,8),true,(59869/200000)⟩⟩, ⟨.polynomial 1,[29, 14, 438],⟨areaIndex (3,1,8),true,(149999/250000)⟩⟩,
    ⟨.polynomial 44,[448, 446, 19],⟨areaIndex (4,1,7),true,(37/125)⟩⟩, ⟨.polynomial 40,[481, 4, 478, 19, 18],⟨areaIndex (0,3,7),true,(127039/1000000)⟩⟩,
    ⟨.polynomial 3,[480, 470, 36, 8, 430],⟨areaIndex (0,2,5),true,(73871/500000)⟩⟩, ⟨.polynomial 30,[26, 10, 21, 475, 431],⟨areaIndex (0,3,4),true,(47979/200000)⟩⟩,
    ⟨.polynomial 31,[27, 8, 22, 9, 432],⟨areaIndex (0,3,6),true,(7223/40000)⟩⟩, ⟨.polynomial 42,[15, 8, 12, 474, 434],⟨areaIndex (0,4,7),true,(50759/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(50759/200000)⟩, ⟨areaIndex (0,3,6),true,(7223/40000)⟩, ⟨areaIndex (0,3,4),true,(47979/200000)⟩,
    ⟨areaIndex (0,2,5),true,(73871/500000)⟩, ⟨areaIndex (0,3,7),true,(127039/1000000)⟩, ⟨areaIndex (4,1,7),true,(37/125)⟩,
    ⟨areaIndex (3,1,8),true,(149999/250000)⟩, ⟨areaIndex (3,4,8),true,(59869/200000)⟩, ⟨areaIndex (3,4,1),true,(696987/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(42807/100000)⟩, ⟨areaIndex (0,6,8),true,(44039/100000)⟩, ⟨areaIndex (0,1,6),true,(345863/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 38,[31, 9, 475, 10, 435],⟨areaIndex (0,6,7),true,(113/1000)⟩⟩, ⟨.polynomial 6,[487, 466, 4, 469, 434],⟨areaIndex (0,2,8),true,(30561/200000)⟩⟩,
    ⟨.polynomial 7,[488, 463, 34, 470, 22],⟨areaIndex (2,3,5),true,(215577/1000000)⟩⟩, ⟨.polynomial 39,[489, 9, 32, 471, 23],⟨areaIndex (2,3,1),true,(87041/500000)⟩⟩,
    ⟨.polynomial 48,[400, 26, 11, 34, 432],⟨areaIndex (3,4,7),true,(312623/1000000)⟩⟩, ⟨.polynomial 32,[13, 26, 468, 11, 434],⟨areaIndex (3,1,9),true,(197653/500000)⟩⟩,
    ⟨.polynomial 33,[8, 457, 19, 469, 435],⟨areaIndex (0,4,9),true,(3991/25000)⟩⟩, ⟨.polynomial 9,[485, 459, 7, 461, 21],⟨areaIndex (0,4,6),true,(3106/15625)⟩⟩,
    ⟨.polynomial 34,[8, 403, 21, 13, 445],⟨areaIndex (4,7,8),true,(48431/250000)⟩⟩, ⟨.polynomial 10,[12, 470, 483, 6, 440],⟨areaIndex (0,3,5),true,(56263/200000)⟩⟩,
    ⟨.polynomial 11,[0, 459, 484, 472, 438],⟨areaIndex (0,5,6),true,(120593/1000000)⟩⟩, ⟨.polynomial 45,[1, 37, 486, 472, 446],⟨areaIndex (3,5,7),true,(12193/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12193/62500)⟩, ⟨areaIndex (0,5,6),true,(120593/1000000)⟩, ⟨areaIndex (0,3,5),true,(56263/200000)⟩,
    ⟨areaIndex (4,7,8),true,(48431/250000)⟩, ⟨areaIndex (0,4,6),true,(3106/15625)⟩, ⟨areaIndex (0,4,9),true,(3991/25000)⟩,
    ⟨areaIndex (3,1,9),true,(197653/500000)⟩, ⟨areaIndex (3,4,7),true,(312623/1000000)⟩, ⟨areaIndex (2,3,1),true,(87041/500000)⟩,
    ⟨areaIndex (2,3,5),true,(215577/1000000)⟩, ⟨areaIndex (0,2,8),true,(30561/200000)⟩, ⟨areaIndex (0,6,7),true,(113/1000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 12,[496, 20, 490, 8, 444],⟨areaIndex (0,3,1),true,(2343/12500)⟩⟩, ⟨.polynomial 13,[0, 18, 491, 473, 443],⟨areaIndex (0,1,7),true,(4973/40000)⟩⟩,
    ⟨.polynomial 14,[489, 19, 0, 470, 29],⟨areaIndex (5,1,7),true,(155051/1000000)⟩⟩, ⟨.polynomial 46,[490, 6, 24, 471, 30],⟨areaIndex (5,7,8),true,(85637/250000)⟩⟩,
    ⟨.polynomial 43,[2, 468, 15, 21, 31],⟨areaIndex (1,6,7),true,(56087/500000)⟩⟩, ⟨.polynomial 15,[15, 478, 491, 485, 448],⟨areaIndex (0,3,8),true,(7613/40000)⟩⟩,
    ⟨.polynomial 15,[38, 449, 492, 486, 479],⟨areaIndex (0,2,8),false,(449439/1000000)⟩⟩, ⟨.polynomial 16,[1, 3, 28, 480, 454],⟨areaIndex (3,7,8),true,(110657/250000)⟩⟩,
    ⟨.polynomial 17,[2, 39, 490, 481, 455],⟨areaIndex (3,8,9),true,(3549/31250)⟩⟩, ⟨.polynomial 17,[456, 446, 491, 482, 40],⟨areaIndex (0,3,8),false,(83499/200000)⟩⟩,
    ⟨.polynomial 20,[483, 465, 1, 6, 448],⟨areaIndex (5,8,9),true,(150103/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[24, 15, 33, 446, 445, 444, 443],⟨areaIndex (0,6,9),true,(256399/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(256399/1000000)⟩, ⟨areaIndex (5,8,9),true,(150103/1000000)⟩, ⟨areaIndex (0,3,8),false,(83499/200000)⟩,
    ⟨areaIndex (3,8,9),true,(3549/31250)⟩, ⟨areaIndex (3,7,8),true,(110657/250000)⟩, ⟨areaIndex (0,2,8),false,(449439/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(7613/40000)⟩, ⟨areaIndex (1,6,7),true,(56087/500000)⟩, ⟨areaIndex (5,7,8),true,(85637/250000)⟩,
    ⟨areaIndex (5,1,7),true,(155051/1000000)⟩, ⟨areaIndex (0,1,7),true,(4973/40000)⟩, ⟨areaIndex (0,3,1),true,(2343/12500)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 24, 33, 447, 446, 445, 444],⟨areaIndex (0,7,9),true,(60927/250000)⟩⟩, ⟨.polynomial 25,[17, 14, 482],⟨areaIndex (0,4,5),true,(412377/1000000)⟩⟩,
    ⟨.polynomial 0,[463, 12, 31],⟨areaIndex (0,4,7),false,(398141/1000000)⟩⟩, ⟨.polynomial 0,[464, 27, 13],⟨areaIndex (4,1,7),false,(220173/500000)⟩⟩,
    ⟨.polynomial 36,[21, 498, 479],⟨areaIndex (0,4,8),true,(8641/25000)⟩⟩, ⟨.polynomial 26,[504, 15, 14],⟨areaIndex (0,5,1),true,(46547/125000)⟩⟩,
    ⟨.polynomial 27,[16, 29, 13],⟨areaIndex (0,1,6),true,(349499/1000000)⟩⟩, ⟨.polynomial 28,[7, 501, 475],⟨areaIndex (0,6,8),true,(442399/1000000)⟩⟩,
    ⟨.polynomial 29,[7, 502, 475],⟨areaIndex (0,7,8),true,(107427/250000)⟩⟩, ⟨.polynomial 49,[28, 493, 38],⟨areaIndex (3,4,1),true,(701623/1000000)⟩⟩,
    ⟨.polynomial 47,[497, 13, 485],⟨areaIndex (3,4,8),true,(18723/62500)⟩⟩, ⟨.polynomial 1,[29, 14, 480],⟨areaIndex (3,1,8),true,(300937/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(300937/500000)⟩, ⟨areaIndex (3,4,8),true,(18723/62500)⟩, ⟨areaIndex (3,4,1),true,(701623/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(107427/250000)⟩, ⟨areaIndex (0,6,8),true,(442399/1000000)⟩, ⟨areaIndex (0,1,6),true,(349499/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(46547/125000)⟩, ⟨areaIndex (0,4,8),true,(8641/25000)⟩, ⟨areaIndex (4,1,7),false,(220173/500000)⟩,
    ⟨areaIndex (0,4,7),false,(398141/1000000)⟩, ⟨areaIndex (0,4,5),true,(412377/1000000)⟩, ⟨areaIndex (0,7,9),true,(60927/250000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 44,[490, 488, 19],⟨areaIndex (4,1,7),true,(149087/500000)⟩⟩, ⟨.polynomial 50,[523, 515, 521, 39, 476],⟨areaIndex (0,2,4),true,(86133/500000)⟩⟩,
    ⟨.polynomial 40,[524, 5, 521, 20, 19],⟨areaIndex (0,3,7),true,(1283/10000)⟩⟩, ⟨.polynomial 3,[523, 513, 37, 9, 473],⟨areaIndex (0,2,5),true,(74189/500000)⟩⟩,
    ⟨.polynomial 30,[27, 11, 22, 518, 474],⟨areaIndex (0,3,4),true,(120269/500000)⟩⟩, ⟨.polynomial 31,[28, 9, 23, 10, 475],⟨areaIndex (0,3,6),true,(182587/1000000)⟩⟩,
    ⟨.polynomial 42,[16, 9, 13, 517, 477],⟨areaIndex (0,4,7),true,(127889/500000)⟩⟩, ⟨.polynomial 38,[32, 10, 518, 11, 478],⟨areaIndex (0,6,7),true,(113581/1000000)⟩⟩,
    ⟨.polynomial 6,[530, 509, 4, 512, 477],⟨areaIndex (0,2,8),true,(3823/25000)⟩⟩, ⟨.polynomial 7,[531, 506, 35, 513, 23],⟨areaIndex (2,3,5),true,(108629/500000)⟩⟩,
    ⟨.polynomial 39,[532, 10, 33, 514, 24],⟨areaIndex (2,3,1),true,(7033/40000)⟩⟩, ⟨.polynomial 48,[443, 27, 12, 35, 475],⟨areaIndex (3,4,7),true,(157429/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(157429/500000)⟩, ⟨areaIndex (2,3,1),true,(7033/40000)⟩, ⟨areaIndex (2,3,5),true,(108629/500000)⟩,
    ⟨areaIndex (0,2,8),true,(3823/25000)⟩, ⟨areaIndex (0,6,7),true,(113581/1000000)⟩, ⟨areaIndex (0,4,7),true,(127889/500000)⟩,
    ⟨areaIndex (0,3,6),true,(182587/1000000)⟩, ⟨areaIndex (0,3,4),true,(120269/500000)⟩, ⟨areaIndex (0,2,5),true,(74189/500000)⟩,
    ⟨areaIndex (0,3,7),true,(1283/10000)⟩, ⟨areaIndex (0,2,4),true,(86133/500000)⟩, ⟨areaIndex (4,1,7),true,(149087/500000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 32,[14, 27, 511, 12, 477],⟨areaIndex (3,1,9),true,(198909/500000)⟩⟩, ⟨.polynomial 51,[11, 12, 6, 515, 486],⟨areaIndex (2,4,7),true,(279639/1000000)⟩⟩,
    ⟨.polynomial 33,[9, 501, 21, 513, 479],⟨areaIndex (0,4,9),true,(79933/500000)⟩⟩, ⟨.polynomial 9,[529, 503, 8, 505, 23],⟨areaIndex (0,4,6),true,(20059/100000)⟩⟩,
    ⟨.polynomial 34,[9, 447, 23, 15, 489],⟨areaIndex (4,7,8),true,(97623/500000)⟩⟩, ⟨.polynomial 10,[13, 514, 527, 7, 484],⟨areaIndex (0,3,5),true,(283109/1000000)⟩⟩,
    ⟨.polynomial 11,[0, 503, 528, 516, 482],⟨areaIndex (0,5,6),true,(60407/500000)⟩⟩, ⟨.polynomial 45,[1, 39, 530, 516, 490],⟨areaIndex (3,5,7),true,(39469/200000)⟩⟩,
    ⟨.polynomial 12,[540, 22, 534, 9, 488],⟨areaIndex (0,3,1),true,(189097/1000000)⟩⟩, ⟨.polynomial 13,[0, 20, 535, 517, 487],⟨areaIndex (0,1,7),true,(125259/1000000)⟩⟩,
    ⟨.polynomial 52,[11, 21, 524, 518, 488],⟨areaIndex (2,1,7),true,(3029/25000)⟩⟩, ⟨.polynomial 14,[534, 22, 1, 515, 32],⟨areaIndex (5,1,7),true,(6297/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(6297/40000)⟩, ⟨areaIndex (2,1,7),true,(3029/25000)⟩, ⟨areaIndex (0,1,7),true,(125259/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(189097/1000000)⟩, ⟨areaIndex (3,5,7),true,(39469/200000)⟩, ⟨areaIndex (0,5,6),true,(60407/500000)⟩,
    ⟨areaIndex (0,3,5),true,(283109/1000000)⟩, ⟨areaIndex (4,7,8),true,(97623/500000)⟩, ⟨areaIndex (0,4,6),true,(20059/100000)⟩,
    ⟨areaIndex (0,4,9),true,(79933/500000)⟩, ⟨areaIndex (2,4,7),true,(279639/1000000)⟩, ⟨areaIndex (3,1,9),true,(198909/500000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 46,[535, 7, 27, 516, 33],⟨areaIndex (5,7,8),true,(346727/1000000)⟩⟩, ⟨.polynomial 43,[3, 513, 17, 24, 34],⟨areaIndex (1,6,7),true,(114321/1000000)⟩⟩,
    ⟨.polynomial 15,[17, 523, 536, 530, 493],⟨areaIndex (0,3,8),true,(95207/500000)⟩⟩, ⟨.polynomial 15,[41, 494, 537, 531, 524],⟨areaIndex (0,2,8),false,(89239/200000)⟩⟩,
    ⟨.polynomial 16,[1, 3, 31, 525, 499],⟨areaIndex (3,7,8),true,(222513/500000)⟩⟩, ⟨.polynomial 17,[2, 42, 535, 526, 500],⟨areaIndex (3,8,9),true,(56889/500000)⟩⟩,
    ⟨.polynomial 17,[501, 491, 536, 527, 43],⟨areaIndex (0,3,8),false,(415183/1000000)⟩⟩, ⟨.polynomial 20,[528, 510, 1, 6, 493],⟨areaIndex (5,8,9),true,(75449/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[26, 16, 36, 491, 490, 489, 488],⟨areaIndex (0,6,9),true,(129177/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[30, 26, 36, 492, 491, 490, 489],⟨areaIndex (0,7,9),true,(61317/250000)⟩⟩,
    ⟨.polynomial 25,[18, 15, 527],⟨areaIndex (0,4,5),true,(103601/250000)⟩⟩, ⟨.polynomial 0,[508, 13, 34],⟨areaIndex (0,4,7),false,(395033/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(395033/1000000)⟩, ⟨areaIndex (0,4,5),true,(103601/250000)⟩, ⟨areaIndex (0,7,9),true,(61317/250000)⟩,
    ⟨areaIndex (0,6,9),true,(129177/500000)⟩, ⟨areaIndex (5,8,9),true,(75449/500000)⟩, ⟨areaIndex (0,3,8),false,(415183/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(56889/500000)⟩, ⟨areaIndex (3,7,8),true,(222513/500000)⟩, ⟨areaIndex (0,2,8),false,(89239/200000)⟩,
    ⟨areaIndex (0,3,8),true,(95207/500000)⟩, ⟨areaIndex (1,6,7),true,(114321/1000000)⟩, ⟨areaIndex (5,7,8),true,(346727/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 0,[509, 29, 14],⟨areaIndex (4,1,7),false,(437429/1000000)⟩⟩, ⟨.polynomial 36,[22, 543, 524],⟨areaIndex (0,4,8),true,(172933/500000)⟩⟩,
    ⟨.polynomial 26,[549, 16, 14],⟨areaIndex (0,5,1),true,(93921/250000)⟩⟩, ⟨.polynomial 27,[17, 31, 13],⟨areaIndex (0,1,6),true,(353161/1000000)⟩⟩,
    ⟨.polynomial 28,[7, 546, 520],⟨areaIndex (0,6,8),true,(222177/500000)⟩⟩, ⟨.polynomial 29,[7, 547, 520],⟨areaIndex (0,7,8),true,(107817/250000)⟩⟩,
    ⟨.polynomial 53,[28, 19, 41],⟨areaIndex (2,4,1),true,(698973/1000000)⟩⟩, ⟨.polynomial 49,[31, 539, 42],⟨areaIndex (3,4,1),true,(44127/62500)⟩⟩,
    ⟨.polynomial 47,[543, 14, 531],⟨areaIndex (3,4,8),true,(149889/500000)⟩⟩, ⟨.polynomial 1,[32, 15, 526],⟨areaIndex (3,1,8),true,(151149/250000)⟩⟩,
    ⟨.polynomial 44,[536, 534, 20],⟨areaIndex (4,1,7),true,(300321/1000000)⟩⟩, ⟨.polynomial 50,[569, 561, 567, 42, 522],⟨areaIndex (0,2,4),true,(5387/31250)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(5387/31250)⟩, ⟨areaIndex (4,1,7),true,(300321/1000000)⟩, ⟨areaIndex (3,1,8),true,(151149/250000)⟩,
    ⟨areaIndex (3,4,8),true,(149889/500000)⟩, ⟨areaIndex (3,4,1),true,(44127/62500)⟩, ⟨areaIndex (2,4,1),true,(698973/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(107817/250000)⟩, ⟨areaIndex (0,6,8),true,(222177/500000)⟩, ⟨areaIndex (0,1,6),true,(353161/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(93921/250000)⟩, ⟨areaIndex (0,4,8),true,(172933/500000)⟩, ⟨areaIndex (4,1,7),false,(437429/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 40,[570, 6, 567, 21, 20],⟨areaIndex (0,3,7),true,(16197/125000)⟩⟩, ⟨.polynomial 3,[569, 559, 40, 10, 519],⟨areaIndex (0,2,5),true,(149049/1000000)⟩⟩,
    ⟨.polynomial 30,[29, 12, 23, 564, 520],⟨areaIndex (0,3,4),true,(48273/200000)⟩⟩, ⟨.polynomial 31,[30, 10, 24, 11, 521],⟨areaIndex (0,3,6),true,(23103/125000)⟩⟩,
    ⟨.polynomial 42,[17, 10, 14, 563, 523],⟨areaIndex (0,4,7),true,(128829/500000)⟩⟩, ⟨.polynomial 38,[34, 11, 564, 12, 524],⟨areaIndex (0,6,7),true,(2283/20000)⟩⟩,
    ⟨.polynomial 6,[576, 555, 4, 558, 523],⟨areaIndex (0,2,8),true,(76521/500000)⟩⟩, ⟨.polynomial 7,[577, 552, 37, 559, 24],⟨areaIndex (2,3,5),true,(21887/100000)⟩⟩,
    ⟨.polynomial 39,[578, 10, 35, 560, 25],⟨areaIndex (2,3,1),true,(35557/200000)⟩⟩, ⟨.polynomial 48,[489, 28, 12, 37, 521],⟨areaIndex (3,4,7),true,(317097/1000000)⟩⟩,
    ⟨.polynomial 32,[14, 28, 557, 12, 523],⟨areaIndex (3,1,9),true,(25029/62500)⟩⟩, ⟨.polynomial 51,[11, 12, 6, 16, 532],⟨areaIndex (2,4,7),true,(141647/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(141647/500000)⟩, ⟨areaIndex (3,1,9),true,(25029/62500)⟩, ⟨areaIndex (3,4,7),true,(317097/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(35557/200000)⟩, ⟨areaIndex (2,3,5),true,(21887/100000)⟩, ⟨areaIndex (0,2,8),true,(76521/500000)⟩,
    ⟨areaIndex (0,6,7),true,(2283/20000)⟩, ⟨areaIndex (0,4,7),true,(128829/500000)⟩, ⟨areaIndex (0,3,6),true,(23103/125000)⟩,
    ⟨areaIndex (0,3,4),true,(48273/200000)⟩, ⟨areaIndex (0,2,5),true,(149049/1000000)⟩, ⟨areaIndex (0,3,7),true,(16197/125000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 33,[9, 547, 22, 559, 525],⟨areaIndex (0,4,9),true,(160153/1000000)⟩⟩, ⟨.polynomial 9,[575, 549, 8, 551, 24],⟨areaIndex (0,4,6),true,(25291/125000)⟩⟩,
    ⟨.polynomial 34,[9, 493, 24, 15, 535],⟨areaIndex (4,7,8),true,(98373/500000)⟩⟩, ⟨.polynomial 54,[19, 551, 5, 553, 26],⟨areaIndex (3,4,6),true,(217523/1000000)⟩⟩,
    ⟨.polynomial 10,[14, 561, 574, 8, 531],⟨areaIndex (0,3,5),true,(284877/1000000)⟩⟩, ⟨.polynomial 11,[0, 550, 575, 563, 529],⟨areaIndex (0,5,6),true,(121033/1000000)⟩⟩,
    ⟨.polynomial 45,[1, 41, 577, 563, 537],⟨areaIndex (3,5,7),true,(199539/1000000)⟩⟩, ⟨.polynomial 12,[587, 23, 581, 10, 535],⟨areaIndex (0,3,1),true,(47721/250000)⟩⟩,
    ⟨.polynomial 13,[0, 21, 582, 564, 534],⟨areaIndex (0,1,7),true,(25247/200000)⟩⟩, ⟨.polynomial 52,[12, 22, 26, 565, 535],⟨areaIndex (2,1,7),true,(122639/1000000)⟩⟩,
    ⟨.polynomial 14,[581, 23, 1, 562, 34],⟨areaIndex (5,1,7),true,(79929/500000)⟩⟩, ⟨.polynomial 46,[582, 8, 29, 563, 35],⟨areaIndex (5,7,8),true,(35091/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(35091/100000)⟩, ⟨areaIndex (5,1,7),true,(79929/500000)⟩, ⟨areaIndex (2,1,7),true,(122639/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(25247/200000)⟩, ⟨areaIndex (0,3,1),true,(47721/250000)⟩, ⟨areaIndex (3,5,7),true,(199539/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(121033/1000000)⟩, ⟨areaIndex (0,3,5),true,(284877/1000000)⟩, ⟨areaIndex (3,4,6),true,(217523/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(98373/500000)⟩, ⟨areaIndex (0,4,6),true,(25291/125000)⟩, ⟨areaIndex (0,4,9),true,(160153/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 43,[3, 560, 18, 25, 36],⟨areaIndex (1,6,7),true,(233/2000)⟩⟩, ⟨.polynomial 15,[18, 570, 583, 577, 540],⟨areaIndex (0,3,8),true,(47627/250000)⟩⟩,
    ⟨.polynomial 15,[43, 541, 584, 578, 571],⟨areaIndex (0,2,8),false,(443209/1000000)⟩⟩, ⟨.polynomial 16,[1, 3, 33, 572, 546],⟨areaIndex (3,7,8),true,(223681/500000)⟩⟩,
    ⟨.polynomial 17,[2, 44, 582, 573, 547],⟨areaIndex (3,8,9),true,(5699/50000)⟩⟩, ⟨.polynomial 17,[548, 538, 583, 574, 45],⟨areaIndex (0,3,8),false,(103249/250000)⟩⟩,
    ⟨.polynomial 20,[575, 557, 1, 6, 540],⟨areaIndex (5,8,9),true,(151691/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[27, 17, 38, 538, 537, 536, 535],⟨areaIndex (0,6,9),true,(130189/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 27, 38, 539, 538, 537, 536],⟨areaIndex (0,7,9),true,(246787/1000000)⟩⟩, ⟨.polynomial 25,[19, 15, 574],⟨areaIndex (0,4,5),true,(416361/1000000)⟩⟩,
    ⟨.polynomial 0,[555, 13, 35],⟨areaIndex (0,4,7),false,(39191/100000)⟩⟩, ⟨.polynomial 0,[556, 30, 14],⟨areaIndex (4,1,7),false,(434573/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,1,7),false,(434573/1000000)⟩, ⟨areaIndex (0,4,7),false,(39191/100000)⟩, ⟨areaIndex (0,4,5),true,(416361/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(246787/1000000)⟩, ⟨areaIndex (0,6,9),true,(130189/500000)⟩, ⟨areaIndex (5,8,9),true,(151691/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(103249/250000)⟩, ⟨areaIndex (3,8,9),true,(5699/50000)⟩, ⟨areaIndex (3,7,8),true,(223681/500000)⟩,
    ⟨areaIndex (0,2,8),false,(443209/1000000)⟩, ⟨areaIndex (0,3,8),true,(47627/250000)⟩, ⟨areaIndex (1,6,7),true,(233/2000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 36,[23, 590, 571],⟨areaIndex (0,4,8),true,(346153/1000000)⟩⟩, ⟨.polynomial 26,[596, 16, 14],⟨areaIndex (0,5,1),true,(379093/1000000)⟩⟩,
    ⟨.polynomial 27,[17, 32, 13],⟨areaIndex (0,1,6),true,(71377/200000)⟩⟩, ⟨.polynomial 28,[7, 593, 567],⟨areaIndex (0,6,8),true,(223189/500000)⟩⟩,
    ⟨.polynomial 29,[7, 594, 567],⟨areaIndex (0,7,8),true,(432787/1000000)⟩⟩, ⟨.polynomial 53,[29, 19, 42],⟨areaIndex (2,4,1),true,(353127/500000)⟩⟩,
    ⟨.polynomial 55,[26, 588, 583],⟨areaIndex (3,4,5),true,(403523/1000000)⟩⟩, ⟨.polynomial 49,[33, 587, 44],⟨areaIndex (3,4,1),true,(355209/500000)⟩⟩,
    ⟨.polynomial 47,[591, 15, 579],⟨areaIndex (3,4,8),true,(14999/50000)⟩⟩, ⟨.polynomial 1,[34, 16, 574],⟨areaIndex (3,1,8),true,(151861/250000)⟩⟩,
    ⟨.polynomial 44,[584, 582, 21],⟨areaIndex (4,1,7),true,(121/400)⟩⟩, ⟨.polynomial 50,[617, 609, 615, 44, 570],⟨areaIndex (0,2,4),true,(172537/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(172537/1000000)⟩, ⟨areaIndex (4,1,7),true,(121/400)⟩, ⟨areaIndex (3,1,8),true,(151861/250000)⟩,
    ⟨areaIndex (3,4,8),true,(14999/50000)⟩, ⟨areaIndex (3,4,1),true,(355209/500000)⟩, ⟨areaIndex (3,4,5),true,(403523/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(353127/500000)⟩, ⟨areaIndex (0,7,8),true,(432787/1000000)⟩, ⟨areaIndex (0,6,8),true,(223189/500000)⟩,
    ⟨areaIndex (0,1,6),true,(71377/200000)⟩, ⟨areaIndex (0,5,1),true,(379093/1000000)⟩, ⟨areaIndex (0,4,8),true,(346153/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 40,[618, 7, 615, 22, 21],⟨areaIndex (0,3,7),true,(32697/250000)⟩⟩, ⟨.polynomial 3,[617, 607, 42, 11, 567],⟨areaIndex (0,2,5),true,(74871/500000)⟩⟩,
    ⟨.polynomial 30,[30, 13, 24, 612, 568],⟨areaIndex (0,3,4),true,(242267/1000000)⟩⟩, ⟨.polynomial 31,[31, 11, 25, 12, 569],⟨areaIndex (0,3,6),true,(93587/500000)⟩⟩,
    ⟨.polynomial 42,[18, 11, 15, 611, 571],⟨areaIndex (0,4,7),true,(51899/200000)⟩⟩, ⟨.polynomial 38,[35, 12, 612, 13, 572],⟨areaIndex (0,6,7),true,(717/6250)⟩⟩,
    ⟨.polynomial 6,[624, 603, 4, 606, 571],⟨areaIndex (0,2,8),true,(9573/62500)⟩⟩, ⟨.polynomial 7,[625, 600, 38, 607, 25],⟨areaIndex (2,3,5),true,(220427/1000000)⟩⟩,
    ⟨.polynomial 39,[626, 10, 36, 608, 26],⟨areaIndex (2,3,1),true,(17977/100000)⟩⟩, ⟨.polynomial 48,[14, 29, 12, 38, 569],⟨areaIndex (3,4,7),true,(79897/250000)⟩⟩,
    ⟨.polynomial 32,[14, 29, 605, 12, 571],⟨areaIndex (3,1,9),true,(129/320)⟩⟩, ⟨.polynomial 51,[11, 12, 6, 17, 580],⟨areaIndex (2,4,7),true,(143843/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(143843/500000)⟩, ⟨areaIndex (3,1,9),true,(129/320)⟩, ⟨areaIndex (3,4,7),true,(79897/250000)⟩,
    ⟨areaIndex (2,3,1),true,(17977/100000)⟩, ⟨areaIndex (2,3,5),true,(220427/1000000)⟩, ⟨areaIndex (0,2,8),true,(9573/62500)⟩,
    ⟨areaIndex (0,6,7),true,(717/6250)⟩, ⟨areaIndex (0,4,7),true,(51899/200000)⟩, ⟨areaIndex (0,3,6),true,(93587/500000)⟩,
    ⟨areaIndex (0,3,4),true,(242267/1000000)⟩, ⟨areaIndex (0,2,5),true,(74871/500000)⟩, ⟨areaIndex (0,3,7),true,(32697/250000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 33,[9, 595, 23, 607, 573],⟨areaIndex (0,4,9),true,(80239/500000)⟩⟩, ⟨.polynomial 9,[623, 597, 8, 599, 25],⟨areaIndex (0,4,6),true,(4081/20000)⟩⟩,
    ⟨.polynomial 34,[9, 541, 25, 15, 583],⟨areaIndex (4,7,8),true,(19827/100000)⟩⟩, ⟨.polynomial 54,[19, 599, 5, 601, 27],⟨areaIndex (3,4,6),true,(27553/125000)⟩⟩,
    ⟨.polynomial 10,[14, 609, 622, 8, 579],⟨areaIndex (0,3,5),true,(286619/1000000)⟩⟩, ⟨.polynomial 11,[0, 598, 623, 611, 577],⟨areaIndex (0,5,6),true,(3789/31250)⟩⟩,
    ⟨.polynomial 45,[1, 42, 625, 611, 585],⟨areaIndex (3,5,7),true,(100871/500000)⟩⟩, ⟨.polynomial 12,[635, 23, 629, 10, 583],⟨areaIndex (0,3,1),true,(192687/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 21, 630, 612, 582],⟨areaIndex (0,1,7),true,(127231/1000000)⟩⟩, ⟨.polynomial 52,[12, 22, 27, 613, 583],⟨areaIndex (2,1,7),true,(31091/250000)⟩⟩,
    ⟨.polynomial 14,[629, 23, 1, 610, 35],⟨areaIndex (5,1,7),true,(81179/500000)⟩⟩, ⟨.polynomial 46,[630, 8, 30, 611, 36],⟨areaIndex (5,7,8),true,(355149/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(355149/1000000)⟩, ⟨areaIndex (5,1,7),true,(81179/500000)⟩, ⟨areaIndex (2,1,7),true,(31091/250000)⟩,
    ⟨areaIndex (0,1,7),true,(127231/1000000)⟩, ⟨areaIndex (0,3,1),true,(192687/1000000)⟩, ⟨areaIndex (3,5,7),true,(100871/500000)⟩,
    ⟨areaIndex (0,5,6),true,(3789/31250)⟩, ⟨areaIndex (0,3,5),true,(286619/1000000)⟩, ⟨areaIndex (3,4,6),true,(27553/125000)⟩,
    ⟨areaIndex (4,7,8),true,(19827/100000)⟩, ⟨areaIndex (0,4,6),true,(4081/20000)⟩, ⟨areaIndex (0,4,9),true,(80239/500000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 43,[3, 608, 18, 25, 37],⟨areaIndex (1,6,7),true,(118739/1000000)⟩⟩, ⟨.polynomial 15,[18, 618, 631, 625, 588],⟨areaIndex (0,3,8),true,(95303/500000)⟩⟩,
    ⟨.polynomial 15,[44, 589, 632, 626, 619],⟨areaIndex (0,2,8),false,(6881/15625)⟩⟩, ⟨.polynomial 16,[1, 3, 34, 620, 594],⟨areaIndex (3,7,8),true,(5621/12500)⟩⟩,
    ⟨.polynomial 17,[2, 45, 630, 621, 595],⟨areaIndex (3,8,9),true,(114183/1000000)⟩⟩, ⟨.polynomial 17,[596, 586, 631, 622, 46],⟨areaIndex (0,3,8),false,(410837/1000000)⟩⟩,
    ⟨.polynomial 20,[623, 605, 1, 6, 588],⟨areaIndex (5,8,9),true,(152497/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[27, 17, 39, 586, 585, 584, 583],⟨areaIndex (0,6,9),true,(65617/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 27, 39, 587, 586, 585, 584],⟨areaIndex (0,7,9),true,(248253/1000000)⟩⟩, ⟨.polynomial 25,[19, 15, 622],⟨areaIndex (0,4,5),true,(209149/500000)⟩⟩,
    ⟨.polynomial 0,[603, 13, 35],⟨areaIndex (0,4,7),false,(77747/200000)⟩⟩, ⟨.polynomial 0,[604, 30, 14],⟨areaIndex (4,1,7),false,(21587/50000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,1,7),false,(21587/50000)⟩, ⟨areaIndex (0,4,7),false,(77747/200000)⟩, ⟨areaIndex (0,4,5),true,(209149/500000)⟩,
    ⟨areaIndex (0,7,9),true,(248253/1000000)⟩, ⟨areaIndex (0,6,9),true,(65617/250000)⟩, ⟨areaIndex (5,8,9),true,(152497/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(410837/1000000)⟩, ⟨areaIndex (3,8,9),true,(114183/1000000)⟩, ⟨areaIndex (3,7,8),true,(5621/12500)⟩,
    ⟨areaIndex (0,2,8),false,(6881/15625)⟩, ⟨areaIndex (0,3,8),true,(95303/500000)⟩, ⟨areaIndex (1,6,7),true,(118739/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 36,[23, 638, 619],⟨areaIndex (0,4,8),true,(173239/500000)⟩⟩, ⟨.polynomial 26,[644, 16, 14],⟨areaIndex (0,5,1),true,(382589/1000000)⟩⟩,
    ⟨.polynomial 27,[17, 32, 13],⟨areaIndex (0,1,6),true,(36069/100000)⟩⟩, ⟨.polynomial 28,[7, 641, 615],⟨areaIndex (0,6,8),true,(112117/250000)⟩⟩,
    ⟨.polynomial 29,[7, 642, 615],⟨areaIndex (0,7,8),true,(434253/1000000)⟩⟩, ⟨.polynomial 53,[29, 19, 42],⟨areaIndex (2,4,1),true,(14291/20000)⟩⟩,
    ⟨.polynomial 55,[26, 636, 631],⟨areaIndex (3,4,5),true,(50803/125000)⟩⟩, ⟨.polynomial 49,[33, 635, 44],⟨areaIndex (3,4,1),true,(44693/62500)⟩⟩,
    ⟨.polynomial 47,[639, 15, 627],⟨areaIndex (3,4,8),true,(300183/1000000)⟩⟩, ⟨.polynomial 1,[34, 16, 622],⟨areaIndex (3,1,8),true,(152577/250000)⟩⟩,
    ⟨.polynomial 44,[632, 630, 21],⟨areaIndex (4,1,7),true,(304739/1000000)⟩⟩, ⟨.polynomial 50,[665, 657, 663, 44, 618],⟨areaIndex (0,2,4),true,(172703/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(172703/1000000)⟩, ⟨areaIndex (4,1,7),true,(304739/1000000)⟩, ⟨areaIndex (3,1,8),true,(152577/250000)⟩,
    ⟨areaIndex (3,4,8),true,(300183/1000000)⟩, ⟨areaIndex (3,4,1),true,(44693/62500)⟩, ⟨areaIndex (3,4,5),true,(50803/125000)⟩,
    ⟨areaIndex (2,4,1),true,(14291/20000)⟩, ⟨areaIndex (0,7,8),true,(434253/1000000)⟩, ⟨areaIndex (0,6,8),true,(112117/250000)⟩,
    ⟨areaIndex (0,1,6),true,(36069/100000)⟩, ⟨areaIndex (0,5,1),true,(382589/1000000)⟩, ⟨areaIndex (0,4,8),true,(173239/500000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 40,[666, 7, 663, 22, 21],⟨areaIndex (0,3,7),true,(131957/1000000)⟩⟩, ⟨.polynomial 3,[665, 655, 42, 11, 615],⟨areaIndex (0,2,5),true,(30091/200000)⟩⟩,
    ⟨.polynomial 30,[30, 13, 24, 660, 616],⟨areaIndex (0,3,4),true,(243189/1000000)⟩⟩, ⟨.polynomial 31,[31, 11, 25, 12, 617],⟨areaIndex (0,3,6),true,(94789/500000)⟩⟩,
    ⟨.polynomial 42,[18, 11, 15, 659, 619],⟨areaIndex (0,4,7),true,(52261/200000)⟩⟩, ⟨.polynomial 38,[35, 12, 660, 13, 620],⟨areaIndex (0,6,7),true,(14411/125000)⟩⟩,
    ⟨.polynomial 6,[672, 651, 4, 654, 619],⟨areaIndex (0,2,8),true,(153297/1000000)⟩⟩, ⟨.polynomial 7,[673, 648, 38, 655, 25],⟨areaIndex (2,3,5),true,(221979/1000000)⟩⟩,
    ⟨.polynomial 39,[674, 10, 36, 656, 26],⟨areaIndex (2,3,1),true,(181771/1000000)⟩⟩, ⟨.polynomial 48,[14, 29, 12, 38, 617],⟨areaIndex (3,4,7),true,(323499/1000000)⟩⟩,
    ⟨.polynomial 32,[14, 29, 653, 12, 619],⟨areaIndex (3,1,9),true,(405893/1000000)⟩⟩, ⟨.polynomial 51,[11, 12, 6, 17, 628],⟨areaIndex (2,4,7),true,(292431/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(292431/1000000)⟩, ⟨areaIndex (3,1,9),true,(405893/1000000)⟩, ⟨areaIndex (3,4,7),true,(323499/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(181771/1000000)⟩, ⟨areaIndex (2,3,5),true,(221979/1000000)⟩, ⟨areaIndex (0,2,8),true,(153297/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(14411/125000)⟩, ⟨areaIndex (0,4,7),true,(52261/200000)⟩, ⟨areaIndex (0,3,6),true,(94789/500000)⟩,
    ⟨areaIndex (0,3,4),true,(243189/1000000)⟩, ⟨areaIndex (0,2,5),true,(30091/200000)⟩, ⟨areaIndex (0,3,7),true,(131957/1000000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 33,[9, 643, 23, 655, 621],⟨areaIndex (0,4,9),true,(80409/500000)⟩⟩, ⟨.polynomial 9,[671, 645, 8, 647, 25],⟨areaIndex (0,4,6),true,(205779/1000000)⟩⟩,
    ⟨.polynomial 34,[9, 589, 25, 15, 631],⟨areaIndex (4,7,8),true,(199829/1000000)⟩⟩, ⟨.polynomial 54,[19, 647, 5, 649, 27],⟨areaIndex (3,4,6),true,(223719/1000000)⟩⟩,
    ⟨.polynomial 10,[14, 657, 670, 8, 627],⟨areaIndex (0,3,5),true,(288373/1000000)⟩⟩, ⟨.polynomial 11,[0, 646, 671, 659, 625],⟨areaIndex (0,5,6),true,(24293/200000)⟩⟩,
    ⟨.polynomial 45,[1, 42, 673, 659, 633],⟨areaIndex (3,5,7),true,(50997/250000)⟩⟩, ⟨.polynomial 12,[683, 23, 677, 10, 631],⟨areaIndex (0,3,1),true,(6079/31250)⟩⟩,
    ⟨.polynomial 13,[0, 21, 678, 660, 630],⟨areaIndex (0,1,7),true,(128259/1000000)⟩⟩, ⟨.polynomial 52,[12, 22, 27, 661, 631],⟨areaIndex (2,1,7),true,(31553/250000)⟩⟩,
    ⟨.polynomial 14,[677, 23, 1, 658, 35],⟨areaIndex (5,1,7),true,(82479/500000)⟩⟩, ⟨.polynomial 46,[678, 8, 30, 659, 36],⟨areaIndex (5,7,8),true,(14379/40000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(14379/40000)⟩, ⟨areaIndex (5,1,7),true,(82479/500000)⟩, ⟨areaIndex (2,1,7),true,(31553/250000)⟩,
    ⟨areaIndex (0,1,7),true,(128259/1000000)⟩, ⟨areaIndex (0,3,1),true,(6079/31250)⟩, ⟨areaIndex (3,5,7),true,(50997/250000)⟩,
    ⟨areaIndex (0,5,6),true,(24293/200000)⟩, ⟨areaIndex (0,3,5),true,(288373/1000000)⟩, ⟨areaIndex (3,4,6),true,(223719/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(199829/1000000)⟩, ⟨areaIndex (0,4,6),true,(205779/1000000)⟩, ⟨areaIndex (0,4,9),true,(80409/500000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 43,[3, 656, 18, 25, 37],⟨areaIndex (1,6,7),true,(121061/1000000)⟩⟩, ⟨.polynomial 15,[18, 666, 679, 673, 636],⟨areaIndex (0,3,8),true,(95353/500000)⟩⟩,
    ⟨.polynomial 16,[0, 2, 33, 667, 641],⟨areaIndex (3,7,8),true,(225987/500000)⟩⟩, ⟨.polynomial 17,[1, 44, 677, 668, 642],⟨areaIndex (3,8,9),true,(114389/1000000)⟩⟩,
    ⟨.polynomial 17,[643, 633, 678, 669, 45],⟨areaIndex (0,3,8),false,(204333/500000)⟩⟩, ⟨.polynomial 56,[40, 5, 36, 664, 644],⟨areaIndex (4,7,8),true,(100759/500000)⟩⟩,
    ⟨.polynomial 20,[671, 653, 2, 6, 636],⟨areaIndex (5,8,9),true,(153321/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[27, 17, 39, 634, 633, 632, 631],⟨areaIndex (0,6,9),true,(132301/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 27, 39, 635, 634, 633, 632],⟨areaIndex (0,7,9),true,(124839/500000)⟩⟩, ⟨.polynomial 25,[19, 15, 670],⟨areaIndex (0,4,5),true,(105061/250000)⟩⟩,
    ⟨.polynomial 0,[29, 13, 35],⟨areaIndex (0,4,1),true,(694303/1000000)⟩⟩, ⟨.polynomial 0,[652, 14, 36],⟨areaIndex (0,4,7),false,(96367/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(96367/250000)⟩, ⟨areaIndex (0,4,1),true,(694303/1000000)⟩, ⟨areaIndex (0,4,5),true,(105061/250000)⟩,
    ⟨areaIndex (0,7,9),true,(124839/500000)⟩, ⟨areaIndex (0,6,9),true,(132301/500000)⟩, ⟨areaIndex (5,8,9),true,(153321/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(100759/500000)⟩, ⟨areaIndex (0,3,8),false,(204333/500000)⟩, ⟨areaIndex (3,8,9),true,(114389/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(225987/500000)⟩, ⟨areaIndex (0,3,8),true,(95353/500000)⟩, ⟨areaIndex (1,6,7),true,(121061/1000000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 0,[653, 31, 15],⟨areaIndex (4,1,7),false,(214451/500000)⟩⟩, ⟨.polynomial 36,[24, 687, 668],⟨areaIndex (0,4,8),true,(173409/500000)⟩⟩,
    ⟨.polynomial 26,[693, 17, 15],⟨areaIndex (0,5,1),true,(386217/1000000)⟩⟩, ⟨.polynomial 26,[655, 694, 16],⟨areaIndex (0,1,7),false,(246217/1000000)⟩⟩,
    ⟨.polynomial 27,[19, 34, 15],⟨areaIndex (0,1,6),true,(5697/15625)⟩⟩, ⟨.polynomial 28,[9, 691, 665],⟨areaIndex (0,6,8),true,(225301/500000)⟩⟩,
    ⟨.polynomial 29,[9, 692, 665],⟨areaIndex (0,7,8),true,(217839/500000)⟩⟩, ⟨.polynomial 53,[31, 21, 44],⟨areaIndex (2,4,1),true,(361691/500000)⟩⟩,
    ⟨.polynomial 55,[28, 686, 681],⟨areaIndex (3,4,5),true,(409719/1000000)⟩⟩, ⟨.polynomial 49,[35, 685, 46],⟨areaIndex (3,4,1),true,(360619/500000)⟩⟩,
    ⟨.polynomial 49,[656, 686, 47],⟨areaIndex (3,4,7),false,(113533/200000)⟩⟩, ⟨.polynomial 47,[690, 19, 678],⟨areaIndex (3,4,8),true,(300389/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(300389/1000000)⟩, ⟨areaIndex (3,4,7),false,(113533/200000)⟩, ⟨areaIndex (3,4,1),true,(360619/500000)⟩,
    ⟨areaIndex (3,4,5),true,(409719/1000000)⟩, ⟨areaIndex (2,4,1),true,(361691/500000)⟩, ⟨areaIndex (0,7,8),true,(217839/500000)⟩,
    ⟨areaIndex (0,6,8),true,(225301/500000)⟩, ⟨areaIndex (0,1,6),true,(5697/15625)⟩, ⟨areaIndex (0,1,7),false,(246217/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(386217/1000000)⟩, ⟨areaIndex (0,4,8),true,(173409/500000)⟩, ⟨areaIndex (4,1,7),false,(214451/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 1,[37, 20, 673],⟨areaIndex (3,1,8),true,(306641/500000)⟩⟩, ⟨.polynomial 44,[683, 681, 24],⟨areaIndex (4,1,7),true,(307061/1000000)⟩⟩,
    ⟨.polynomial 50,[716, 15, 714, 47, 669],⟨areaIndex (0,2,4),true,(172929/1000000)⟩⟩, ⟨.polynomial 3,[715, 705, 44, 12, 665],⟨areaIndex (0,2,5),true,(75597/500000)⟩⟩,
    ⟨.polynomial 31,[32, 10, 26, 11, 666],⟨areaIndex (0,3,6),true,(192051/1000000)⟩⟩, ⟨.polynomial 57,[33, 10, 27, 32, 667],⟨areaIndex (0,3,7),true,(66717/500000)⟩⟩,
    ⟨.polynomial 42,[20, 11, 16, 709, 669],⟨areaIndex (0,4,7),true,(65777/250000)⟩⟩, ⟨.polynomial 38,[37, 12, 710, 13, 670],⟨areaIndex (0,6,7),true,(115857/1000000)⟩⟩,
    ⟨.polynomial 6,[722, 701, 4, 704, 669],⟨areaIndex (0,2,8),true,(153431/1000000)⟩⟩, ⟨.polynomial 7,[723, 698, 40, 705, 28],⟨areaIndex (2,3,5),true,(111779/500000)⟩⟩,
    ⟨.polynomial 39,[724, 9, 38, 706, 29],⟨areaIndex (2,3,1),true,(183833/1000000)⟩⟩, ⟨.polynomial 58,[39, 11, 33, 13, 666],⟨areaIndex (0,3,4),true,(244931/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(244931/1000000)⟩, ⟨areaIndex (2,3,1),true,(183833/1000000)⟩, ⟨areaIndex (2,3,5),true,(111779/500000)⟩,
    ⟨areaIndex (0,2,8),true,(153431/1000000)⟩, ⟨areaIndex (0,6,7),true,(115857/1000000)⟩, ⟨areaIndex (0,4,7),true,(65777/250000)⟩,
    ⟨areaIndex (0,3,7),true,(66717/500000)⟩, ⟨areaIndex (0,3,6),true,(192051/1000000)⟩, ⟨areaIndex (0,2,5),true,(75597/500000)⟩,
    ⟨areaIndex (0,2,4),true,(172929/1000000)⟩, ⟨areaIndex (4,1,7),true,(307061/1000000)⟩, ⟨areaIndex (3,1,8),true,(306641/500000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 48,[15, 33, 12, 41, 668],⟨areaIndex (3,4,7),true,(32767/100000)⟩⟩, ⟨.polynomial 32,[15, 33, 704, 12, 670],⟨areaIndex (3,1,9),true,(409199/1000000)⟩⟩,
    ⟨.polynomial 51,[11, 12, 7, 18, 679],⟨areaIndex (2,4,7),true,(297419/1000000)⟩⟩, ⟨.polynomial 33,[3, 694, 25, 706, 672],⟨areaIndex (0,4,9),true,(80693/500000)⟩⟩,
    ⟨.polynomial 9,[29, 696, 9, 698, 27],⟨areaIndex (0,4,6),true,(103799/500000)⟩⟩, ⟨.polynomial 54,[19, 697, 4, 699, 28],⟨areaIndex (3,4,6),true,(227437/1000000)⟩⟩,
    ⟨.polynomial 10,[14, 707, 720, 8, 677],⟨areaIndex (0,3,5),true,(36271/125000)⟩⟩, ⟨.polynomial 11,[0, 696, 721, 709, 675],⟨areaIndex (0,5,6),true,(121687/1000000)⟩⟩,
    ⟨.polynomial 45,[1, 44, 723, 709, 683],⟨areaIndex (3,5,7),true,(2063/10000)⟩⟩, ⟨.polynomial 12,[733, 23, 34, 10, 681],⟨areaIndex (0,3,1),true,(196607/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 20, 35, 710, 680],⟨areaIndex (0,1,7),true,(129417/1000000)⟩⟩, ⟨.polynomial 52,[12, 21, 27, 711, 681],⟨areaIndex (2,1,7),true,(32039/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(32039/250000)⟩, ⟨areaIndex (0,1,7),true,(129417/1000000)⟩, ⟨areaIndex (0,3,1),true,(196607/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(2063/10000)⟩, ⟨areaIndex (0,5,6),true,(121687/1000000)⟩, ⟨areaIndex (0,3,5),true,(36271/125000)⟩,
    ⟨areaIndex (3,4,6),true,(227437/1000000)⟩, ⟨areaIndex (0,4,6),true,(103799/500000)⟩, ⟨areaIndex (0,4,9),true,(80693/500000)⟩,
    ⟨areaIndex (2,4,7),true,(297419/1000000)⟩, ⟨areaIndex (3,1,9),true,(409199/1000000)⟩, ⟨areaIndex (3,4,7),true,(32767/100000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 59,[32, 25, 17, 712, 22],⟨areaIndex (0,3,7),false,(75099/200000)⟩⟩, ⟨.polynomial 14,[728, 23, 2, 709, 37],⟨areaIndex (5,1,7),true,(83877/500000)⟩⟩,
    ⟨.polynomial 46,[729, 44, 31, 710, 38],⟨areaIndex (5,7,8),true,(363961/1000000)⟩⟩, ⟨.polynomial 43,[4, 707, 19, 25, 39],⟨areaIndex (1,6,7),true,(61757/500000)⟩⟩,
    ⟨.polynomial 15,[19, 717, 730, 724, 687],⟨areaIndex (0,3,8),true,(19081/100000)⟩⟩, ⟨.polynomial 16,[0, 2, 34, 718, 692],⟨areaIndex (3,7,8),true,(227137/500000)⟩⟩,
    ⟨.polynomial 17,[1, 47, 728, 719, 693],⟨areaIndex (3,8,9),true,(114601/1000000)⟩⟩, ⟨.polynomial 17,[694, 684, 729, 720, 48],⟨areaIndex (0,3,8),false,(406469/1000000)⟩⟩,
    ⟨.polynomial 56,[42, 5, 37, 715, 695],⟨areaIndex (4,7,8),true,(20373/100000)⟩⟩, ⟨.polynomial 20,[722, 704, 2, 6, 687],⟨areaIndex (5,8,9),true,(154177/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[29, 17, 40, 685, 684, 683, 682],⟨areaIndex (0,6,9),true,(53361/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[29, 28, 40, 686, 685, 684, 683],⟨areaIndex (0,7,9),true,(251229/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(251229/1000000)⟩, ⟨areaIndex (0,6,9),true,(53361/200000)⟩, ⟨areaIndex (5,8,9),true,(154177/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(20373/100000)⟩, ⟨areaIndex (0,3,8),false,(406469/1000000)⟩, ⟨areaIndex (3,8,9),true,(114601/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(227137/500000)⟩, ⟨areaIndex (0,3,8),true,(19081/100000)⟩, ⟨areaIndex (1,6,7),true,(61757/500000)⟩,
    ⟨areaIndex (5,7,8),true,(363961/1000000)⟩, ⟨areaIndex (5,1,7),true,(83877/500000)⟩, ⟨areaIndex (0,3,7),false,(75099/200000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 25,[19, 16, 721],⟨areaIndex (0,4,5),true,(84457/200000)⟩⟩, ⟨.polynomial 0,[30, 14, 35],⟨areaIndex (0,4,1),true,(349793/500000)⟩⟩,
    ⟨.polynomial 0,[703, 15, 36],⟨areaIndex (0,4,7),false,(95497/250000)⟩⟩, ⟨.polynomial 0,[704, 32, 16],⟨areaIndex (4,1,7),false,(425941/1000000)⟩⟩,
    ⟨.polynomial 36,[24, 738, 719],⟨areaIndex (0,4,8),true,(173693/500000)⟩⟩, ⟨.polynomial 26,[744, 18, 15],⟨areaIndex (0,5,1),true,(390171/1000000)⟩⟩,
    ⟨.polynomial 26,[706, 745, 16],⟨areaIndex (0,1,7),false,(243421/1000000)⟩⟩, ⟨.polynomial 27,[20, 35, 15],⟨areaIndex (0,1,6),true,(92197/250000)⟩⟩,
    ⟨.polynomial 28,[9, 742, 716],⟨areaIndex (0,6,8),true,(90561/200000)⟩⟩, ⟨.polynomial 29,[9, 743, 716],⟨areaIndex (0,7,8),true,(437229/1000000)⟩⟩,
    ⟨.polynomial 53,[31, 22, 44],⟨areaIndex (2,4,1),true,(183159/250000)⟩⟩, ⟨.polynomial 55,[29, 737, 732],⟨areaIndex (3,4,5),true,(413437/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(413437/1000000)⟩, ⟨areaIndex (2,4,1),true,(183159/250000)⟩, ⟨areaIndex (0,7,8),true,(437229/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(90561/200000)⟩, ⟨areaIndex (0,1,6),true,(92197/250000)⟩, ⟨areaIndex (0,1,7),false,(243421/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(390171/1000000)⟩, ⟨areaIndex (0,4,8),true,(173693/500000)⟩, ⟨areaIndex (4,1,7),false,(425941/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(95497/250000)⟩, ⟨areaIndex (0,4,1),true,(349793/500000)⟩, ⟨areaIndex (0,4,5),true,(84457/200000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 49,[35, 736, 46],⟨areaIndex (3,4,1),true,(727731/1000000)⟩⟩, ⟨.polynomial 49,[707, 737, 47],⟨areaIndex (3,4,7),false,(565343/1000000)⟩⟩,
    ⟨.polynomial 47,[741, 19, 729],⟨areaIndex (3,4,8),true,(300601/1000000)⟩⟩, ⟨.polynomial 1,[37, 20, 724],⟨areaIndex (3,1,8),true,(771/1250)⟩⟩,
    ⟨.polynomial 44,[734, 732, 24],⟨areaIndex (4,1,7),true,(154757/500000)⟩⟩, ⟨.polynomial 50,[767, 15, 765, 41, 720],⟨areaIndex (0,2,4),true,(6969/40000)⟩⟩,
    ⟨.polynomial 40,[768, 8, 765, 25, 29],⟨areaIndex (0,2,8),true,(38887/250000)⟩⟩, ⟨.polynomial 3,[767, 757, 0, 13, 717],⟨areaIndex (0,2,5),true,(9563/62500)⟩⟩,
    ⟨.polynomial 31,[34, 11, 27, 12, 718],⟨areaIndex (0,3,6),true,(97373/500000)⟩⟩, ⟨.polynomial 57,[35, 11, 28, 34, 719],⟨areaIndex (0,3,7),true,(135199/1000000)⟩⟩,
    ⟨.polynomial 42,[21, 12, 17, 761, 721],⟨areaIndex (0,4,7),true,(265059/1000000)⟩⟩, ⟨.polynomial 38,[39, 13, 762, 14, 722],⟨areaIndex (0,6,7),true,(14557/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(14557/125000)⟩, ⟨areaIndex (0,4,7),true,(265059/1000000)⟩, ⟨areaIndex (0,3,7),true,(135199/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(97373/500000)⟩, ⟨areaIndex (0,2,5),true,(9563/62500)⟩, ⟨areaIndex (0,2,8),true,(38887/250000)⟩,
    ⟨areaIndex (0,2,4),true,(6969/40000)⟩, ⟨areaIndex (4,1,7),true,(154757/500000)⟩, ⟨areaIndex (3,1,8),true,(771/1250)⟩,
    ⟨areaIndex (3,4,8),true,(300601/1000000)⟩, ⟨areaIndex (3,4,7),false,(565343/1000000)⟩, ⟨areaIndex (3,4,1),true,(727731/1000000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 7,[774, 749, 41, 756, 28],⟨areaIndex (2,3,5),true,(225177/1000000)⟩⟩, ⟨.polynomial 39,[775, 9, 39, 757, 29],⟨areaIndex (2,3,1),true,(186107/1000000)⟩⟩,
    ⟨.polynomial 58,[40, 11, 33, 13, 717],⟨areaIndex (0,3,4),true,(123703/500000)⟩⟩, ⟨.polynomial 48,[15, 33, 12, 42, 719],⟨areaIndex (3,4,7),true,(6643/20000)⟩⟩,
    ⟨.polynomial 32,[15, 33, 755, 12, 721],⟨areaIndex (3,1,9),true,(412789/1000000)⟩⟩, ⟨.polynomial 51,[11, 12, 6, 18, 730],⟨areaIndex (2,4,7),true,(75787/250000)⟩⟩,
    ⟨.polynomial 33,[3, 745, 25, 757, 723],⟨areaIndex (0,4,9),true,(20277/125000)⟩⟩, ⟨.polynomial 9,[29, 747, 8, 749, 27],⟨areaIndex (0,4,6),true,(10531/50000)⟩⟩,
    ⟨.polynomial 54,[19, 748, 4, 750, 28],⟨areaIndex (3,4,6),true,(115707/500000)⟩⟩, ⟨.polynomial 10,[13, 758, 771, 8, 728],⟨areaIndex (0,3,5),true,(146413/500000)⟩⟩,
    ⟨.polynomial 11,[0, 747, 772, 760, 726],⟨areaIndex (0,5,6),true,(3813/31250)⟩⟩, ⟨.polynomial 45,[1, 44, 774, 760, 734],⟨areaIndex (3,5,7),true,(209073/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(209073/1000000)⟩, ⟨areaIndex (0,5,6),true,(3813/31250)⟩, ⟨areaIndex (0,3,5),true,(146413/500000)⟩,
    ⟨areaIndex (3,4,6),true,(115707/500000)⟩, ⟨areaIndex (0,4,6),true,(10531/50000)⟩, ⟨areaIndex (0,4,9),true,(20277/125000)⟩,
    ⟨areaIndex (2,4,7),true,(75787/250000)⟩, ⟨areaIndex (3,1,9),true,(412789/1000000)⟩, ⟨areaIndex (3,4,7),true,(6643/20000)⟩,
    ⟨areaIndex (0,3,4),true,(123703/500000)⟩, ⟨areaIndex (2,3,1),true,(186107/1000000)⟩, ⟨areaIndex (2,3,5),true,(225177/1000000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 12,[784, 23, 34, 10, 732],⟨areaIndex (0,3,1),true,(199803/1000000)⟩⟩, ⟨.polynomial 13,[0, 20, 35, 761, 731],⟨areaIndex (0,1,7),true,(131451/1000000)⟩⟩,
    ⟨.polynomial 52,[12, 21, 27, 762, 732],⟨areaIndex (2,1,7),true,(130243/1000000)⟩⟩, ⟨.polynomial 59,[32, 25, 16, 763, 22],⟨areaIndex (0,3,7),false,(364979/1000000)⟩⟩,
    ⟨.polynomial 14,[779, 23, 2, 760, 37],⟨areaIndex (5,1,7),true,(34273/200000)⟩⟩, ⟨.polynomial 46,[780, 44, 31, 761, 38],⟨areaIndex (5,7,8),true,(92237/250000)⟩⟩,
    ⟨.polynomial 43,[4, 758, 18, 25, 39],⟨areaIndex (1,6,7),true,(31591/250000)⟩⟩, ⟨.polynomial 15,[24, 768, 781, 775, 738],⟨areaIndex (0,3,8),true,(192449/1000000)⟩⟩,
    ⟨.polynomial 16,[0, 2, 34, 769, 743],⟨areaIndex (3,7,8),true,(45749/100000)⟩⟩, ⟨.polynomial 17,[1, 47, 779, 770, 744],⟨areaIndex (3,8,9),true,(115109/1000000)⟩⟩,
    ⟨.polynomial 17,[745, 735, 780, 771, 48],⟨areaIndex (0,3,8),false,(101053/250000)⟩⟩, ⟨.polynomial 56,[42, 5, 37, 766, 746],⟨areaIndex (4,7,8),true,(8251/40000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(8251/40000)⟩, ⟨areaIndex (0,3,8),false,(101053/250000)⟩, ⟨areaIndex (3,8,9),true,(115109/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(45749/100000)⟩, ⟨areaIndex (0,3,8),true,(192449/1000000)⟩, ⟨areaIndex (1,6,7),true,(31591/250000)⟩,
    ⟨areaIndex (5,7,8),true,(92237/250000)⟩, ⟨areaIndex (5,1,7),true,(34273/200000)⟩, ⟨areaIndex (0,3,7),false,(364979/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(130243/1000000)⟩, ⟨areaIndex (0,1,7),true,(131451/1000000)⟩, ⟨areaIndex (0,3,1),true,(199803/1000000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 20,[773, 755, 2, 6, 738],⟨areaIndex (5,8,9),true,(155279/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[28, 17, 40, 736, 735, 734, 733],⟨areaIndex (0,6,9),true,(53891/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 27, 40, 737, 736, 735, 734],⟨areaIndex (0,7,9),true,(252987/1000000)⟩⟩, ⟨.polynomial 25,[19, 16, 772],⟨areaIndex (0,4,5),true,(106409/250000)⟩⟩,
    ⟨.polynomial 0,[29, 14, 35],⟨areaIndex (0,4,1),true,(88253/125000)⟩⟩, ⟨.polynomial 0,[754, 15, 36],⟨areaIndex (0,4,7),false,(377501/1000000)⟩⟩,
    ⟨.polynomial 0,[755, 31, 16],⟨areaIndex (4,1,7),false,(105489/250000)⟩⟩, ⟨.polynomial 36,[24, 789, 770],⟨areaIndex (0,4,8),true,(43527/125000)⟩⟩,
    ⟨.polynomial 26,[795, 18, 15],⟨areaIndex (0,5,1),true,(49477/125000)⟩⟩, ⟨.polynomial 26,[757, 796, 16],⟨areaIndex (0,1,7),false,(23981/100000)⟩⟩,
    ⟨.polynomial 27,[20, 34, 15],⟨areaIndex (0,1,6),true,(374271/1000000)⟩⟩, ⟨.polynomial 28,[9, 793, 767],⟨areaIndex (0,6,8),true,(91091/200000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(91091/200000)⟩, ⟨areaIndex (0,1,6),true,(374271/1000000)⟩, ⟨areaIndex (0,1,7),false,(23981/100000)⟩,
    ⟨areaIndex (0,5,1),true,(49477/125000)⟩, ⟨areaIndex (0,4,8),true,(43527/125000)⟩, ⟨areaIndex (4,1,7),false,(105489/250000)⟩,
    ⟨areaIndex (0,4,7),false,(377501/1000000)⟩, ⟨areaIndex (0,4,1),true,(88253/125000)⟩, ⟨areaIndex (0,4,5),true,(106409/250000)⟩,
    ⟨areaIndex (0,7,9),true,(252987/1000000)⟩, ⟨areaIndex (0,6,9),true,(53891/200000)⟩, ⟨areaIndex (5,8,9),true,(155279/1000000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
  decide +kernel

def areaSteps62 : List Step :=
  [⟨.polynomial 29,[9, 794, 767],⟨areaIndex (0,7,8),true,(438987/1000000)⟩⟩, ⟨.polynomial 53,[31, 22, 44],⟨areaIndex (2,4,1),true,(148581/200000)⟩⟩,
    ⟨.polynomial 55,[29, 788, 783],⟨areaIndex (3,4,5),true,(208707/500000)⟩⟩, ⟨.polynomial 49,[35, 787, 46],⟨areaIndex (3,4,1),true,(91833/125000)⟩⟩,
    ⟨.polynomial 49,[758, 788, 47],⟨areaIndex (3,4,7),false,(56289/100000)⟩⟩, ⟨.polynomial 47,[792, 19, 780],⟨areaIndex (3,4,8),true,(301109/1000000)⟩⟩,
    ⟨.polynomial 1,[37, 20, 775],⟨areaIndex (3,1,8),true,(310449/500000)⟩⟩, ⟨.polynomial 44,[785, 783, 24],⟨areaIndex (4,1,7),true,(78091/250000)⟩⟩,
    ⟨.polynomial 40,[818, 7, 815, 24, 28],⟨areaIndex (0,2,8),true,(32179/200000)⟩⟩, ⟨.polynomial 60,[817, 13, 0, 16, 767],⟨areaIndex (0,2,4),true,(178357/1000000)⟩⟩,
    ⟨.polynomial 3,[818, 808, 1, 13, 768],⟨areaIndex (0,2,5),true,(156667/1000000)⟩⟩, ⟨.polynomial 31,[34, 11, 27, 12, 769],⟨areaIndex (0,3,6),true,(49797/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(49797/250000)⟩, ⟨areaIndex (0,2,5),true,(156667/1000000)⟩, ⟨areaIndex (0,2,4),true,(178357/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(32179/200000)⟩, ⟨areaIndex (4,1,7),true,(78091/250000)⟩, ⟨areaIndex (3,1,8),true,(310449/500000)⟩,
    ⟨areaIndex (3,4,8),true,(301109/1000000)⟩, ⟨areaIndex (3,4,7),false,(56289/100000)⟩, ⟨areaIndex (3,4,1),true,(91833/125000)⟩,
    ⟨areaIndex (3,4,5),true,(208707/500000)⟩, ⟨areaIndex (2,4,1),true,(148581/200000)⟩, ⟨areaIndex (0,7,8),true,(438987/1000000)⟩] ++ state61

theorem areaSteps62_checked : replay facts clauses state61 areaSteps62 = some state62 := by
  decide +kernel

def areaSteps63 : List Step :=
  [⟨.polynomial 57,[35, 11, 28, 34, 770],⟨areaIndex (0,3,7),true,(138073/1000000)⟩⟩, ⟨.polynomial 42,[21, 12, 17, 812, 772],⟨areaIndex (0,4,7),true,(133929/500000)⟩⟩,
    ⟨.polynomial 38,[39, 13, 813, 14, 773],⟨areaIndex (0,6,7),true,(23439/200000)⟩⟩, ⟨.polynomial 7,[825, 800, 41, 807, 28],⟨areaIndex (2,3,5),true,(113523/500000)⟩⟩,
    ⟨.polynomial 39,[826, 9, 39, 808, 29],⟨areaIndex (2,3,1),true,(23603/125000)⟩⟩, ⟨.polynomial 58,[40, 11, 33, 13, 768],⟨areaIndex (0,3,4),true,(251891/1000000)⟩⟩,
    ⟨.polynomial 48,[15, 33, 12, 42, 770],⟨areaIndex (3,4,7),true,(337587/1000000)⟩⟩, ⟨.polynomial 32,[15, 33, 806, 12, 772],⟨areaIndex (3,1,9),true,(417331/1000000)⟩⟩,
    ⟨.polynomial 51,[10, 12, 6, 18, 781],⟨areaIndex (2,4,7),true,(155599/500000)⟩⟩, ⟨.polynomial 33,[3, 796, 25, 808, 774],⟨areaIndex (0,4,9),true,(32733/200000)⟩⟩,
    ⟨.polynomial 9,[29, 798, 8, 800, 27],⟨areaIndex (0,4,6),true,(42929/200000)⟩⟩, ⟨.polynomial 10,[12, 808, 821, 7, 778],⟨areaIndex (0,3,5),true,(148553/500000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(148553/500000)⟩, ⟨areaIndex (0,4,6),true,(42929/200000)⟩, ⟨areaIndex (0,4,9),true,(32733/200000)⟩,
    ⟨areaIndex (2,4,7),true,(155599/500000)⟩, ⟨areaIndex (3,1,9),true,(417331/1000000)⟩, ⟨areaIndex (3,4,7),true,(337587/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(251891/1000000)⟩, ⟨areaIndex (2,3,1),true,(23603/125000)⟩, ⟨areaIndex (2,3,5),true,(113523/500000)⟩,
    ⟨areaIndex (0,6,7),true,(23439/200000)⟩, ⟨areaIndex (0,4,7),true,(133929/500000)⟩, ⟨areaIndex (0,3,7),true,(138073/1000000)⟩] ++ state62

theorem areaSteps63_checked : replay facts clauses state62 areaSteps63 = some state63 := by
  decide +kernel

def areaSteps64 : List Step :=
  [⟨.polynomial 11,[0, 797, 822, 810, 776],⟨areaIndex (0,5,6),true,(24509/200000)⟩⟩, ⟨.polynomial 12,[833, 21, 32, 8, 781],⟨areaIndex (0,3,1),true,(203601/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 18, 33, 810, 780],⟨areaIndex (0,1,7),true,(133889/1000000)⟩⟩, ⟨.polynomial 52,[10, 19, 25, 811, 781],⟨areaIndex (2,1,7),true,(132661/1000000)⟩⟩,
    ⟨.polynomial 59,[30, 23, 14, 812, 20],⟨areaIndex (0,3,7),false,(352397/1000000)⟩⟩, ⟨.polynomial 14,[828, 21, 2, 809, 35],⟨areaIndex (5,1,7),true,(87953/500000)⟩⟩,
    ⟨.polynomial 46,[829, 42, 29, 810, 36],⟨areaIndex (5,7,8),true,(375259/1000000)⟩⟩, ⟨.polynomial 43,[4, 807, 16, 23, 37],⟨areaIndex (1,6,7),true,(129957/1000000)⟩⟩,
    ⟨.polynomial 15,[23, 817, 830, 824, 787],⟨areaIndex (0,3,8),true,(196589/1000000)⟩⟩, ⟨.polynomial 17,[0, 44, 827, 818, 792],⟨areaIndex (3,8,9),true,(58077/500000)⟩⟩,
    ⟨.polynomial 17,[793, 783, 828, 819, 45],⟨areaIndex (0,3,8),false,(6271/15625)⟩⟩, ⟨.polynomial 56,[39, 4, 34, 814, 794],⟨areaIndex (4,7,8),true,(104767/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104767/500000)⟩, ⟨areaIndex (0,3,8),false,(6271/15625)⟩, ⟨areaIndex (3,8,9),true,(58077/500000)⟩,
    ⟨areaIndex (0,3,8),true,(196589/1000000)⟩, ⟨areaIndex (1,6,7),true,(129957/1000000)⟩, ⟨areaIndex (5,7,8),true,(375259/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(87953/500000)⟩, ⟨areaIndex (0,3,7),false,(352397/1000000)⟩, ⟨areaIndex (2,1,7),true,(132661/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(133889/1000000)⟩, ⟨areaIndex (0,3,1),true,(203601/1000000)⟩, ⟨areaIndex (0,5,6),true,(24509/200000)⟩] ++ state63

theorem areaSteps64_checked : replay facts clauses state63 areaSteps64 = some state64 := by
  decide +kernel

def areaSteps65 : List Step :=
  [⟨.polynomial 20,[821, 803, 2, 5, 786],⟨areaIndex (5,8,9),true,(78451/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[25, 14, 37, 784, 783, 782, 781],⟨areaIndex (0,6,9),true,(136647/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 24, 37, 785, 784, 783, 782],⟨areaIndex (0,7,9),true,(15971/62500)⟩⟩, ⟨.polynomial 25,[16, 14, 820],⟨areaIndex (0,4,5),true,(43019/100000)⟩⟩,
    ⟨.polynomial 0,[26, 13, 32],⟨areaIndex (0,4,1),true,(714111/1000000)⟩⟩, ⟨.polynomial 0,[802, 14, 33],⟨areaIndex (0,4,7),false,(372213/1000000)⟩⟩,
    ⟨.polynomial 0,[803, 28, 15],⟨areaIndex (4,1,7),false,(416719/1000000)⟩⟩, ⟨.polynomial 36,[21, 837, 818],⟨areaIndex (0,4,8),true,(69933/200000)⟩⟩,
    ⟨.polynomial 26,[843, 17, 14],⟨areaIndex (0,5,1),true,(80559/200000)⟩⟩, ⟨.polynomial 26,[805, 844, 15],⟨areaIndex (0,1,7),false,(235269/1000000)⟩⟩,
    ⟨.polynomial 27,[19, 31, 14],⟨areaIndex (0,1,6),true,(381041/1000000)⟩⟩, ⟨.polynomial 28,[9, 841, 815],⟨areaIndex (0,6,8),true,(229647/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(229647/500000)⟩, ⟨areaIndex (0,1,6),true,(381041/1000000)⟩, ⟨areaIndex (0,1,7),false,(235269/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(80559/200000)⟩, ⟨areaIndex (0,4,8),true,(69933/200000)⟩, ⟨areaIndex (4,1,7),false,(416719/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(372213/1000000)⟩, ⟨areaIndex (0,4,1),true,(714111/1000000)⟩, ⟨areaIndex (0,4,5),true,(43019/100000)⟩,
    ⟨areaIndex (0,7,9),true,(15971/62500)⟩, ⟨areaIndex (0,6,9),true,(136647/500000)⟩, ⟨areaIndex (5,8,9),true,(78451/500000)⟩] ++ state64

theorem areaSteps65_checked : replay facts clauses state64 areaSteps65 = some state65 := by
  decide +kernel

def areaSteps66 : List Step :=
  [⟨.polynomial 29,[9, 842, 815],⟨areaIndex (0,7,8),true,(6899/15625)⟩⟩, ⟨.polynomial 53,[28, 21, 41],⟨areaIndex (2,4,1),true,(756223/1000000)⟩⟩,
    ⟨.polynomial 49,[31, 834, 42],⟨areaIndex (3,4,1),true,(742951/1000000)⟩⟩, ⟨.polynomial 49,[805, 835, 43],⟨areaIndex (3,4,7),false,(14001/25000)⟩⟩,
    ⟨.polynomial 47,[839, 18, 827],⟨areaIndex (3,4,8),true,(151077/500000)⟩⟩, ⟨.polynomial 1,[33, 19, 822],⟨areaIndex (3,1,8),true,(125297/200000)⟩⟩,
    ⟨.polynomial 44,[832, 830, 22],⟨areaIndex (4,1,7),true,(315957/1000000)⟩⟩, ⟨.polynomial 40,[865, 6, 862, 22, 26],⟨areaIndex (0,2,8),true,(33681/200000)⟩⟩,
    ⟨.polynomial 60,[864, 12, 0, 15, 814],⟨areaIndex (0,2,4),true,(23333/125000)⟩⟩, ⟨.polynomial 3,[865, 855, 1, 12, 815],⟨areaIndex (0,2,5),true,(32347/200000)⟩⟩,
    ⟨.polynomial 31,[32, 10, 25, 11, 816],⟨areaIndex (0,3,6),true,(12861/62500)⟩⟩, ⟨.polynomial 57,[33, 10, 26, 32, 817],⟨areaIndex (0,3,7),true,(28399/200000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(28399/200000)⟩, ⟨areaIndex (0,3,6),true,(12861/62500)⟩, ⟨areaIndex (0,2,5),true,(32347/200000)⟩,
    ⟨areaIndex (0,2,4),true,(23333/125000)⟩, ⟨areaIndex (0,2,8),true,(33681/200000)⟩, ⟨areaIndex (4,1,7),true,(315957/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(125297/200000)⟩, ⟨areaIndex (3,4,8),true,(151077/500000)⟩, ⟨areaIndex (3,4,7),false,(14001/25000)⟩,
    ⟨areaIndex (3,4,1),true,(742951/1000000)⟩, ⟨areaIndex (2,4,1),true,(756223/1000000)⟩, ⟨areaIndex (0,7,8),true,(6899/15625)⟩] ++ state65

theorem areaSteps66_checked : replay facts clauses state65 areaSteps66 = some state66 := by
  decide +kernel

def areaSteps67 : List Step :=
  [⟨.polynomial 42,[20, 11, 16, 859, 819],⟨areaIndex (0,4,7),true,(54361/200000)⟩⟩, ⟨.polynomial 42,[19, 820, 17, 860, 21],⟨areaIndex (0,7,8),false,(632569/1000000)⟩⟩,
    ⟨.polynomial 38,[37, 13, 861, 14, 821],⟨areaIndex (0,6,7),true,(118297/1000000)⟩⟩, ⟨.polynomial 7,[873, 848, 39, 855, 28],⟨areaIndex (2,3,5),true,(11483/50000)⟩⟩,
    ⟨.polynomial 39,[874, 10, 38, 856, 29],⟨areaIndex (2,3,1),true,(48087/250000)⟩⟩, ⟨.polynomial 58,[39, 12, 32, 14, 816],⟨areaIndex (0,3,4),true,(8107/31250)⟩⟩,
    ⟨.polynomial 32,[15, 32, 853, 12, 819],⟨areaIndex (3,1,9),true,(423929/1000000)⟩⟩, ⟨.polynomial 51,[10, 12, 6, 17, 828],⟨areaIndex (2,4,7),true,(323193/1000000)⟩⟩,
    ⟨.polynomial 61,[2, 13, 7, 17, 829],⟨areaIndex (3,4,7),true,(173437/500000)⟩⟩, ⟨.polynomial 33,[3, 844, 25, 856, 822],⟨areaIndex (0,4,9),true,(33223/200000)⟩⟩,
    ⟨.polynomial 9,[29, 846, 9, 848, 27],⟨areaIndex (0,4,6),true,(55007/250000)⟩⟩, ⟨.polynomial 10,[13, 856, 869, 7, 826],⟨areaIndex (0,3,5),true,(151527/500000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(151527/500000)⟩, ⟨areaIndex (0,4,6),true,(55007/250000)⟩, ⟨areaIndex (0,4,9),true,(33223/200000)⟩,
    ⟨areaIndex (3,4,7),true,(173437/500000)⟩, ⟨areaIndex (2,4,7),true,(323193/1000000)⟩, ⟨areaIndex (3,1,9),true,(423929/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(8107/31250)⟩, ⟨areaIndex (2,3,1),true,(48087/250000)⟩, ⟨areaIndex (2,3,5),true,(11483/50000)⟩,
    ⟨areaIndex (0,6,7),true,(118297/1000000)⟩, ⟨areaIndex (0,7,8),false,(632569/1000000)⟩, ⟨areaIndex (0,4,7),true,(54361/200000)⟩] ++ state66

theorem areaSteps67_checked : replay facts clauses state66 areaSteps67 = some state67 := by
  decide +kernel

def areaSteps68 : List Step :=
  [⟨.polynomial 11,[0, 845, 870, 858, 824],⟨areaIndex (0,5,6),true,(123281/1000000)⟩⟩, ⟨.polynomial 12,[881, 22, 32, 8, 829],⟨areaIndex (0,3,1),true,(104231/500000)⟩⟩,
    ⟨.polynomial 13,[0, 19, 33, 858, 828],⟨areaIndex (0,1,7),true,(137017/1000000)⟩⟩, ⟨.polynomial 52,[10, 20, 25, 859, 829],⟨areaIndex (2,1,7),true,(679/5000)⟩⟩,
    ⟨.polynomial 59,[30, 24, 15, 860, 21],⟨areaIndex (0,3,7),false,(67403/200000)⟩⟩, ⟨.polynomial 14,[876, 22, 2, 857, 35],⟨areaIndex (5,1,7),true,(181647/1000000)⟩⟩,
    ⟨.polynomial 46,[877, 42, 29, 858, 36],⟨areaIndex (5,7,8),true,(95829/250000)⟩⟩, ⟨.polynomial 43,[4, 855, 16, 24, 37],⟨areaIndex (1,6,7),true,(33663/250000)⟩⟩,
    ⟨.polynomial 35,[17, 44, 31, 856, 38],⟨areaIndex (6,7,8),true,(35383/200000)⟩⟩, ⟨.polynomial 15,[25, 866, 879, 873, 836],⟨areaIndex (0,3,8),true,(50601/250000)⟩⟩,
    ⟨.polynomial 17,[0, 45, 876, 867, 841],⟨areaIndex (3,8,9),true,(58829/500000)⟩⟩, ⟨.polynomial 17,[842, 832, 877, 868, 46],⟨areaIndex (0,3,8),false,(49649/125000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(49649/125000)⟩, ⟨areaIndex (3,8,9),true,(58829/500000)⟩, ⟨areaIndex (0,3,8),true,(50601/250000)⟩,
    ⟨areaIndex (6,7,8),true,(35383/200000)⟩, ⟨areaIndex (1,6,7),true,(33663/250000)⟩, ⟨areaIndex (5,7,8),true,(95829/250000)⟩,
    ⟨areaIndex (5,1,7),true,(181647/1000000)⟩, ⟨areaIndex (0,3,7),false,(67403/200000)⟩, ⟨areaIndex (2,1,7),true,(679/5000)⟩,
    ⟨areaIndex (0,1,7),true,(137017/1000000)⟩, ⟨areaIndex (0,3,1),true,(104231/500000)⟩, ⟨areaIndex (0,5,6),true,(123281/1000000)⟩] ++ state67

theorem areaSteps68_checked : replay facts clauses state67 areaSteps68 = some state68 := by
  decide +kernel

def areaSteps69 : List Step :=
  [⟨.polynomial 56,[40, 5, 35, 863, 843],⟨areaIndex (4,7,8),true,(21393/100000)⟩⟩, ⟨.polynomial 62,[37, 852, 879, 4, 23],⟨areaIndex (6,8,9),true,(18707/200000)⟩⟩,
    ⟨.polynomial 20,[871, 853, 3, 7, 836],⟨areaIndex (5,8,9),true,(19887/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[15, 47, 885, 834, 833, 832, 831],⟨areaIndex (0,5,9),true,(444349/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[29, 17, 40, 835, 834, 833, 832],⟨areaIndex (0,6,9),true,(69701/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[29, 28, 40, 836, 835, 834, 833],⟨areaIndex (0,7,9),true,(25909/100000)⟩⟩,
    ⟨.polynomial 25,[19, 17, 871],⟨areaIndex (0,4,5),true,(436309/1000000)⟩⟩, ⟨.polynomial 0,[30, 16, 36],⟨areaIndex (0,4,1),true,(724779/1000000)⟩⟩,
    ⟨.polynomial 0,[853, 17, 37],⟨areaIndex (0,4,7),false,(91373/250000)⟩⟩, ⟨.polynomial 0,[854, 32, 18],⟨areaIndex (4,1,7),false,(102411/250000)⟩⟩,
    ⟨.polynomial 36,[24, 888, 869],⟨areaIndex (0,4,8),true,(70423/200000)⟩⟩, ⟨.polynomial 26,[894, 20, 17],⟨areaIndex (0,5,1),true,(25729/62500)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(25729/62500)⟩, ⟨areaIndex (0,4,8),true,(70423/200000)⟩, ⟨areaIndex (4,1,7),false,(102411/250000)⟩,
    ⟨areaIndex (0,4,7),false,(91373/250000)⟩, ⟨areaIndex (0,4,1),true,(724779/1000000)⟩, ⟨areaIndex (0,4,5),true,(436309/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(25909/100000)⟩, ⟨areaIndex (0,6,9),true,(69701/250000)⟩, ⟨areaIndex (0,5,9),true,(444349/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(19887/125000)⟩, ⟨areaIndex (6,8,9),true,(18707/200000)⟩, ⟨areaIndex (4,7,8),true,(21393/100000)⟩] ++ state68

theorem areaSteps69_checked : replay facts clauses state68 areaSteps69 = some state69 := by
  decide +kernel

def areaSteps70 : List Step :=
  [⟨.polynomial 26,[856, 895, 18],⟨areaIndex (0,1,7),false,(28691/125000)⟩⟩, ⟨.polynomial 63,[9, 891, 10],⟨areaIndex (0,5,8),true,(139289/200000)⟩⟩,
    ⟨.polynomial 27,[23, 35, 18],⟨areaIndex (0,1,6),true,(194983/500000)⟩⟩, ⟨.polynomial 28,[10, 893, 13],⟨areaIndex (0,6,8),true,(465339/1000000)⟩⟩,
    ⟨.polynomial 29,[10, 894, 867],⟨areaIndex (0,7,8),true,(44509/100000)⟩⟩, ⟨.polynomial 53,[33, 25, 46],⟨areaIndex (2,4,1),true,(15499/20000)⟩⟩,
    ⟨.polynomial 49,[33, 886, 47],⟨areaIndex (3,4,1),true,(755831/1000000)⟩⟩, ⟨.polynomial 49,[857, 887, 48],⟨areaIndex (3,4,7),false,(556447/1000000)⟩⟩,
    ⟨.polynomial 47,[891, 21, 879],⟨areaIndex (3,4,8),true,(151829/500000)⟩⟩, ⟨.polynomial 47,[858, 892, 22],⟨areaIndex (4,8,9),false,(65171/500000)⟩⟩,
    ⟨.polynomial 1,[39, 23, 875],⟨areaIndex (3,1,8),true,(634587/1000000)⟩⟩, ⟨.polynomial 44,[885, 883, 27],⟨areaIndex (4,1,7),true,(80163/250000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(80163/250000)⟩, ⟨areaIndex (3,1,8),true,(634587/1000000)⟩, ⟨areaIndex (4,8,9),false,(65171/500000)⟩,
    ⟨areaIndex (3,4,8),true,(151829/500000)⟩, ⟨areaIndex (3,4,7),false,(556447/1000000)⟩, ⟨areaIndex (3,4,1),true,(755831/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(15499/20000)⟩, ⟨areaIndex (0,7,8),true,(44509/100000)⟩, ⟨areaIndex (0,6,8),true,(465339/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(194983/500000)⟩, ⟨areaIndex (0,5,8),true,(139289/200000)⟩, ⟨areaIndex (0,1,7),false,(28691/125000)⟩] ++ state69

theorem areaSteps70_checked : replay facts clauses state69 areaSteps70 = some state70 := by
  decide +kernel

def areaSteps71 : List Step :=
  [⟨.polynomial 40,[918, 7, 915, 26, 31],⟨areaIndex (0,2,8),true,(178677/1000000)⟩⟩, ⟨.polynomial 60,[917, 14, 0, 17, 867],⟨areaIndex (0,2,4),true,(99117/500000)⟩⟩,
    ⟨.polynomial 3,[918, 12, 1, 14, 868],⟨areaIndex (0,2,5),true,(42251/250000)⟩⟩, ⟨.polynomial 31,[37, 11, 29, 12, 869],⟨areaIndex (0,3,6),true,(107479/500000)⟩⟩,
    ⟨.polynomial 57,[38, 11, 30, 37, 870],⟨areaIndex (0,3,7),true,(147247/1000000)⟩⟩, ⟨.polynomial 42,[22, 12, 18, 912, 872],⟨areaIndex (0,4,7),true,(277279/1000000)⟩⟩,
    ⟨.polynomial 42,[21, 873, 19, 913, 23],⟨areaIndex (0,7,8),false,(76321/125000)⟩⟩, ⟨.polynomial 38,[42, 14, 914, 15, 874],⟨areaIndex (0,6,7),true,(29979/250000)⟩⟩,
    ⟨.polynomial 7,[926, 901, 44, 908, 32],⟨areaIndex (2,3,5),true,(233453/1000000)⟩⟩, ⟨.polynomial 39,[927, 10, 43, 909, 33],⟨areaIndex (2,3,1),true,(98697/500000)⟩⟩,
    ⟨.polynomial 64,[0, 13, 910, 15, 869],⟨areaIndex (2,3,4),true,(81381/500000)⟩⟩, ⟨.polynomial 32,[16, 36, 906, 12, 872],⟨areaIndex (3,1,9),true,(433859/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(433859/1000000)⟩, ⟨areaIndex (2,3,4),true,(81381/500000)⟩, ⟨areaIndex (2,3,1),true,(98697/500000)⟩,
    ⟨areaIndex (2,3,5),true,(233453/1000000)⟩, ⟨areaIndex (0,6,7),true,(29979/250000)⟩, ⟨areaIndex (0,7,8),false,(76321/125000)⟩,
    ⟨areaIndex (0,4,7),true,(277279/1000000)⟩, ⟨areaIndex (0,3,7),true,(147247/1000000)⟩, ⟨areaIndex (0,3,6),true,(107479/500000)⟩,
    ⟨areaIndex (0,2,5),true,(42251/250000)⟩, ⟨areaIndex (0,2,4),true,(99117/500000)⟩, ⟨areaIndex (0,2,8),true,(178677/1000000)⟩] ++ state70

theorem areaSteps71_checked : replay facts clauses state70 areaSteps71 = some state71 := by
  decide +kernel

def areaSteps72 : List Step :=
  [⟨.polynomial 65,[10, 17, 28, 1, 876],⟨areaIndex (0,3,4),true,(54081/200000)⟩⟩, ⟨.polynomial 51,[11, 13, 7, 19, 882],⟨areaIndex (2,4,7),true,(340199/1000000)⟩⟩,
    ⟨.polynomial 61,[1, 14, 8, 19, 883],⟨areaIndex (3,4,7),true,(90499/250000)⟩⟩, ⟨.polynomial 33,[2, 898, 28, 910, 876],⟨areaIndex (0,4,9),true,(84889/500000)⟩⟩,
    ⟨.polynomial 9,[32, 900, 10, 902, 30],⟨areaIndex (0,4,6),true,(227493/1000000)⟩⟩, ⟨.polynomial 10,[14, 910, 27, 8, 880],⟨areaIndex (0,3,5),true,(312257/1000000)⟩⟩,
    ⟨.polynomial 11,[0, 899, 28, 912, 878],⟨areaIndex (0,5,6),true,(124721/1000000)⟩⟩, ⟨.polynomial 12,[935, 24, 35, 9, 883],⟨areaIndex (0,3,1),true,(215437/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 20, 36, 912, 882],⟨areaIndex (0,1,7),true,(1131/8000)⟩⟩, ⟨.polynomial 52,[11, 21, 27, 913, 883],⟨areaIndex (2,1,7),true,(17527/125000)⟩⟩,
    ⟨.polynomial 59,[33, 26, 16, 914, 22],⟨areaIndex (0,3,7),false,(158947/500000)⟩⟩, ⟨.polynomial 14,[930, 23, 2, 911, 38],⟨areaIndex (5,1,7),true,(189509/1000000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(189509/1000000)⟩, ⟨areaIndex (0,3,7),false,(158947/500000)⟩, ⟨areaIndex (2,1,7),true,(17527/125000)⟩,
    ⟨areaIndex (0,1,7),true,(1131/8000)⟩, ⟨areaIndex (0,3,1),true,(215437/1000000)⟩, ⟨areaIndex (0,5,6),true,(124721/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(312257/1000000)⟩, ⟨areaIndex (0,4,6),true,(227493/1000000)⟩, ⟨areaIndex (0,4,9),true,(84889/500000)⟩,
    ⟨areaIndex (3,4,7),true,(90499/250000)⟩, ⟨areaIndex (2,4,7),true,(340199/1000000)⟩, ⟨areaIndex (0,3,4),true,(54081/200000)⟩] ++ state71

theorem areaSteps72_checked : replay facts clauses state71 areaSteps72 = some state72 := by
  decide +kernel

def areaSteps73 : List Step :=
  [⟨.polynomial 46,[931, 47, 31, 912, 39],⟨areaIndex (5,7,8),true,(98549/250000)⟩⟩, ⟨.polynomial 43,[4, 909, 17, 25, 40],⟨areaIndex (1,6,7),true,(141177/1000000)⟩⟩,
    ⟨.polynomial 35,[18, 49, 33, 910, 41],⟨areaIndex (6,7,8),true,(183443/1000000)⟩⟩, ⟨.polynomial 15,[26, 920, 37, 927, 890],⟨areaIndex (0,3,8),true,(210611/1000000)⟩⟩,
    ⟨.polynomial 16,[0, 3, 35, 921, 895],⟨areaIndex (3,7,8),true,(11971/25000)⟩⟩, ⟨.polynomial 17,[1, 50, 931, 922, 896],⟨areaIndex (3,8,9),true,(29949/250000)⟩⟩,
    ⟨.polynomial 17,[897, 887, 932, 923, 51],⟨areaIndex (0,3,8),false,(78343/200000)⟩⟩, ⟨.polynomial 56,[44, 6, 38, 918, 898],⟨areaIndex (4,7,8),true,(110081/500000)⟩⟩,
    ⟨.polynomial 66,[899, 34, 934, 919, 53],⟨areaIndex (0,4,8),false,(616179/1000000)⟩⟩, ⟨.polynomial 67,[43, 908, 935, 8, 26],⟨areaIndex (5,8,9),true,(166123/1000000)⟩⟩,
    ⟨.polynomial 62,[42, 909, 936, 7, 27],⟨areaIndex (6,8,9),true,(4941/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[17, 52, 45, 890, 889, 888, 887],⟨areaIndex (0,5,9),true,(450867/1000000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(450867/1000000)⟩, ⟨areaIndex (6,8,9),true,(4941/50000)⟩, ⟨areaIndex (5,8,9),true,(166123/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(616179/1000000)⟩, ⟨areaIndex (4,7,8),true,(110081/500000)⟩, ⟨areaIndex (0,3,8),false,(78343/200000)⟩,
    ⟨areaIndex (3,8,9),true,(29949/250000)⟩, ⟨areaIndex (3,7,8),true,(11971/25000)⟩, ⟨areaIndex (0,3,8),true,(210611/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(183443/1000000)⟩, ⟨areaIndex (1,6,7),true,(141177/1000000)⟩, ⟨areaIndex (5,7,8),true,(98549/250000)⟩] ++ state72

theorem areaSteps73_checked : replay facts clauses state72 areaSteps73 = some state73 := by
  decide +kernel

def areaSteps74 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[32, 19, 44, 891, 890, 889, 888],⟨areaIndex (0,6,9),true,(143331/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[32, 31, 44, 892, 891, 890, 889],⟨areaIndex (0,7,9),true,(13197/50000)⟩⟩,
    ⟨.polynomial 25,[21, 19, 927],⟨areaIndex (0,4,5),true,(222607/500000)⟩⟩, ⟨.polynomial 0,[33, 18, 39],⟨areaIndex (0,4,1),true,(369653/500000)⟩⟩,
    ⟨.polynomial 0,[909, 19, 40],⟨areaIndex (0,4,7),false,(356439/1000000)⟩⟩, ⟨.polynomial 0,[910, 35, 41],⟨areaIndex (0,1,7),false,(44107/200000)⟩⟩,
    ⟨.polynomial 0,[911, 36, 21],⟨areaIndex (4,1,7),false,(99953/250000)⟩⟩, ⟨.polynomial 36,[27, 945, 926],⟨areaIndex (0,4,8),true,(177889/500000)⟩⟩,
    ⟨.polynomial 26,[951, 23, 20],⟨areaIndex (0,5,1),true,(105971/250000)⟩⟩, ⟨.polynomial 63,[9, 947, 11],⟨areaIndex (0,5,8),true,(70999/100000)⟩⟩,
    ⟨.polynomial 28,[9, 948, 11],⟨areaIndex (0,6,8),true,(239241/500000)⟩⟩, ⟨.polynomial 29,[9, 949, 922],⟨areaIndex (0,7,8),true,(22497/50000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22497/50000)⟩, ⟨areaIndex (0,6,8),true,(239241/500000)⟩, ⟨areaIndex (0,5,8),true,(70999/100000)⟩,
    ⟨areaIndex (0,5,1),true,(105971/250000)⟩, ⟨areaIndex (0,4,8),true,(177889/500000)⟩, ⟨areaIndex (4,1,7),false,(99953/250000)⟩,
    ⟨areaIndex (0,1,7),false,(44107/200000)⟩, ⟨areaIndex (0,4,7),false,(356439/1000000)⟩, ⟨areaIndex (0,4,1),true,(369653/500000)⟩,
    ⟨areaIndex (0,4,5),true,(222607/500000)⟩, ⟨areaIndex (0,7,9),true,(13197/50000)⟩, ⟨areaIndex (0,6,9),true,(143331/500000)⟩] ++ state73

theorem areaSteps74_checked : replay facts clauses state73 areaSteps74 = some state74 := by
  decide +kernel

def areaSteps75 : List Step :=
  [⟨.polynomial 53,[34, 26, 48],⟨areaIndex (2,4,1),true,(801067/1000000)⟩⟩, ⟨.polynomial 49,[34, 941, 49],⟨areaIndex (3,4,1),true,(24239/31250)⟩⟩,
    ⟨.polynomial 49,[912, 942, 50],⟨areaIndex (3,4,7),false,(68969/125000)⟩⟩, ⟨.polynomial 47,[946, 21, 934],⟨areaIndex (3,4,8),true,(76449/250000)⟩⟩,
    ⟨.polynomial 47,[913, 947, 22],⟨areaIndex (4,8,9),false,(32051/250000)⟩⟩, ⟨.polynomial 1,[41, 23, 930],⟨areaIndex (3,1,8),true,(129331/200000)⟩⟩,
    ⟨.polynomial 44,[940, 938, 28],⟨areaIndex (4,1,7),true,(327177/1000000)⟩⟩, ⟨.polynomial 40,[973, 7, 970, 27, 32],⟨areaIndex (0,2,8),true,(48311/250000)⟩⟩,
    ⟨.polynomial 60,[972, 12, 0, 16, 922],⟨areaIndex (0,2,4),true,(10749/50000)⟩⟩, ⟨.polynomial 3,[973, 11, 1, 12, 923],⟨areaIndex (0,2,5),true,(36151/200000)⟩⟩,
    ⟨.polynomial 57,[38, 10, 30, 37, 924],⟨areaIndex (0,3,7),true,(38703/250000)⟩⟩, ⟨.polynomial 42,[20, 11, 15, 966, 926],⟨areaIndex (0,4,7),true,(35647/125000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(35647/125000)⟩, ⟨areaIndex (0,3,7),true,(38703/250000)⟩, ⟨areaIndex (0,2,5),true,(36151/200000)⟩,
    ⟨areaIndex (0,2,4),true,(10749/50000)⟩, ⟨areaIndex (0,2,8),true,(48311/250000)⟩, ⟨areaIndex (4,1,7),true,(327177/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(129331/200000)⟩, ⟨areaIndex (4,8,9),false,(32051/250000)⟩, ⟨areaIndex (3,4,8),true,(76449/250000)⟩,
    ⟨areaIndex (3,4,7),false,(68969/125000)⟩, ⟨areaIndex (3,4,1),true,(24239/31250)⟩, ⟨areaIndex (2,4,1),true,(801067/1000000)⟩] ++ state74

theorem areaSteps75_checked : replay facts clauses state74 areaSteps75 = some state75 := by
  decide +kernel

def areaSteps76 : List Step :=
  [⟨.polynomial 68,[19, 926, 27, 18, 20],⟨areaIndex (0,7,8),false,(578411/1000000)⟩⟩, ⟨.polynomial 38,[42, 13, 968, 14, 928],⟨areaIndex (0,6,7),true,(30733/250000)⟩⟩,
    ⟨.polynomial 7,[980, 955, 44, 962, 31],⟨areaIndex (2,3,5),true,(238903/1000000)⟩⟩, ⟨.polynomial 39,[981, 9, 43, 963, 32],⟨areaIndex (2,3,1),true,(8187/40000)⟩⟩,
    ⟨.polynomial 69,[982, 35, 5, 964, 33],⟨areaIndex (2,3,7),true,(3761/25000)⟩⟩, ⟨.polynomial 64,[1, 13, 965, 15, 924],⟨areaIndex (2,3,4),true,(21047/125000)⟩⟩,
    ⟨.polynomial 32,[16, 36, 961, 12, 927],⟨areaIndex (3,1,9),true,(448851/1000000)⟩⟩, ⟨.polynomial 65,[10, 17, 27, 1, 931],⟨areaIndex (0,3,4),true,(147033/500000)⟩⟩,
    ⟨.polynomial 51,[11, 13, 8, 19, 937],⟨areaIndex (2,4,7),true,(7301/20000)⟩⟩, ⟨.polynomial 61,[1, 14, 9, 19, 938],⟨areaIndex (3,4,7),true,(12119/31250)⟩⟩,
    ⟨.polynomial 33,[2, 953, 26, 965, 931],⟨areaIndex (0,4,9),true,(17723/100000)⟩⟩, ⟨.polynomial 9,[31, 955, 11, 957, 28],⟨areaIndex (0,4,6),true,(7447/31250)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(7447/31250)⟩, ⟨areaIndex (0,4,9),true,(17723/100000)⟩, ⟨areaIndex (3,4,7),true,(12119/31250)⟩,
    ⟨areaIndex (2,4,7),true,(7301/20000)⟩, ⟨areaIndex (0,3,4),true,(147033/500000)⟩, ⟨areaIndex (3,1,9),true,(448851/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(21047/125000)⟩, ⟨areaIndex (2,3,7),true,(3761/25000)⟩, ⟨areaIndex (2,3,1),true,(8187/40000)⟩,
    ⟨areaIndex (2,3,5),true,(238903/1000000)⟩, ⟨areaIndex (0,6,7),true,(30733/250000)⟩, ⟨areaIndex (0,7,8),false,(578411/1000000)⟩] ++ state75

theorem areaSteps76_checked : replay facts clauses state75 areaSteps76 = some state76 := by
  decide +kernel

def areaSteps77 : List Step :=
  [⟨.polynomial 10,[14, 965, 26, 9, 935],⟨areaIndex (0,3,5),true,(823/2500)⟩⟩, ⟨.polynomial 11,[0, 954, 27, 967, 933],⟨areaIndex (0,5,6),true,(128491/1000000)⟩⟩,
    ⟨.polynomial 12,[990, 24, 34, 10, 938],⟨areaIndex (0,3,1),true,(56407/250000)⟩⟩, ⟨.polynomial 13,[0, 20, 35, 967, 937],⟨areaIndex (0,1,7),true,(29537/200000)⟩⟩,
    ⟨.polynomial 59,[34, 25, 16, 968, 21],⟨areaIndex (0,3,7),false,(5817/20000)⟩⟩, ⟨.polynomial 14,[984, 22, 1, 965, 36],⟨areaIndex (5,1,7),true,(50241/250000)⟩⟩,
    ⟨.polynomial 46,[985, 46, 30, 966, 37],⟨areaIndex (5,7,8),true,(40963/100000)⟩⟩, ⟨.polynomial 43,[3, 963, 17, 24, 38],⟨areaIndex (1,6,7),true,(37843/250000)⟩⟩,
    ⟨.polynomial 70,[15, 25, 11, 972, 29],⟨areaIndex (2,1,7),true,(75369/500000)⟩⟩, ⟨.polynomial 15,[25, 974, 35, 981, 944],⟨areaIndex (0,3,8),true,(3489/15625)⟩⟩,
    ⟨.polynomial 16,[0, 3, 34, 975, 949],⟨areaIndex (3,7,8),true,(493273/1000000)⟩⟩, ⟨.polynomial 17,[1, 49, 985, 976, 950],⟨areaIndex (3,8,9),true,(124179/1000000)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(124179/1000000)⟩, ⟨areaIndex (3,7,8),true,(493273/1000000)⟩, ⟨areaIndex (0,3,8),true,(3489/15625)⟩,
    ⟨areaIndex (2,1,7),true,(75369/500000)⟩, ⟨areaIndex (1,6,7),true,(37843/250000)⟩, ⟨areaIndex (5,7,8),true,(40963/100000)⟩,
    ⟨areaIndex (5,1,7),true,(50241/250000)⟩, ⟨areaIndex (0,3,7),false,(5817/20000)⟩, ⟨areaIndex (0,1,7),true,(29537/200000)⟩,
    ⟨areaIndex (0,3,1),true,(56407/250000)⟩, ⟨areaIndex (0,5,6),true,(128491/1000000)⟩, ⟨areaIndex (0,3,5),true,(823/2500)⟩] ++ state76

theorem areaSteps77_checked : replay facts clauses state76 areaSteps77 = some state77 := by
  decide +kernel

def areaSteps78 : List Step :=
  [⟨.polynomial 17,[951, 941, 986, 977, 50],⟨areaIndex (0,3,8),false,(75029/200000)⟩⟩, ⟨.polynomial 56,[41, 6, 37, 972, 952],⟨areaIndex (4,7,8),true,(229187/1000000)⟩⟩,
    ⟨.polynomial 71,[42, 961, 988, 0, 25],⟨areaIndex (4,8,9),true,(94053/1000000)⟩⟩, ⟨.polynomial 71,[26, 34, 989, 1, 962],⟨areaIndex (0,4,8),false,(22727/40000)⟩⟩,
    ⟨.polynomial 67,[42, 963, 990, 9, 27],⟨areaIndex (5,8,9),true,(90009/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[16, 50, 43, 944, 943, 942, 941],⟨areaIndex (0,5,9),true,(116173/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 30, 42, 945, 944, 943, 942],⟨areaIndex (0,7,9),true,(54171/200000)⟩⟩, ⟨.polynomial 25,[19, 17, 980],⟨areaIndex (0,4,5),true,(91959/200000)⟩⟩,
    ⟨.polynomial 0,[32, 16, 37],⟨areaIndex (0,4,1),true,(380019/500000)⟩⟩, ⟨.polynomial 0,[962, 17, 38],⟨areaIndex (0,4,7),false,(85901/250000)⟩⟩,
    ⟨.polynomial 0,[963, 34, 39],⟨areaIndex (0,1,7),false,(206113/1000000)⟩⟩, ⟨.polynomial 36,[24, 997, 8],⟨areaIndex (0,4,8),true,(364283/1000000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(364283/1000000)⟩, ⟨areaIndex (0,1,7),false,(206113/1000000)⟩, ⟨areaIndex (0,4,7),false,(85901/250000)⟩,
    ⟨areaIndex (0,4,1),true,(380019/500000)⟩, ⟨areaIndex (0,4,5),true,(91959/200000)⟩, ⟨areaIndex (0,7,9),true,(54171/200000)⟩,
    ⟨areaIndex (0,5,9),true,(116173/250000)⟩, ⟨areaIndex (5,8,9),true,(90009/500000)⟩, ⟨areaIndex (0,4,8),false,(22727/40000)⟩,
    ⟨areaIndex (4,8,9),true,(94053/1000000)⟩, ⟨areaIndex (4,7,8),true,(229187/1000000)⟩, ⟨areaIndex (0,3,8),false,(75029/200000)⟩] ++ state77

theorem areaSteps78_checked : replay facts clauses state77 areaSteps78 = some state78 := by
  decide +kernel

def areaSteps79 : List Step :=
  [⟨.polynomial 26,[1003, 20, 18],⟨areaIndex (0,5,1),true,(441649/1000000)⟩⟩, ⟨.polynomial 63,[7, 999, 8],⟨areaIndex (0,5,8),true,(73771/100000)⟩⟩,
    ⟨.polynomial 29,[7, 1000, 973],⟨areaIndex (0,7,8),true,(91371/200000)⟩⟩, ⟨.polynomial 53,[963, 18, 44],⟨areaIndex (2,4,7),false,(512441/1000000)⟩⟩,
    ⟨.polynomial 49,[30, 992, 45],⟨areaIndex (3,4,1),true,(161597/200000)⟩⟩, ⟨.polynomial 47,[996, 17, 14],⟨areaIndex (3,4,8),true,(4863/15625)⟩⟩,
    ⟨.polynomial 47,[963, 997, 15],⟨areaIndex (3,8,9),false,(153947/1000000)⟩⟩, ⟨.polynomial 47,[964, 998, 19],⟨areaIndex (4,8,9),false,(123821/1000000)⟩⟩,
    ⟨.polynomial 1,[37, 20, 981],⟨areaIndex (3,1,8),true,(66603/100000)⟩⟩, ⟨.polynomial 44,[991, 989, 25],⟨areaIndex (4,1,7),true,(84343/250000)⟩⟩,
    ⟨.polynomial 40,[1024, 7, 1021, 24, 29],⟨areaIndex (0,2,8),true,(217479/1000000)⟩⟩, ⟨.polynomial 60,[1023, 11, 0, 14, 973],⟨areaIndex (0,2,4),true,(121673/500000)⟩⟩]

def state79 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(121673/500000)⟩, ⟨areaIndex (0,2,8),true,(217479/1000000)⟩, ⟨areaIndex (4,1,7),true,(84343/250000)⟩,
    ⟨areaIndex (3,1,8),true,(66603/100000)⟩, ⟨areaIndex (4,8,9),false,(123821/1000000)⟩, ⟨areaIndex (3,8,9),false,(153947/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(4863/15625)⟩, ⟨areaIndex (3,4,1),true,(161597/200000)⟩, ⟨areaIndex (2,4,7),false,(512441/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(91371/200000)⟩, ⟨areaIndex (0,5,8),true,(73771/100000)⟩, ⟨areaIndex (0,5,1),true,(441649/1000000)⟩] ++ state78

theorem areaSteps79_checked : replay facts clauses state78 areaSteps79 = some state79 := by
  decide +kernel

def areaSteps80 : List Step :=
  [⟨.polynomial 3,[1024, 10, 1, 11, 974],⟨areaIndex (0,2,5),true,(25147/125000)⟩⟩, ⟨.polynomial 57,[34, 10, 27, 33, 975],⟨areaIndex (0,3,7),true,(166233/1000000)⟩⟩,
    ⟨.polynomial 42,[18, 11, 14, 1017, 977],⟨areaIndex (0,4,7),true,(149021/500000)⟩⟩, ⟨.polynomial 42,[17, 978, 15, 1018, 12],⟨areaIndex (0,4,5),false,(541419/1000000)⟩⟩,
    ⟨.polynomial 68,[18, 978, 24, 17, 19],⟨areaIndex (0,7,8),false,(524101/1000000)⟩⟩, ⟨.polynomial 7,[1031, 1006, 40, 1013, 28],⟨areaIndex (2,3,5),true,(50731/200000)⟩⟩,
    ⟨.polynomial 39,[1032, 9, 39, 1014, 29],⟨areaIndex (2,3,1),true,(44209/200000)⟩⟩, ⟨.polynomial 69,[1033, 32, 5, 1015, 30],⟨areaIndex (2,3,7),true,(81747/500000)⟩⟩,
    ⟨.polynomial 64,[1, 14, 1016, 15, 975],⟨areaIndex (2,3,4),true,(44973/250000)⟩⟩, ⟨.polynomial 65,[9, 16, 24, 0, 981],⟨areaIndex (0,3,4),true,(33659/100000)⟩⟩,
    ⟨.polynomial 61,[0, 12, 7, 17, 987],⟨areaIndex (3,4,7),true,(54121/125000)⟩⟩, ⟨.polynomial 33,[1, 32, 23, 1014, 980],⟨areaIndex (0,4,9),true,(96093/500000)⟩⟩]

def state80 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(96093/500000)⟩, ⟨areaIndex (3,4,7),true,(54121/125000)⟩, ⟨areaIndex (0,3,4),true,(33659/100000)⟩,
    ⟨areaIndex (2,3,4),true,(44973/250000)⟩, ⟨areaIndex (2,3,7),true,(81747/500000)⟩, ⟨areaIndex (2,3,1),true,(44209/200000)⟩,
    ⟨areaIndex (2,3,5),true,(50731/200000)⟩, ⟨areaIndex (0,7,8),false,(524101/1000000)⟩, ⟨areaIndex (0,4,5),false,(541419/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(149021/500000)⟩, ⟨areaIndex (0,3,7),true,(166233/1000000)⟩, ⟨areaIndex (0,2,5),true,(25147/125000)⟩] ++ state79

theorem areaSteps80_checked : replay facts clauses state79 areaSteps80 = some state80 := by
  decide +kernel

def areaSteps81 : List Step :=
  [⟨.polynomial 72,[9, 1007, 24, 1008, 8],⟨areaIndex (4,7,8),true,(119457/500000)⟩⟩, ⟨.polynomial 10,[12, 1014, 23, 7, 984],⟨areaIndex (0,3,5),true,(364543/1000000)⟩⟩,
    ⟨.polynomial 12,[1038, 21, 29, 7, 986],⟨areaIndex (0,3,1),true,(30689/125000)⟩⟩, ⟨.polynomial 13,[0, 17, 30, 1015, 985],⟨areaIndex (0,1,7),true,(159013/1000000)⟩⟩,
    ⟨.polynomial 73,[1039, 5, 13, 8, 24],⟨areaIndex (0,3,7),true,(173667/1000000)⟩⟩, ⟨.polynomial 46,[1032, 4, 26, 1013, 31],⟨areaIndex (5,7,8),true,(217811/500000)⟩⟩,
    ⟨.polynomial 15,[19, 1019, 28, 1026, 989],⟨areaIndex (0,3,8),true,(244937/1000000)⟩⟩, ⟨.polynomial 16,[0, 1, 28, 1020, 994],⟨areaIndex (3,7,8),true,(103549/200000)⟩⟩,
    ⟨.polynomial 19,[1, 1003, 1030, 0, 25],⟨areaIndex (0,7,8),true,(460739/1000000)⟩⟩, ⟨.polynomial 56,[33, 3, 0, 1016, 996],⟨areaIndex (4,7,8),true,(246239/1000000)⟩⟩,
    ⟨.polynomial 71,[34, 1005, 1032, 0, 17],⟨areaIndex (4,8,9),true,(21667/200000)⟩⟩, ⟨.polynomial 71,[18, 27, 1033, 1, 1006],⟨areaIndex (0,4,8),false,(225777/500000)⟩⟩]

def state81 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(225777/500000)⟩, ⟨areaIndex (4,8,9),true,(21667/200000)⟩, ⟨areaIndex (4,7,8),true,(246239/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(460739/1000000)⟩, ⟨areaIndex (3,7,8),true,(103549/200000)⟩, ⟨areaIndex (0,3,8),true,(244937/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(217811/500000)⟩, ⟨areaIndex (0,3,7),true,(173667/1000000)⟩, ⟨areaIndex (0,1,7),true,(159013/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(30689/125000)⟩, ⟨areaIndex (0,3,5),true,(364543/1000000)⟩, ⟨areaIndex (4,7,8),true,(119457/500000)⟩] ++ state80

theorem areaSteps81_checked : replay facts clauses state80 areaSteps81 = some state81 := by
  decide +kernel

def areaSteps82 : List Step :=
  [⟨.polynomial 67,[34, 1007, 1034, 6, 19],⟨areaIndex (5,8,9),true,(208203/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[11, 41, 35, 988, 987, 986, 985],⟨areaIndex (0,5,9),true,(492293/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[9, 23, 5, 989, 988, 987, 986],⟨areaIndex (0,7,9),true,(285879/1000000)⟩⟩, ⟨.polynomial 0,[24, 11, 29],⟨areaIndex (0,4,1),true,(794427/1000000)⟩⟩,
    ⟨.polynomial 0,[1005, 12, 30],⟨areaIndex (0,4,7),false,(322081/1000000)⟩⟩, ⟨.polynomial 36,[17, 1039, 6],⟨areaIndex (0,4,8),true,(393521/1000000)⟩⟩,
    ⟨.polynomial 63,[4, 1040, 5],⟨areaIndex (0,5,8),true,(99187/125000)⟩⟩, ⟨.polynomial 29,[4, 1041, 1014],⟨areaIndex (0,7,8),true,(471879/1000000)⟩⟩,
    ⟨.polynomial 74,[4, 1, 8, 1008, 1006],⟨areaIndex (0,4,5),true,(492033/1000000)⟩⟩, ⟨.polynomial 42,[0, 1, 3, 1048, 1008],⟨areaIndex (0,4,7),true,(328391/1000000)⟩⟩]

def state82 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(328391/1000000)⟩, ⟨areaIndex (0,4,5),true,(492033/1000000)⟩, ⟨areaIndex (0,7,8),true,(471879/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(99187/125000)⟩, ⟨areaIndex (0,4,8),true,(393521/1000000)⟩, ⟨areaIndex (0,4,7),false,(322081/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(794427/1000000)⟩, ⟨areaIndex (0,7,9),true,(285879/1000000)⟩, ⟨areaIndex (0,5,9),true,(492293/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(208203/1000000)⟩] ++ state81

theorem areaSteps82_checked : replay facts clauses state81 areaSteps82 = some state82 := by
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
  have hb54 := replay_sound hs hx hrel hb53 areaSteps54_checked
  have hb55 := replay_sound hs hx hrel hb54 areaSteps55_checked
  have hb56 := replay_sound hs hx hrel hb55 areaSteps56_checked
  have hb57 := replay_sound hs hx hrel hb56 areaSteps57_checked
  have hb58 := replay_sound hs hx hrel hb57 areaSteps58_checked
  have hb59 := replay_sound hs hx hrel hb58 areaSteps59_checked
  have hb60 := replay_sound hs hx hrel hb59 areaSteps60_checked
  have hb61 := replay_sound hs hx hrel hb60 areaSteps61_checked
  have hb62 := replay_sound hs hx hrel hb61 areaSteps62_checked
  have hb63 := replay_sound hs hx hrel hb62 areaSteps63_checked
  have hb64 := replay_sound hs hx hrel hb63 areaSteps64_checked
  have hb65 := replay_sound hs hx hrel hb64 areaSteps65_checked
  have hb66 := replay_sound hs hx hrel hb65 areaSteps66_checked
  have hb67 := replay_sound hs hx hrel hb66 areaSteps67_checked
  have hb68 := replay_sound hs hx hrel hb67 areaSteps68_checked
  have hb69 := replay_sound hs hx hrel hb68 areaSteps69_checked
  have hb70 := replay_sound hs hx hrel hb69 areaSteps70_checked
  have hb71 := replay_sound hs hx hrel hb70 areaSteps71_checked
  have hb72 := replay_sound hs hx hrel hb71 areaSteps72_checked
  have hb73 := replay_sound hs hx hrel hb72 areaSteps73_checked
  have hb74 := replay_sound hs hx hrel hb73 areaSteps74_checked
  have hb75 := replay_sound hs hx hrel hb74 areaSteps75_checked
  have hb76 := replay_sound hs hx hrel hb75 areaSteps76_checked
  have hb77 := replay_sound hs hx hrel hb76 areaSteps77_checked
  have hb78 := replay_sound hs hx hrel hb77 areaSteps78_checked
  have hb79 := replay_sound hs hx hrel hb78 areaSteps79_checked
  have hb80 := replay_sound hs hx hrel hb79 areaSteps80_checked
  have hb81 := replay_sound hs hx hrel hb80 areaSteps81_checked
  have hb82 := replay_sound hs hx hrel hb81 areaSteps82_checked
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,4,7)) (low := (328391/1000000)) (high := (322081/1000000)) hb82
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmppmmmppp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
