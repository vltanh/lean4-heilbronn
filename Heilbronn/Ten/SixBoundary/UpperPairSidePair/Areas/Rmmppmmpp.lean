module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpp

/-! Scalar-area row `rmmppmmpp` of the six-contact IIRR proof. -/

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


namespace rmmppmmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,6,8),false,(453670419089/658301000000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (0,6,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,6),false,(10429501/14200000)⟩,
    ⟨areaIndex (0,2,6),false,(39860139067/64397000000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(347/500)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,6,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,6,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,6) true ((10429501/14200000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (0,2,6) true ((39860139067/64397000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC046 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,6,8) 7)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.plucker ⟨0,2,3,6,8⟩)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨2,3,4,1,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨3,0,2,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,2,3,1,7⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,3,5,7,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨6,0,2,7,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,0,3,6,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,0,2,3,6⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,6,7,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.quad (0,8,4,5) [6, 7, 9] true)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.quad (0,8,4,1) [6, 7, 9] false)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.quad (3,8,4,6) [9] false)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (0,3,6) 7)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.fan (0,4,8) 9)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (0,6,8) 9)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (0,6,9) 7)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (0,7,8) 9)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.fan (2,4,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (2,6,8) 9)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (2,7,8) 9)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (3,6,8) 9)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.fan (3,7,8) 9)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨3,0,2,6,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨3,0,4,6,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨4,2,5,7,8⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨6,0,7,8,9⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨7,0,2,6,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,0,6,7,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def terms43 : SignedPoly := [(-5,[(6,8,3)]), (-3,[(6,8,4)]), (11,[(6,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply signed_clause hs terms43 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).1
  change min (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + min (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + min (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) ≤ 11*sarea (W 6) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel44 : Relation := (.fan (0,2,6) 7)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨2,0,3,6,8⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,0,2,7,9⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨8,0,4,6,7⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.fan (3,4,8) 9)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨0,2,6,8,9⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,0,2,7,8⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨6,0,2,8,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨6,2,3,7,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨7,0,6,8,9⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨9,0,2,3,6⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨9,0,2,7,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨3,4,6,8,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨6,4,7,8,9⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨7,0,2,8,9⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,2,3,4,9⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨8,2,4,6,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨9,0,3,4,6⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨9,0,3,6,7⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨9,0,4,6,7⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,1) [6, 7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [9] false (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    clause43_holds p hs,
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[16, 54, 24],⟨areaIndex (0,7,8),false,(269733/500000)⟩⟩, ⟨.polynomial 0,[17, 55, 53],⟨areaIndex (6,7,8),false,(176733/500000)⟩⟩,
    ⟨.polynomial 1,[62, 55, 60, 58, 22],⟨areaIndex (0,2,8),true,(61601/500000)⟩⟩, ⟨.polynomial 2,[63, 49, 62, 53, 25],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 3,[0, 48, 52, 50, 15],⟨areaIndex (2,3,4),true,(5019/50000)⟩⟩, ⟨.polynomial 4,[65, 44, 62, 0, 20],⟨areaIndex (0,3,4),true,(144207/1000000)⟩⟩,
    ⟨.polynomial 5,[2, 44, 54, 45, 13],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩, ⟨.polynomial 6,[1, 32, 62, 44, 15],⟨areaIndex (0,4,9),true,(5771/50000)⟩⟩,
    ⟨.polynomial 7,[1, 38, 53, 47, 20],⟨areaIndex (3,4,7),true,(98543/1000000)⟩⟩, ⟨.polynomial 8,[0, 40, 47, 41, 18],⟨areaIndex (4,7,8),true,(99851/1000000)⟩⟩,
    ⟨.polynomial 9,[64, 52, 63, 53, 31],⟨areaIndex (6,7,8),true,(146191/1000000)⟩⟩, ⟨.polynomial 10,[65, 45, 63, 47, 9],⟨areaIndex (0,3,7),true,(73407/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(73407/500000)⟩, ⟨areaIndex (6,7,8),true,(146191/1000000)⟩, ⟨areaIndex (4,7,8),true,(99851/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(98543/1000000)⟩, ⟨areaIndex (0,4,9),true,(5771/50000)⟩, ⟨areaIndex (2,3,4),true,(1851/15625)⟩,
    ⟨areaIndex (0,3,4),true,(144207/1000000)⟩, ⟨areaIndex (2,3,4),true,(5019/50000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(61601/500000)⟩, ⟨areaIndex (6,7,8),false,(176733/500000)⟩, ⟨areaIndex (0,7,8),false,(269733/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[55, 2, 53, 41, 10],⟨areaIndex (2,4,7),true,(99679/1000000)⟩⟩, ⟨.polynomial 12,[10, 48, 66, 61, 23],⟨areaIndex (0,3,8),true,(24389/200000)⟩⟩,
    ⟨.polynomial 13,[0, 42, 67, 52, 20],⟨areaIndex (0,4,8),true,(148709/500000)⟩⟩, ⟨.polynomial 14,[68, 38, 66, 4, 14],⟨areaIndex (6,8,9),true,(72421/500000)⟩⟩,
    ⟨.polynomial 15,[8, 39, 67, 42, 20],⟨areaIndex (0,7,9),true,(31263/250000)⟩⟩, ⟨.polynomial 16,[64, 42, 57, 54, 22],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 17,[0, 2, 58, 45, 22],⟨areaIndex (2,6,9),true,(80043/500000)⟩⟩, ⟨.polynomial 18,[56, 3, 52, 46, 23],⟨areaIndex (3,6,9),true,(28541/200000)⟩⟩,
    ⟨.polynomial 19,[57, 43, 53, 46, 24],⟨areaIndex (3,7,9),true,(279/2500)⟩⟩, ⟨.polynomial 20,[38],⟨areaIndex (4,5,8),true,(25439/125000)⟩⟩,
    ⟨.polynomial 21,[40],⟨areaIndex (0,4,1),true,(4633/15625)⟩⟩, ⟨.polynomial 22,[31],⟨areaIndex (3,4,6),true,(27/250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(27/250)⟩, ⟨areaIndex (0,4,1),true,(4633/15625)⟩, ⟨areaIndex (4,5,8),true,(25439/125000)⟩,
    ⟨areaIndex (3,7,9),true,(279/2500)⟩, ⟨areaIndex (3,6,9),true,(28541/200000)⟩, ⟨areaIndex (2,6,9),true,(80043/500000)⟩,
    ⟨areaIndex (2,4,9),true,(279/2500)⟩, ⟨areaIndex (0,7,9),true,(31263/250000)⟩, ⟨areaIndex (6,8,9),true,(72421/500000)⟩,
    ⟨areaIndex (0,4,8),true,(148709/500000)⟩, ⟨areaIndex (0,3,8),true,(24389/200000)⟩, ⟨areaIndex (2,4,7),true,(99679/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[18, 9, 27, 26, 25, 24],⟨areaIndex (0,4,9),true,(120443/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[74, 12, 66, 28, 27, 26, 25],⟨areaIndex (2,7,9),true,(36387/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[62, 55, 15, 29, 28, 27, 26],⟨areaIndex (6,7,9),true,(53753/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,8, false⟩,[33, 55, 30, 29, 28, 27],⟨areaIndex (6,8,9),false,(17993/62500)⟩⟩,
    ⟨.polynomial 23,[16, 82, 64],⟨areaIndex (0,3,6),true,(166407/500000)⟩⟩, ⟨.polynomial 24,[4, 80, 54],⟨areaIndex (0,4,8),true,(306443/1000000)⟩⟩,
    ⟨.polynomial 0,[46, 84, 19],⟨areaIndex (0,7,8),false,(19451/40000)⟩⟩, ⟨.polynomial 25,[47, 82, 15],⟨areaIndex (0,6,9),false,(60953/125000)⟩⟩,
    ⟨.polynomial 26,[86, 15, 5],⟨areaIndex (0,6,9),true,(162779/500000)⟩⟩, ⟨.polynomial 27,[16, 84, 56],⟨areaIndex (0,7,8),true,(77763/250000)⟩⟩,
    ⟨.polynomial 28,[16, 74, 59],⟨areaIndex (2,4,8),true,(186/625)⟩⟩, ⟨.polynomial 29,[16, 75, 19],⟨areaIndex (2,6,8),true,(49741/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(49741/125000)⟩, ⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (0,7,8),true,(77763/250000)⟩,
    ⟨areaIndex (0,6,9),true,(162779/500000)⟩, ⟨areaIndex (0,6,9),false,(60953/125000)⟩, ⟨areaIndex (0,7,8),false,(19451/40000)⟩,
    ⟨areaIndex (0,4,8),true,(306443/1000000)⟩, ⟨areaIndex (0,3,6),true,(166407/500000)⟩, ⟨areaIndex (6,8,9),false,(17993/62500)⟩,
    ⟨areaIndex (6,7,9),true,(53753/500000)⟩, ⟨areaIndex (2,7,9),true,(36387/250000)⟩, ⟨areaIndex (0,4,9),true,(120443/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 30,[10, 76, 59],⟨areaIndex (2,7,8),true,(82887/250000)⟩⟩, ⟨.polynomial 31,[17, 70, 21],⟨areaIndex (3,6,8),true,(380547/1000000)⟩⟩,
    ⟨.polynomial 32,[17, 71, 61],⟨areaIndex (3,7,8),true,(186/625)⟩⟩, ⟨.polynomial 2,[99, 85, 98, 32, 61],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩,
    ⟨.polynomial 33,[100, 2, 11, 88, 54],⟨areaIndex (0,3,8),true,(142777/1000000)⟩⟩, ⟨.polynomial 33,[101, 3, 12, 89, 60],⟨areaIndex (2,3,6),true,(120307/1000000)⟩⟩,
    ⟨.polynomial 34,[13, 80, 1, 18, 48],⟨areaIndex (0,3,4),true,(157113/1000000)⟩⟩, ⟨.polynomial 5,[3, 81, 91, 82, 50],⟨areaIndex (2,3,4),true,(119687/1000000)⟩⟩,
    ⟨.polynomial 6,[1, 69, 14, 81, 52],⟨areaIndex (0,4,9),true,(15803/125000)⟩⟩, ⟨.polynomial 35,[1, 70, 10, 82, 53],⟨areaIndex (2,4,9),true,(22761/200000)⟩⟩,
    ⟨.polynomial 36,[33, 24, 11, 78, 59],⟨areaIndex (4,7,8),true,(115269/1000000)⟩⟩, ⟨.polynomial 37,[106, 86, 24, 7, 59],⟨areaIndex (0,3,1),true,(98677/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(98677/1000000)⟩, ⟨areaIndex (4,7,8),true,(115269/1000000)⟩, ⟨areaIndex (2,4,9),true,(22761/200000)⟩,
    ⟨areaIndex (0,4,9),true,(15803/125000)⟩, ⟨areaIndex (2,3,4),true,(119687/1000000)⟩, ⟨areaIndex (0,3,4),true,(157113/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(120307/1000000)⟩, ⟨areaIndex (0,3,8),true,(142777/1000000)⟩, ⟨areaIndex (2,3,1),true,(22383/200000)⟩,
    ⟨areaIndex (3,7,8),true,(186/625)⟩, ⟨areaIndex (3,6,8),true,(380547/1000000)⟩, ⟨areaIndex (2,7,8),true,(82887/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 38,[102, 32, 101, 21, 16],⟨areaIndex (6,7,8),true,(180629/1000000)⟩⟩, ⟨.polynomial 39,[92, 77, 13, 78, 47],⟨areaIndex (2,4,6),true,(129167/1000000)⟩⟩,
    ⟨.polynomial 40,[104, 13, 16, 93, 48],⟨areaIndex (0,2,7),true,(169073/1000000)⟩⟩, ⟨.polynomial 10,[105, 12, 17, 87, 49],⟨areaIndex (0,3,7),true,(160141/1000000)⟩⟩,
    ⟨.polynomial 11,[95, 5, 15, 81, 50],⟨areaIndex (2,4,7),true,(117561/1000000)⟩⟩, ⟨.polynomial 41,[22, 58, 104, 14, 76],⟨areaIndex (0,3,8),false,(512859/1000000)⟩⟩,
    ⟨.polynomial 14,[107, 77, 105, 5, 23],⟨areaIndex (6,8,9),true,(20909/125000)⟩⟩, ⟨.polynomial 42,[22, 78, 106, 28, 27],⟨areaIndex (0,7,9),true,(139897/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[14, 6, 20, 59, 58, 57, 56],⟨areaIndex (2,6,9),true,(99219/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[106, 4, 20, 60, 59, 58, 57],⟨areaIndex (2,7,9),true,(164757/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[94, 87, 9, 61, 60, 59, 58],⟨areaIndex (6,7,9),true,(58449/500000)⟩⟩, ⟨.polynomial 43,[87, 4],⟨areaIndex (3,6,8),true,(211899/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(211899/500000)⟩, ⟨areaIndex (6,7,9),true,(58449/500000)⟩, ⟨areaIndex (2,7,9),true,(164757/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(99219/500000)⟩, ⟨areaIndex (0,7,9),true,(139897/1000000)⟩, ⟨areaIndex (6,8,9),true,(20909/125000)⟩,
    ⟨areaIndex (0,3,8),false,(512859/1000000)⟩, ⟨areaIndex (2,4,7),true,(117561/1000000)⟩, ⟨areaIndex (0,3,7),true,(160141/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(169073/1000000)⟩, ⟨areaIndex (2,4,6),true,(129167/1000000)⟩, ⟨areaIndex (6,7,8),true,(180629/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 44,[9, 114, 103],⟨areaIndex (0,2,6),true,(355073/1000000)⟩⟩, ⟨.polynomial 23,[9, 115, 97],⟨areaIndex (0,3,6),true,(346141/1000000)⟩⟩,
    ⟨.polynomial 24,[17, 113, 87],⟨areaIndex (0,4,8),true,(39053/125000)⟩⟩, ⟨.polynomial 0,[79, 117, 14],⟨areaIndex (0,7,8),false,(451837/1000000)⟩⟩,
    ⟨.polynomial 0,[80, 118, 30],⟨areaIndex (6,7,8),false,(160707/500000)⟩⟩, ⟨.polynomial 25,[81, 116, 10],⟨areaIndex (0,6,9),false,(232597/500000)⟩⟩,
    ⟨.polynomial 26,[120, 10, 7],⟨areaIndex (0,6,9),true,(69959/200000)⟩⟩, ⟨.polynomial 27,[11, 118, 90],⟨areaIndex (0,7,8),true,(325897/1000000)⟩⟩,
    ⟨.polynomial 28,[22, 108, 93],⟨areaIndex (2,4,8),true,(59961/200000)⟩⟩, ⟨.polynomial 29,[12, 109, 14],⟨areaIndex (2,6,8),true,(45871/100000)⟩⟩,
    ⟨.polynomial 30,[12, 110, 93],⟨areaIndex (2,7,8),true,(350757/1000000)⟩⟩, ⟨.polynomial 45,[131, 1, 10, 119, 85],⟨areaIndex (0,2,8),true,(162877/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(162877/1000000)⟩, ⟨areaIndex (2,7,8),true,(350757/1000000)⟩, ⟨areaIndex (2,6,8),true,(45871/100000)⟩,
    ⟨areaIndex (2,4,8),true,(59961/200000)⟩, ⟨areaIndex (0,7,8),true,(325897/1000000)⟩, ⟨areaIndex (0,6,9),true,(69959/200000)⟩,
    ⟨areaIndex (0,6,9),false,(232597/500000)⟩, ⟨areaIndex (6,7,8),false,(160707/500000)⟩, ⟨areaIndex (0,7,8),false,(451837/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(39053/125000)⟩, ⟨areaIndex (0,3,6),true,(346141/1000000)⟩, ⟨areaIndex (0,2,6),true,(355073/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 33,[132, 12, 10, 120, 86],⟨areaIndex (0,3,8),true,(154101/1000000)⟩⟩, ⟨.polynomial 33,[133, 13, 11, 121, 19],⟨areaIndex (2,3,6),true,(139617/1000000)⟩⟩,
    ⟨.polynomial 46,[26, 112, 1, 113, 81],⟨areaIndex (0,3,4),true,(168067/1000000)⟩⟩, ⟨.polynomial 6,[0, 100, 12, 112, 83],⟨areaIndex (0,4,9),true,(131043/1000000)⟩⟩,
    ⟨.polynomial 36,[23, 54, 7, 108, 89],⟨areaIndex (4,7,8),true,(7501/62500)⟩⟩, ⟨.polynomial 38,[131, 22, 130, 18, 11],⟨areaIndex (6,7,8),true,(103917/500000)⟩⟩,
    ⟨.polynomial 39,[121, 106, 8, 107, 13],⟨areaIndex (2,4,6),true,(31927/200000)⟩⟩, ⟨.polynomial 40,[133, 8, 11, 122, 14],⟨areaIndex (0,2,7),true,(195787/1000000)⟩⟩,
    ⟨.polynomial 10,[134, 41, 12, 116, 15],⟨areaIndex (0,3,7),true,(90203/500000)⟩⟩, ⟨.polynomial 11,[124, 4, 10, 110, 16],⟨areaIndex (2,4,7),true,(17027/125000)⟩⟩,
    ⟨.polynomial 47,[118, 5, 43, 111, 17],⟨areaIndex (3,4,7),true,(24167/200000)⟩⟩, ⟨.polynomial 12,[11, 23, 136, 131, 93],⟨areaIndex (0,3,8),true,(164667/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(164667/1000000)⟩, ⟨areaIndex (3,4,7),true,(24167/200000)⟩, ⟨areaIndex (2,4,7),true,(17027/125000)⟩,
    ⟨areaIndex (0,3,7),true,(90203/500000)⟩, ⟨areaIndex (0,2,7),true,(195787/1000000)⟩, ⟨areaIndex (2,4,6),true,(31927/200000)⟩,
    ⟨areaIndex (6,7,8),true,(103917/500000)⟩, ⟨areaIndex (4,7,8),true,(7501/62500)⟩, ⟨areaIndex (0,4,9),true,(131043/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(168067/1000000)⟩, ⟨areaIndex (2,3,6),true,(139617/1000000)⟩, ⟨areaIndex (0,3,8),true,(154101/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 48,[12, 107, 135, 13, 20],⟨areaIndex (2,8,9),true,(105719/1000000)⟩⟩, ⟨.polynomial 49,[101, 90, 136, 25, 30],⟨areaIndex (0,3,8),false,(436619/1000000)⟩⟩,
    ⟨.polynomial 41,[2, 109, 137, 47, 22],⟨areaIndex (3,8,9),true,(47573/500000)⟩⟩, ⟨.polynomial 50,[24, 9, 19, 115, 103],⟨areaIndex (4,7,8),true,(65641/500000)⟩⟩,
    ⟨.polynomial 14,[141, 111, 139, 10, 24],⟨areaIndex (6,8,9),true,(185621/1000000)⟩⟩, ⟨.polynomial 42,[22, 112, 140, 30, 61],⟨areaIndex (0,7,9),true,(150761/1000000)⟩⟩,
    ⟨.polynomial 18,[127, 1, 3, 117, 94],⟨areaIndex (3,6,9),true,(8423/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[17, 12, 21, 94, 93, 92, 91],⟨areaIndex (2,6,9),true,(232101/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[141, 10, 21, 95, 94, 93, 92],⟨areaIndex (2,7,9),true,(175083/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[10, 54, 96, 95, 94, 93],⟨areaIndex (3,7,9),true,(57059/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[130, 123, 16, 97, 96, 95, 94],⟨areaIndex (6,7,9),true,(62159/500000)⟩⟩, ⟨.polynomial 43,[123, 6],⟨areaIndex (3,6,8),true,(232083/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(232083/500000)⟩, ⟨areaIndex (6,7,9),true,(62159/500000)⟩, ⟨areaIndex (3,7,9),true,(57059/500000)⟩,
    ⟨areaIndex (2,7,9),true,(175083/1000000)⟩, ⟨areaIndex (2,6,9),true,(232101/1000000)⟩, ⟨areaIndex (3,6,9),true,(8423/50000)⟩,
    ⟨areaIndex (0,7,9),true,(150761/1000000)⟩, ⟨areaIndex (6,8,9),true,(185621/1000000)⟩, ⟨areaIndex (4,7,8),true,(65641/500000)⟩,
    ⟨areaIndex (3,8,9),true,(47573/500000)⟩, ⟨areaIndex (0,3,8),false,(436619/1000000)⟩, ⟨areaIndex (2,8,9),true,(105719/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 44,[16, 150, 139],⟨areaIndex (0,2,6),true,(381787/1000000)⟩⟩, ⟨.polynomial 23,[16, 151, 133],⟨areaIndex (0,3,6),true,(183203/500000)⟩⟩,
    ⟨.polynomial 24,[22, 149, 123],⟨areaIndex (0,4,8),true,(317043/1000000)⟩⟩, ⟨.polynomial 0,[115, 153, 21],⟨areaIndex (0,7,8),false,(53079/125000)⟩⟩,
    ⟨.polynomial 0,[116, 154, 32],⟨areaIndex (6,7,8),false,(306569/1000000)⟩⟩, ⟨.polynomial 25,[117, 152, 12],⟨areaIndex (0,6,9),false,(89369/200000)⟩⟩,
    ⟨.polynomial 26,[156, 12, 7],⟨areaIndex (0,6,9),true,(368079/1000000)⟩⟩, ⟨.polynomial 26,[1, 157, 8],⟨areaIndex (0,7,9),false,(229527/1000000)⟩⟩,
    ⟨.polynomial 27,[14, 155, 127],⟨areaIndex (0,7,8),true,(336761/1000000)⟩⟩, ⟨.polynomial 29,[13, 20, 16],⟨areaIndex (2,6,8),true,(523441/1000000)⟩⟩,
    ⟨.polynomial 30,[13, 21, 129],⟨areaIndex (2,7,8),true,(186901/500000)⟩⟩, ⟨.polynomial 51,[115, 144, 20],⟨areaIndex (4,8,9),false,(76427/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(76427/500000)⟩, ⟨areaIndex (2,7,8),true,(186901/500000)⟩, ⟨areaIndex (2,6,8),true,(523441/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(336761/1000000)⟩, ⟨areaIndex (0,7,9),false,(229527/1000000)⟩, ⟨areaIndex (0,6,9),true,(368079/1000000)⟩,
    ⟨areaIndex (0,6,9),false,(89369/200000)⟩, ⟨areaIndex (6,7,8),false,(306569/1000000)⟩, ⟨areaIndex (0,7,8),false,(53079/125000)⟩,
    ⟨areaIndex (0,4,8),true,(317043/1000000)⟩, ⟨areaIndex (0,3,6),true,(183203/500000)⟩, ⟨areaIndex (0,2,6),true,(381787/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 32,[14, 21, 131],⟨areaIndex (3,7,8),true,(37783/125000)⟩⟩, ⟨.polynomial 1,[169, 162, 12, 25, 129],⟨areaIndex (0,2,8),true,(173471/1000000)⟩⟩,
    ⟨.polynomial 52,[13, 161, 0, 7, 126],⟨areaIndex (0,2,9),true,(34239/250000)⟩⟩, ⟨.polynomial 53,[13, 6, 27, 165, 127],⟨areaIndex (0,3,7),true,(95597/500000)⟩⟩,
    ⟨.polynomial 45,[172, 6, 15, 160, 126],⟨areaIndex (0,2,8),true,(181179/1000000)⟩⟩, ⟨.polynomial 33,[173, 17, 15, 161, 27],⟨areaIndex (2,3,6),true,(11057/62500)⟩⟩,
    ⟨.polynomial 54,[174, 5, 2, 162, 28],⟨areaIndex (2,3,7),true,(52553/500000)⟩⟩, ⟨.polynomial 55,[13, 125, 18, 26, 168],⟨areaIndex (2,6,9),false,(84031/200000)⟩⟩,
    ⟨.polynomial 38,[170, 27, 169, 21, 14],⟨areaIndex (6,7,8),true,(7241/31250)⟩⟩, ⟨.polynomial 56,[3, 0, 160, 21, 127],⟨areaIndex (3,6,7),true,(20751/200000)⟩⟩,
    ⟨.polynomial 39,[161, 146, 12, 147, 17],⟨areaIndex (2,4,6),true,(187001/1000000)⟩⟩, ⟨.polynomial 57,[1, 147, 23, 148, 18],⟨areaIndex (3,4,6),true,(172283/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(172283/1000000)⟩, ⟨areaIndex (2,4,6),true,(187001/1000000)⟩, ⟨areaIndex (3,6,7),true,(20751/200000)⟩,
    ⟨areaIndex (6,7,8),true,(7241/31250)⟩, ⟨areaIndex (2,6,9),false,(84031/200000)⟩, ⟨areaIndex (2,3,7),true,(52553/500000)⟩,
    ⟨areaIndex (2,3,6),true,(11057/62500)⟩, ⟨areaIndex (0,2,8),true,(181179/1000000)⟩, ⟨areaIndex (0,3,7),true,(95597/500000)⟩,
    ⟨areaIndex (0,2,9),true,(34239/250000)⟩, ⟨areaIndex (0,2,8),true,(173471/1000000)⟩, ⟨areaIndex (3,7,8),true,(37783/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 40,[174, 13, 15, 163, 19],⟨areaIndex (0,2,7),true,(107777/500000)⟩⟩, ⟨.polynomial 58,[175, 144, 16, 26, 20],⟨areaIndex (0,7,9),true,(164773/1000000)⟩⟩,
    ⟨.polynomial 11,[165, 34, 15, 151, 21],⟨areaIndex (2,4,7),true,(153221/1000000)⟩⟩, ⟨.polynomial 12,[10, 27, 176, 171, 133],⟨areaIndex (0,3,8),true,(91623/500000)⟩⟩,
    ⟨.polynomial 49,[0, 35, 175, 28, 140],⟨areaIndex (3,8,9),true,(106389/1000000)⟩⟩, ⟨.polynomial 50,[26, 8, 20, 153, 141],⟨areaIndex (4,7,8),true,(144433/1000000)⟩⟩,
    ⟨.polynomial 59,[27, 149, 177, 0, 26],⟨areaIndex (4,8,9),true,(101069/1000000)⟩⟩, ⟨.polynomial 14,[180, 150, 178, 10, 27],⟨areaIndex (6,8,9),true,(202743/1000000)⟩⟩,
    ⟨.polynomial 60,[17, 37, 25, 175, 12],⟨areaIndex (0,3,9),true,(27277/200000)⟩⟩, ⟨.polynomial 61,[18, 152, 180, 36, 25],⟨areaIndex (2,8,9),true,(3951/31250)⟩⟩,
    ⟨.polynomial 62,[1, 3, 181, 167, 135],⟨areaIndex (0,4,9),true,(14473/100000)⟩⟩, ⟨.polynomial 15,[27, 23, 182, 157, 154],⟨areaIndex (0,4,9),false,(284249/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(284249/1000000)⟩, ⟨areaIndex (0,4,9),true,(14473/100000)⟩, ⟨areaIndex (2,8,9),true,(3951/31250)⟩,
    ⟨areaIndex (0,3,9),true,(27277/200000)⟩, ⟨areaIndex (6,8,9),true,(202743/1000000)⟩, ⟨areaIndex (4,8,9),true,(101069/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(144433/1000000)⟩, ⟨areaIndex (3,8,9),true,(106389/1000000)⟩, ⟨areaIndex (0,3,8),true,(91623/500000)⟩,
    ⟨areaIndex (2,4,7),true,(153221/1000000)⟩, ⟨areaIndex (0,7,9),true,(164773/1000000)⟩, ⟨areaIndex (0,2,7),true,(107777/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[18, 13, 26, 135, 134, 133, 132],⟨areaIndex (2,6,9),true,(274171/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[18, 10, 26, 136, 135, 134, 133],⟨areaIndex (2,7,9),true,(191509/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[16, 163, 17, 137, 136, 135, 134],⟨areaIndex (6,7,9),true,(133763/1000000)⟩⟩, ⟨.polynomial 43,[163, 7],⟨areaIndex (3,6,8),true,(250917/500000)⟩⟩,
    ⟨.polynomial 44,[15, 190, 179],⟨areaIndex (0,2,6),true,(200777/500000)⟩⟩, ⟨.polynomial 24,[6, 188, 10],⟨areaIndex (0,4,8),true,(338799/1000000)⟩⟩,
    ⟨.polynomial 0,[154, 192, 33],⟨areaIndex (6,7,8),false,(59141/200000)⟩⟩, ⟨.polynomial 25,[155, 190, 11],⟨areaIndex (0,6,9),false,(429723/1000000)⟩⟩,
    ⟨.polynomial 26,[194, 18, 5],⟨areaIndex (0,6,9),true,(24471/62500)⟩⟩, ⟨.polynomial 26,[1, 195, 6],⟨areaIndex (0,7,9),false,(2537/12500)⟩⟩,
    ⟨.polynomial 27,[20, 193, 165],⟨areaIndex (0,7,8),true,(350773/1000000)⟩⟩, ⟨.polynomial 29,[10, 13, 15],⟨areaIndex (2,6,8),true,(301673/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(301673/500000)⟩, ⟨areaIndex (0,7,8),true,(350773/1000000)⟩, ⟨areaIndex (0,7,9),false,(2537/12500)⟩,
    ⟨areaIndex (0,6,9),true,(24471/62500)⟩, ⟨areaIndex (0,6,9),false,(429723/1000000)⟩, ⟨areaIndex (6,7,8),false,(59141/200000)⟩,
    ⟨areaIndex (0,4,8),true,(338799/1000000)⟩, ⟨areaIndex (0,2,6),true,(200777/500000)⟩, ⟨areaIndex (3,6,8),true,(250917/500000)⟩,
    ⟨areaIndex (6,7,9),true,(133763/1000000)⟩, ⟨areaIndex (2,7,9),true,(191509/1000000)⟩, ⟨areaIndex (2,6,9),true,(274171/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 30,[10, 14, 167],⟨areaIndex (2,7,8),true,(410941/1000000)⟩⟩, ⟨.polynomial 51,[182, 20, 18],⟨areaIndex (3,4,8),true,(150229/500000)⟩⟩,
    ⟨.polynomial 51,[154, 183, 19],⟨areaIndex (3,8,9),false,(146931/1000000)⟩⟩, ⟨.polynomial 51,[155, 184, 22],⟨areaIndex (4,8,9),false,(141611/1000000)⟩⟩,
    ⟨.polynomial 1,[208, 201, 11, 24, 168],⟨areaIndex (0,2,8),true,(9403/50000)⟩⟩, ⟨.polynomial 52,[12, 200, 0, 8, 165],⟨areaIndex (0,2,9),true,(152973/1000000)⟩⟩,
    ⟨.polynomial 45,[210, 6, 13, 198, 164],⟨areaIndex (0,2,8),true,(25141/125000)⟩⟩, ⟨.polynomial 63,[31, 26, 188, 15, 159],⟨areaIndex (3,6,9),true,(95307/500000)⟩⟩,
    ⟨.polynomial 9,[206, 8, 205, 195, 13],⟨areaIndex (0,2,6),true,(204009/500000)⟩⟩, ⟨.polynomial 55,[13, 163, 0, 25, 206],⟨areaIndex (2,6,9),false,(19153/50000)⟩⟩,
    ⟨.polynomial 64,[183, 26, 182, 19, 15],⟨areaIndex (4,6,9),true,(13229/125000)⟩⟩, ⟨.polynomial 40,[209, 10, 12, 198, 16],⟨areaIndex (0,2,7),true,(239561/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(239561/1000000)⟩, ⟨areaIndex (4,6,9),true,(13229/125000)⟩, ⟨areaIndex (2,6,9),false,(19153/50000)⟩,
    ⟨areaIndex (0,2,6),true,(204009/500000)⟩, ⟨areaIndex (3,6,9),true,(95307/500000)⟩, ⟨areaIndex (0,2,8),true,(25141/125000)⟩,
    ⟨areaIndex (0,2,9),true,(152973/1000000)⟩, ⟨areaIndex (0,2,8),true,(9403/50000)⟩, ⟨areaIndex (4,8,9),false,(141611/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146931/1000000)⟩, ⟨areaIndex (3,4,8),true,(150229/500000)⟩, ⟨areaIndex (2,7,8),true,(410941/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 65,[0, 179, 13, 22, 14],⟨areaIndex (2,7,8),true,(440753/1000000)⟩⟩, ⟨.polynomial 58,[211, 180, 14, 22, 18],⟨areaIndex (0,7,9),true,(187921/1000000)⟩⟩,
    ⟨.polynomial 58,[212, 181, 15, 23, 16],⟨areaIndex (6,7,8),true,(54759/200000)⟩⟩, ⟨.polynomial 58,[17, 20, 213, 182, 24],⟨areaIndex (0,7,8),false,(192009/500000)⟩⟩,
    ⟨.polynomial 48,[9, 183, 211, 3, 0],⟨areaIndex (2,8,9),true,(19431/125000)⟩⟩, ⟨.polynomial 50,[23, 2, 18, 189, 177],⟨areaIndex (4,7,8),true,(172831/1000000)⟩⟩,
    ⟨.polynomial 59,[24, 185, 213, 0, 2],⟨areaIndex (4,8,9),true,(1936/15625)⟩⟩, ⟨.polynomial 14,[216, 186, 214, 4, 3],⟨areaIndex (6,8,9),true,(29297/125000)⟩⟩,
    ⟨.polynomial 66,[212, 1, 3, 18, 17],⟨areaIndex (2,4,8),true,(396299/1000000)⟩⟩, ⟨.polynomial 67,[0, 1, 4, 193, 175],⟨areaIndex (4,8,9),true,(132331/1000000)⟩⟩,
    ⟨.polynomial 60,[16, 14, 25, 213, 12],⟨areaIndex (0,3,9),true,(85589/500000)⟩⟩, ⟨.polynomial 68,[0, 12, 26, 204, 35],⟨areaIndex (3,6,9),true,(38367/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(38367/200000)⟩, ⟨areaIndex (0,3,9),true,(85589/500000)⟩, ⟨areaIndex (4,8,9),true,(132331/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(396299/1000000)⟩, ⟨areaIndex (6,8,9),true,(29297/125000)⟩, ⟨areaIndex (4,8,9),true,(1936/15625)⟩,
    ⟨areaIndex (4,7,8),true,(172831/1000000)⟩, ⟨areaIndex (2,8,9),true,(19431/125000)⟩, ⟨areaIndex (0,7,8),false,(192009/500000)⟩,
    ⟨areaIndex (6,7,8),true,(54759/200000)⟩, ⟨areaIndex (0,7,9),true,(187921/1000000)⟩, ⟨areaIndex (2,7,8),true,(440753/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 62,[1, 2, 219, 205, 21],⟨areaIndex (0,4,9),true,(213033/1000000)⟩⟩, ⟨.polynomial 69,[2, 34, 11, 1, 29],⟨areaIndex (3,7,9),true,(68587/500000)⟩⟩,
    ⟨.polynomial 70,[3, 193, 221, 0, 23],⟨areaIndex (0,7,9),true,(195171/1000000)⟩⟩, ⟨.polynomial 71,[2, 36, 0, 16, 31],⟨areaIndex (4,7,9),true,(57189/500000)⟩⟩,
    ⟨.polynomial 15,[3, 195, 223, 0, 24],⟨areaIndex (0,7,9),true,(10751/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(10751/50000)⟩, ⟨areaIndex (4,7,9),true,(57189/500000)⟩, ⟨areaIndex (0,7,9),true,(195171/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(68587/500000)⟩, ⟨areaIndex (0,4,9),true,(213033/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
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
  exact false_of_endpoints (l := 0) (u := 31)
    (index := areaIndex (0,7,9)) (low := (10751/50000)) (high := (2537/12500)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
