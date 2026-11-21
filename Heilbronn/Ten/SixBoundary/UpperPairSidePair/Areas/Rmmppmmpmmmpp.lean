module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpmmmpp

/-! Scalar-area row `rmmppmmpmmmpp` of the six-contact IIRR proof. -/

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


namespace rmmppmmpmmmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩,
    ⟨areaIndex (0,2,1),false,(893109/4646561)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(279/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(279/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,1) true ((893109/4646561)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,1) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,5⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,3,4,6⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨5,0,3,4,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.quad (2,8,4,5) [6, 7, 9] true)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.quad (3,8,4,5) [6, 7, 9] true)

def clause24 : Clause := [(rel24.index facts true).getD []]

def terms25 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply signed_clause hs terms25 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel26 : Relation := (.fan (0,2,8) 9)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.fan (0,4,6) 7)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (2,4,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (2,5,6) 7)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (2,5,8) 9)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (4,5,7) 6)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨0,2,4,1,6⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨0,2,4,6,7⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨0,2,5,1,6⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨6,0,2,4,7⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (0,2,6) 7)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.fan (2,4,5) 6)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (3,4,5) 6)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (3,4,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨6,0,2,5,7⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨5,3,4,8,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨2,0,4,5,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨6,2,4,5,1⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨6,4,5,1,7⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.fan (2,4,5) 7)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.fan (2,4,1) 6)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.fan (2,1,6) 7)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨0,2,4,5,6⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨2,0,4,1,7⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 7, 9] true (by decide +kernel),
    clause25_holds p hs,
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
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
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[15, 42, 29],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[15, 48, 28],⟨areaIndex (0,5,6),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 2,[15, 49, 26],⟨areaIndex (0,1,6),false,(223233/500000)⟩⟩, ⟨.polynomial 3,[9, 32, 23],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩,
    ⟨.polynomial 4,[60, 53, 59, 55, 23],⟨areaIndex (0,3,5),true,(108407/1000000)⟩⟩, ⟨.polynomial 5,[61, 53, 59, 56, 21],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[0, 50, 60, 55, 19],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩, ⟨.polynomial 7,[0, 52, 59, 56, 19],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩,
    ⟨.polynomial 7,[1, 53, 60, 57, 27],⟨areaIndex (0,5,8),true,(11997/40000)⟩⟩, ⟨.polynomial 8,[65, 47, 2, 50, 28],⟨areaIndex (2,3,5),true,(108731/1000000)⟩⟩,
    ⟨.polynomial 9,[5, 43, 60, 44, 16],⟨areaIndex (0,3,4),true,(297641/1000000)⟩⟩, ⟨.polynomial 9,[6, 44, 61, 45, 28],⟨areaIndex (3,5,8),true,(283151/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(297641/1000000)⟩, ⟨areaIndex (2,3,5),true,(108731/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(11997/40000)⟩, ⟨areaIndex (0,2,4),true,(123703/500000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (0,3,5),true,(108407/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩,
    ⟨areaIndex (0,1,6),false,(223233/500000)⟩, ⟨areaIndex (0,5,6),false,(384997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[2, 44, 51, 46, 8],⟨areaIndex (2,3,4),true,(65931/500000)⟩⟩, ⟨.polynomial 11,[47, 42, 45, 1, 20],⟨areaIndex (3,5,9),true,(53299/200000)⟩⟩,
    ⟨.polynomial 12,[3, 39, 63, 47, 22],⟨areaIndex (0,4,8),true,(253981/1000000)⟩⟩, ⟨.polynomial 13,[64, 39, 62, 43, 28],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 14,[3, 39, 53, 48, 23],⟨areaIndex (2,4,9),true,(112053/1000000)⟩⟩, ⟨.polynomial 15,[51, 40, 49, 42, 24],⟨areaIndex (4,5,9),true,(53659/250000)⟩⟩,
    ⟨.polynomial 16,[11, 52, 67, 8, 29],⟨areaIndex (0,3,5),true,(7901/50000)⟩⟩, ⟨.polynomial 17,[0, 3, 68, 50, 27],⟨areaIndex (0,5,6),true,(30283/125000)⟩⟩,
    ⟨.polynomial 18,[1, 2, 69, 6, 28],⟨areaIndex (0,5,9),true,(125589/500000)⟩⟩, ⟨.polynomial 19,[11, 47, 59, 51, 29],⟨areaIndex (2,5,7),true,(54443/500000)⟩⟩,
    ⟨.polynomial 20,[69, 43, 65, 6, 20],⟨areaIndex (4,6,7),true,(94101/1000000)⟩⟩, ⟨.polynomial 21,[8, 58, 65, 60, 27],⟨areaIndex (0,2,8),true,(79947/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79947/250000)⟩, ⟨areaIndex (4,6,7),true,(94101/1000000)⟩, ⟨areaIndex (2,5,7),true,(54443/500000)⟩,
    ⟨areaIndex (0,5,9),true,(125589/500000)⟩, ⟨areaIndex (0,5,6),true,(30283/125000)⟩, ⟨areaIndex (0,3,5),true,(7901/50000)⟩,
    ⟨areaIndex (4,5,9),true,(53659/250000)⟩, ⟨areaIndex (2,4,9),true,(112053/1000000)⟩, ⟨areaIndex (4,5,6),true,(110559/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(253981/1000000)⟩, ⟨areaIndex (3,5,9),true,(53299/200000)⟩, ⟨areaIndex (2,3,4),true,(65931/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[3, 53, 66, 10, 23],⟨areaIndex (5,8,9),true,(131741/1000000)⟩⟩, ⟨.polynomial 23,[30],⟨areaIndex (2,5,8),true,(181919/500000)⟩⟩,
    ⟨.polynomial 24,[31],⟨areaIndex (3,5,8),true,(181919/500000)⟩⟩, ⟨.polynomial 24,[33],⟨areaIndex (4,5,8),true,(134913/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[84, 20, 4, 31, 30, 29, 28],⟨areaIndex (0,2,9),true,(98481/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[10, 78, 20, 32, 31, 30, 29],⟨areaIndex (0,5,9),true,(342897/1000000)⟩⟩,
    ⟨.polynomial 25,[15, 72],⟨areaIndex (0,3,8),true,(89247/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[21, 69, 5, 34, 33, 32, 31],⟨areaIndex (2,5,9),true,(84481/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[66, 5, 35, 34, 33, 32],⟨areaIndex (3,5,9),true,(288501/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[39, 5, 36, 35, 34, 33],⟨areaIndex (5,8,9),false,(134149/500000)⟩⟩,
    ⟨.polynomial 26,[5, 76, 69],⟨areaIndex (0,2,8),true,(191481/500000)⟩⟩, ⟨.polynomial 1,[49, 15, 19],⟨areaIndex (0,4,6),false,(202087/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(202087/500000)⟩, ⟨areaIndex (0,2,8),true,(191481/500000)⟩, ⟨areaIndex (5,8,9),false,(134149/500000)⟩,
    ⟨areaIndex (3,5,9),true,(288501/1000000)⟩, ⟨areaIndex (2,5,9),true,(84481/250000)⟩, ⟨areaIndex (0,3,8),true,(89247/250000)⟩,
    ⟨areaIndex (0,5,9),true,(342897/1000000)⟩, ⟨areaIndex (0,2,9),true,(98481/500000)⟩, ⟨areaIndex (4,5,8),true,(134913/500000)⟩,
    ⟨areaIndex (3,5,8),true,(181919/500000)⟩, ⟨areaIndex (2,5,8),true,(181919/500000)⟩, ⟨areaIndex (5,8,9),true,(131741/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 27,[82, 79, 13],⟨areaIndex (0,4,6),true,(280101/1000000)⟩⟩, ⟨.polynomial 28,[20, 72, 60],⟨areaIndex (2,4,8),true,(298053/1000000)⟩⟩,
    ⟨.polynomial 29,[16, 74, 59],⟨areaIndex (2,5,6),true,(147443/500000)⟩⟩, ⟨.polynomial 30,[7, 74, 14],⟨areaIndex (2,5,8),true,(112533/200000)⟩⟩,
    ⟨.polynomial 3,[7, 69, 15],⟨areaIndex (3,5,8),true,(256621/500000)⟩⟩, ⟨.polynomial 3,[47, 70, 16],⟨areaIndex (3,5,9),false,(527411/1000000)⟩⟩,
    ⟨.polynomial 31,[26, 19, 63],⟨areaIndex (4,5,7),true,(14883/50000)⟩⟩, ⟨.polynomial 6,[35, 87, 97, 92, 56],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 29, 9, 93, 56],⟨areaIndex (0,2,4),true,(178959/500000)⟩⟩, ⟨.polynomial 32,[64, 42, 63, 9, 93],⟨areaIndex (0,2,6),false,(136569/250000)⟩⟩,
    ⟨.polynomial 33,[1, 89, 99, 92, 10],⟨areaIndex (0,2,7),true,(73277/500000)⟩⟩, ⟨.polynomial 34,[101, 27, 100, 91, 44],⟨areaIndex (0,2,5),true,(5429/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(5429/50000)⟩, ⟨areaIndex (0,2,7),true,(73277/500000)⟩, ⟨areaIndex (0,2,6),false,(136569/250000)⟩,
    ⟨areaIndex (0,2,4),true,(178959/500000)⟩, ⟨areaIndex (0,2,5),true,(106969/1000000)⟩, ⟨areaIndex (4,5,7),true,(14883/50000)⟩,
    ⟨areaIndex (3,5,9),false,(527411/1000000)⟩, ⟨areaIndex (3,5,8),true,(256621/500000)⟩, ⟨areaIndex (2,5,8),true,(112533/200000)⟩,
    ⟨areaIndex (2,5,6),true,(147443/500000)⟩, ⟨areaIndex (2,4,8),true,(298053/1000000)⟩, ⟨areaIndex (0,4,6),true,(280101/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 8,[104, 86, 0, 35, 67],⟨areaIndex (2,3,5),true,(116803/1000000)⟩⟩, ⟨.polynomial 9,[30, 82, 18, 83, 55],⟨areaIndex (0,3,4),true,(388003/1000000)⟩⟩,
    ⟨.polynomial 10,[1, 82, 89, 84, 8],⟨areaIndex (2,3,4),true,(142971/1000000)⟩⟩, ⟨.polynomial 11,[85, 80, 83, 10, 58],⟨areaIndex (3,5,9),true,(329247/1000000)⟩⟩,
    ⟨.polynomial 35,[7, 36, 15, 90, 66],⟨areaIndex (2,4,6),true,(61813/200000)⟩⟩, ⟨.polynomial 36,[3, 37, 16, 87, 67],⟨areaIndex (3,4,6),true,(156729/500000)⟩⟩,
    ⟨.polynomial 12,[4, 26, 103, 87, 62],⟨areaIndex (0,4,8),true,(68473/200000)⟩⟩, ⟨.polynomial 13,[104, 79, 18, 83, 68],⟨areaIndex (4,5,6),true,(27671/250000)⟩⟩,
    ⟨.polynomial 14,[5, 79, 18, 88, 63],⟨areaIndex (2,4,9),true,(120279/1000000)⟩⟩, ⟨.polynomial 16,[9, 91, 106, 8, 68],⟨areaIndex (0,3,5),true,(10907/62500)⟩⟩,
    ⟨.polynomial 37,[10, 30, 107, 18, 69],⟨areaIndex (0,5,8),true,(93671/200000)⟩⟩, ⟨.polynomial 17,[1, 3, 108, 90, 67],⟨areaIndex (0,5,6),true,(244381/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(244381/1000000)⟩, ⟨areaIndex (0,5,8),true,(93671/200000)⟩, ⟨areaIndex (0,3,5),true,(10907/62500)⟩,
    ⟨areaIndex (2,4,9),true,(120279/1000000)⟩, ⟨areaIndex (4,5,6),true,(27671/250000)⟩, ⟨areaIndex (0,4,8),true,(68473/200000)⟩,
    ⟨areaIndex (3,4,6),true,(156729/500000)⟩, ⟨areaIndex (2,4,6),true,(61813/200000)⟩, ⟨areaIndex (3,5,9),true,(329247/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(142971/1000000)⟩, ⟨areaIndex (0,3,4),true,(388003/1000000)⟩, ⟨areaIndex (2,3,5),true,(116803/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 19,[11, 17, 98, 90, 68],⟨areaIndex (2,5,7),true,(28493/250000)⟩⟩, ⟨.polynomial 38,[24, 97, 104, 8, 15],⟨areaIndex (4,6,7),true,(100301/1000000)⟩⟩,
    ⟨.polynomial 21,[7, 97, 104, 24, 66],⟨areaIndex (0,2,8),true,(1537/4000)⟩⟩, ⟨.polynomial 39,[8, 92, 105, 96, 78],⟨areaIndex (4,8,9),true,(13099/125000)⟩⟩,
    ⟨.polynomial 22,[34, 93, 106, 12, 30],⟨areaIndex (0,3,9),true,(29123/125000)⟩⟩, ⟨.polynomial 22,[35, 94, 107, 13, 64],⟨areaIndex (5,8,9),true,(42763/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[122, 21, 3, 69, 68, 67, 66],⟨areaIndex (0,2,9),true,(122341/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[9, 116, 8, 70, 69, 68, 67],⟨areaIndex (0,5,9),true,(396329/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[19, 106, 28, 71, 70, 69, 68],⟨areaIndex (2,5,9),true,(395819/1000000)⟩⟩, ⟨.polynomial 40,[22, 112, 105],⟨areaIndex (0,2,6),true,(166277/500000)⟩⟩,
    ⟨.polynomial 26,[3, 112, 105],⟨areaIndex (0,2,8),true,(215341/500000)⟩⟩, ⟨.polynomial 0,[6, 113, 100],⟨areaIndex (0,3,8),true,(52373/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(52373/125000)⟩, ⟨areaIndex (0,2,8),true,(215341/500000)⟩, ⟨areaIndex (0,2,6),true,(166277/500000)⟩,
    ⟨areaIndex (2,5,9),true,(395819/1000000)⟩, ⟨areaIndex (0,5,9),true,(396329/1000000)⟩, ⟨areaIndex (0,2,9),true,(122341/500000)⟩,
    ⟨areaIndex (5,8,9),true,(42763/250000)⟩, ⟨areaIndex (0,3,9),true,(29123/125000)⟩, ⟨areaIndex (4,8,9),true,(13099/125000)⟩,
    ⟨areaIndex (0,2,8),true,(1537/4000)⟩, ⟨areaIndex (4,6,7),true,(100301/1000000)⟩, ⟨areaIndex (2,5,7),true,(28493/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 1,[86, 12, 16],⟨areaIndex (0,4,6),false,(100483/250000)⟩⟩, ⟨.polynomial 1,[87, 36, 17],⟨areaIndex (0,5,6),false,(91553/250000)⟩⟩,
    ⟨.polynomial 2,[87, 37, 98],⟨areaIndex (0,1,6),false,(89073/200000)⟩⟩, ⟨.polynomial 27,[121, 118, 13],⟨areaIndex (0,4,6),true,(286301/1000000)⟩⟩,
    ⟨.polynomial 41,[23, 37, 20],⟨areaIndex (2,4,5),true,(142927/200000)⟩⟩, ⟨.polynomial 41,[88, 38, 21],⟨areaIndex (2,4,6),false,(49073/100000)⟩⟩,
    ⟨.polynomial 28,[21, 113, 14],⟨areaIndex (2,4,8),true,(318071/1000000)⟩⟩, ⟨.polynomial 29,[18, 115, 100],⟨areaIndex (2,5,6),true,(74993/250000)⟩⟩,
    ⟨.polynomial 30,[11, 115, 14],⟨areaIndex (2,5,8),true,(659871/1000000)⟩⟩, ⟨.polynomial 42,[27, 112, 25],⟨areaIndex (3,4,5),true,(351571/500000)⟩⟩,
    ⟨.polynomial 43,[114, 111, 18],⟨areaIndex (3,4,8),true,(36349/125000)⟩⟩, ⟨.polynomial 3,[31, 112, 17],⟨areaIndex (3,5,8),true,(593299/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(593299/1000000)⟩, ⟨areaIndex (3,4,8),true,(36349/125000)⟩, ⟨areaIndex (3,4,5),true,(351571/500000)⟩,
    ⟨areaIndex (2,5,8),true,(659871/1000000)⟩, ⟨areaIndex (2,5,6),true,(74993/250000)⟩, ⟨areaIndex (2,4,8),true,(318071/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(49073/100000)⟩, ⟨areaIndex (2,4,5),true,(142927/200000)⟩, ⟨areaIndex (0,4,6),true,(286301/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(89073/200000)⟩, ⟨areaIndex (0,5,6),false,(91553/250000)⟩, ⟨areaIndex (0,4,6),false,(100483/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 3,[90, 113, 18],⟨areaIndex (3,5,9),false,(4881/10000)⟩⟩, ⟨.polynomial 31,[29, 23, 106],⟨areaIndex (4,5,7),true,(60797/200000)⟩⟩,
    ⟨.polynomial 6,[41, 130, 140, 135, 99],⟨areaIndex (0,2,5),true,(59763/500000)⟩⟩, ⟨.polynomial 7,[0, 32, 16, 136, 99],⟨areaIndex (0,2,4),true,(83037/200000)⟩⟩,
    ⟨.polynomial 32,[107, 13, 106, 15, 136],⟨areaIndex (0,2,6),false,(68073/125000)⟩⟩, ⟨.polynomial 33,[1, 132, 19, 135, 16],⟨areaIndex (0,2,7),true,(173013/1000000)⟩⟩,
    ⟨.polynomial 34,[144, 30, 20, 134, 15],⟨areaIndex (0,2,5),true,(60237/500000)⟩⟩, ⟨.polynomial 44,[147, 7, 33, 131, 106],⟨areaIndex (2,3,5),true,(12949/100000)⟩⟩,
    ⟨.polynomial 9,[34, 9, 20, 10, 98],⟨areaIndex (0,3,4),true,(28697/62500)⟩⟩, ⟨.polynomial 10,[1, 125, 132, 11, 8],⟨areaIndex (2,3,4),true,(31729/200000)⟩⟩,
    ⟨.polynomial 11,[12, 123, 126, 10, 101],⟨areaIndex (3,5,9),true,(176787/500000)⟩⟩, ⟨.polynomial 36,[2, 39, 19, 13, 109],⟨areaIndex (3,4,6),true,(333067/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(333067/1000000)⟩, ⟨areaIndex (3,5,9),true,(176787/500000)⟩, ⟨areaIndex (2,3,4),true,(31729/200000)⟩,
    ⟨areaIndex (0,3,4),true,(28697/62500)⟩, ⟨areaIndex (2,3,5),true,(12949/100000)⟩, ⟨areaIndex (0,2,5),true,(60237/500000)⟩,
    ⟨areaIndex (0,2,7),true,(173013/1000000)⟩, ⟨areaIndex (0,2,6),false,(68073/125000)⟩, ⟨areaIndex (0,2,4),true,(83037/200000)⟩,
    ⟨areaIndex (0,2,5),true,(59763/500000)⟩, ⟨areaIndex (4,5,7),true,(60797/200000)⟩, ⟨areaIndex (3,5,9),false,(4881/10000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 12,[3, 68, 145, 13, 104],⟨areaIndex (0,4,8),true,(373789/1000000)⟩⟩, ⟨.polynomial 13,[146, 121, 21, 125, 110],⟨areaIndex (4,5,6),true,(27847/250000)⟩⟩,
    ⟨.polynomial 14,[4, 34, 19, 130, 105],⟨areaIndex (2,4,9),true,(135499/1000000)⟩⟩, ⟨.polynomial 16,[8, 17, 148, 7, 110],⟨areaIndex (0,3,5),true,(97387/500000)⟩⟩,
    ⟨.polynomial 37,[9, 72, 149, 19, 111],⟨areaIndex (0,5,8),true,(273601/500000)⟩⟩, ⟨.polynomial 19,[9, 15, 24, 131, 109],⟨areaIndex (2,5,7),true,(15181/125000)⟩⟩,
    ⟨.polynomial 45,[32, 4, 26, 22, 24],⟨areaIndex (0,5,6),true,(250493/1000000)⟩⟩, ⟨.polynomial 45,[33, 5, 27, 23, 29],⟨areaIndex (2,4,6),true,(67133/200000)⟩⟩,
    ⟨.polynomial 38,[28, 140, 147, 0, 15],⟨areaIndex (4,6,7),true,(53107/500000)⟩⟩, ⟨.polynomial 46,[2, 141, 148, 25, 16],⟨areaIndex (5,6,7),true,(23501/250000)⟩⟩,
    ⟨.polynomial 47,[30, 128, 3, 130, 31],⟨areaIndex (4,5,6),true,(112091/1000000)⟩⟩, ⟨.polynomial 39,[10, 136, 149, 24, 122],⟨areaIndex (4,8,9),true,(112081/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(112081/1000000)⟩, ⟨areaIndex (4,5,6),true,(112091/1000000)⟩, ⟨areaIndex (5,6,7),true,(23501/250000)⟩,
    ⟨areaIndex (4,6,7),true,(53107/500000)⟩, ⟨areaIndex (2,4,6),true,(67133/200000)⟩, ⟨areaIndex (0,5,6),true,(250493/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(15181/125000)⟩, ⟨areaIndex (0,5,8),true,(273601/500000)⟩, ⟨areaIndex (0,3,5),true,(97387/500000)⟩,
    ⟨areaIndex (2,4,9),true,(135499/1000000)⟩, ⟨areaIndex (4,5,6),true,(27847/250000)⟩, ⟨areaIndex (0,4,8),true,(373789/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 48,[7, 137, 150, 24, 123],⟨areaIndex (5,8,9),true,(24043/125000)⟩⟩, ⟨.polynomial 49,[41, 144, 151, 40, 75],⟨areaIndex (0,2,9),true,(274581/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[10, 159, 9, 113, 112, 111, 110],⟨areaIndex (0,5,9),true,(427043/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[19, 34, 30, 114, 113, 112, 111],⟨areaIndex (2,5,9),true,(108431/250000)⟩⟩,
    ⟨.polynomial 40,[22, 155, 148],⟨areaIndex (0,2,6),true,(359013/1000000)⟩⟩, ⟨.polynomial 26,[3, 155, 148],⟨areaIndex (0,2,8),true,(460581/1000000)⟩⟩,
    ⟨.polynomial 1,[128, 11, 7],⟨areaIndex (0,4,6),false,(394413/1000000)⟩⟩, ⟨.polynomial 1,[129, 39, 8],⟨areaIndex (0,5,6),false,(71721/200000)⟩⟩,
    ⟨.polynomial 2,[129, 40, 140],⟨areaIndex (0,1,6),false,(87833/200000)⟩⟩, ⟨.polynomial 27,[163, 160, 12],⟨areaIndex (0,4,6),true,(146107/500000)⟩⟩,
    ⟨.polynomial 41,[14, 38, 11],⟨areaIndex (2,4,5),true,(46733/62500)⟩⟩, ⟨.polynomial 41,[130, 39, 12],⟨areaIndex (2,4,6),false,(484237/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(484237/1000000)⟩, ⟨areaIndex (2,4,5),true,(46733/62500)⟩, ⟨areaIndex (0,4,6),true,(146107/500000)⟩,
    ⟨areaIndex (0,1,6),false,(87833/200000)⟩, ⟨areaIndex (0,5,6),false,(71721/200000)⟩, ⟨areaIndex (0,4,6),false,(394413/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(460581/1000000)⟩, ⟨areaIndex (0,2,6),true,(359013/1000000)⟩, ⟨areaIndex (2,5,9),true,(108431/250000)⟩,
    ⟨areaIndex (0,5,9),true,(427043/1000000)⟩, ⟨areaIndex (0,2,9),true,(274581/1000000)⟩, ⟨areaIndex (5,8,9),true,(24043/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 28,[21, 155, 12],⟨areaIndex (2,4,8),true,(17029/50000)⟩⟩, ⟨.polynomial 29,[19, 157, 15],⟨areaIndex (2,5,6),true,(77113/250000)⟩⟩,
    ⟨.polynomial 30,[10, 157, 13],⟨areaIndex (2,5,8),true,(179767/250000)⟩⟩, ⟨.polynomial 42,[27, 154, 16],⟨areaIndex (3,4,5),true,(362079/500000)⟩⟩,
    ⟨.polynomial 43,[156, 153, 16],⟨areaIndex (3,4,8),true,(298081/1000000)⟩⟩, ⟨.polynomial 3,[30, 154, 16],⟨areaIndex (3,5,8),true,(319459/500000)⟩⟩,
    ⟨.polynomial 3,[132, 155, 17],⟨areaIndex (3,5,9),false,(58351/125000)⟩⟩, ⟨.polynomial 31,[20, 22, 21],⟨areaIndex (4,5,7),true,(312309/1000000)⟩⟩,
    ⟨.polynomial 6,[40, 172, 182, 177, 141],⟨areaIndex (0,2,5),true,(126033/1000000)⟩⟩, ⟨.polynomial 7,[0, 32, 15, 178, 141],⟨areaIndex (0,2,4),true,(224049/500000)⟩⟩,
    ⟨.polynomial 32,[149, 13, 148, 15, 178],⟨areaIndex (0,2,6),false,(53647/100000)⟩⟩, ⟨.polynomial 33,[1, 174, 18, 177, 16],⟨areaIndex (0,2,7),true,(190311/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(190311/1000000)⟩, ⟨areaIndex (0,2,6),false,(53647/100000)⟩, ⟨areaIndex (0,2,4),true,(224049/500000)⟩,
    ⟨areaIndex (0,2,5),true,(126033/1000000)⟩, ⟨areaIndex (4,5,7),true,(312309/1000000)⟩, ⟨areaIndex (3,5,9),false,(58351/125000)⟩,
    ⟨areaIndex (3,5,8),true,(319459/500000)⟩, ⟨areaIndex (3,4,8),true,(298081/1000000)⟩, ⟨areaIndex (3,4,5),true,(362079/500000)⟩,
    ⟨areaIndex (2,5,8),true,(179767/250000)⟩, ⟨areaIndex (2,5,6),true,(77113/250000)⟩, ⟨areaIndex (2,4,8),true,(17029/50000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 34,[186, 29, 19, 176, 15],⟨areaIndex (0,2,5),true,(8067/62500)⟩⟩, ⟨.polynomial 44,[189, 7, 33, 173, 148],⟨areaIndex (2,3,5),true,(140601/1000000)⟩⟩,
    ⟨.polynomial 11,[10, 163, 166, 8, 141],⟨areaIndex (3,5,9),true,(92937/250000)⟩⟩, ⟨.polynomial 50,[5, 107, 184, 14, 146],⟨areaIndex (0,4,8),true,(199303/500000)⟩⟩,
    ⟨.polynomial 16,[3, 12, 185, 2, 147],⟨areaIndex (0,3,5),true,(213149/1000000)⟩⟩, ⟨.polynomial 37,[4, 109, 186, 14, 148],⟨areaIndex (0,5,8),true,(297813/500000)⟩⟩,
    ⟨.polynomial 19,[4, 10, 19, 168, 146],⟨areaIndex (2,5,7),true,(651/5000)⟩⟩, ⟨.polynomial 51,[15, 30, 4, 111, 145],⟨areaIndex (4,5,9),true,(63709/200000)⟩⟩,
    ⟨.polynomial 45,[27, 33, 22, 18, 20],⟨areaIndex (0,5,6),true,(6731/25000)⟩⟩, ⟨.polynomial 45,[28, 34, 23, 19, 25],⟨areaIndex (2,4,6),true,(90891/250000)⟩⟩,
    ⟨.polynomial 38,[24, 178, 185, 0, 11],⟨areaIndex (4,6,7),true,(56841/500000)⟩⟩, ⟨.polynomial 46,[2, 179, 186, 21, 12],⟨areaIndex (5,6,7),true,(50073/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(50073/500000)⟩, ⟨areaIndex (4,6,7),true,(56841/500000)⟩, ⟨areaIndex (2,4,6),true,(90891/250000)⟩,
    ⟨areaIndex (0,5,6),true,(6731/25000)⟩, ⟨areaIndex (4,5,9),true,(63709/200000)⟩, ⟨areaIndex (2,5,7),true,(651/5000)⟩,
    ⟨areaIndex (0,5,8),true,(297813/500000)⟩, ⟨areaIndex (0,3,5),true,(213149/1000000)⟩, ⟨areaIndex (0,4,8),true,(199303/500000)⟩,
    ⟨areaIndex (3,5,9),true,(92937/250000)⟩, ⟨areaIndex (2,3,5),true,(140601/1000000)⟩, ⟨areaIndex (0,2,5),true,(8067/62500)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 47,[26, 166, 3, 168, 27],⟨areaIndex (4,5,6),true,(7431/62500)⟩⟩, ⟨.polynomial 39,[9, 174, 187, 20, 160],⟨areaIndex (4,8,9),true,(23499/200000)⟩⟩,
    ⟨.polynomial 48,[8, 175, 188, 20, 161],⟨areaIndex (5,8,9),true,(41641/200000)⟩⟩, ⟨.polynomial 49,[36, 182, 189, 35, 113],⟨areaIndex (0,2,9),true,(298367/1000000)⟩⟩,
    ⟨.polynomial 52,[187, 8, 36, 180, 21],⟨areaIndex (2,4,9),true,(149871/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[12, 198, 11, 152, 151, 150, 149],⟨areaIndex (0,5,9),true,(224301/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[16, 31, 27, 153, 152, 151, 150],⟨areaIndex (2,5,9),true,(57993/125000)⟩⟩, ⟨.polynomial 40,[19, 194, 187],⟨areaIndex (0,2,6),true,(376311/1000000)⟩⟩,
    ⟨.polynomial 26,[4, 194, 187],⟨areaIndex (0,2,8),true,(484367/1000000)⟩⟩, ⟨.polynomial 1,[167, 12, 8],⟨areaIndex (0,4,6),false,(368861/1000000)⟩⟩,
    ⟨.polynomial 1,[168, 36, 9],⟨areaIndex (0,5,6),false,(345887/1000000)⟩⟩, ⟨.polynomial 2,[168, 37, 179],⟨areaIndex (0,1,6),false,(108313/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(108313/250000)⟩, ⟨areaIndex (0,5,6),false,(345887/1000000)⟩, ⟨areaIndex (0,4,6),false,(368861/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(484367/1000000)⟩, ⟨areaIndex (0,2,6),true,(376311/1000000)⟩, ⟨areaIndex (2,5,9),true,(57993/125000)⟩,
    ⟨areaIndex (0,5,9),true,(224301/500000)⟩, ⟨areaIndex (2,4,9),true,(149871/1000000)⟩, ⟨areaIndex (0,2,9),true,(298367/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(41641/200000)⟩, ⟨areaIndex (4,8,9),true,(23499/200000)⟩, ⟨areaIndex (4,5,6),true,(7431/62500)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 27,[202, 199, 13],⟨areaIndex (0,4,6),true,(149841/500000)⟩⟩, ⟨.polynomial 41,[15, 35, 12],⟨areaIndex (2,4,5),true,(12358/15625)⟩⟩,
    ⟨.polynomial 41,[169, 36, 13],⟨areaIndex (2,4,6),false,(58619/125000)⟩⟩, ⟨.polynomial 28,[10, 194, 13],⟨areaIndex (2,4,8),true,(180183/500000)⟩⟩,
    ⟨.polynomial 29,[21, 196, 16],⟨areaIndex (2,5,6),true,(161673/500000)⟩⟩, ⟨.polynomial 3,[26, 190, 14],⟨areaIndex (3,5,8),true,(672953/1000000)⟩⟩,
    ⟨.polynomial 31,[17, 19, 18],⟨areaIndex (4,5,7),true,(83181/250000)⟩⟩, ⟨.polynomial 6,[33, 207, 217, 212, 176],⟨areaIndex (0,2,5),true,(129773/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 28, 11, 213, 176],⟨areaIndex (0,2,4),true,(473909/1000000)⟩⟩, ⟨.polynomial 32,[184, 9, 183, 11, 213],⟨areaIndex (0,2,6),false,(523641/1000000)⟩⟩,
    ⟨.polynomial 33,[1, 209, 14, 212, 12],⟨areaIndex (0,2,7),true,(214363/1000000)⟩⟩, ⟨.polynomial 34,[221, 26, 15, 211, 11],⟨areaIndex (0,2,5),true,(138571/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(138571/1000000)⟩, ⟨areaIndex (0,2,7),true,(214363/1000000)⟩, ⟨areaIndex (0,2,6),false,(523641/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(473909/1000000)⟩, ⟨areaIndex (0,2,5),true,(129773/1000000)⟩, ⟨areaIndex (4,5,7),true,(83181/250000)⟩,
    ⟨areaIndex (3,5,8),true,(672953/1000000)⟩, ⟨areaIndex (2,5,6),true,(161673/500000)⟩, ⟨areaIndex (2,4,8),true,(180183/500000)⟩,
    ⟨areaIndex (2,4,6),false,(58619/125000)⟩, ⟨areaIndex (2,4,5),true,(12358/15625)⟩, ⟨areaIndex (0,4,6),true,(149841/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 53,[0, 8, 15, 10, 177],⟨areaIndex (0,2,4),true,(60391/125000)⟩⟩, ⟨.polynomial 44,[225, 7, 32, 209, 184],⟨areaIndex (2,3,5),true,(467/3125)⟩⟩,
    ⟨.polynomial 50,[1, 142, 219, 10, 181],⟨areaIndex (0,4,8),true,(53059/125000)⟩⟩, ⟨.polynomial 19,[1, 8, 13, 201, 179],⟨areaIndex (2,5,7),true,(70739/500000)⟩⟩,
    ⟨.polynomial 45,[20, 27, 15, 11, 13],⟨areaIndex (0,5,6),true,(302041/1000000)⟩⟩, ⟨.polynomial 45,[21, 28, 16, 12, 18],⟨areaIndex (2,4,6),true,(204753/500000)⟩⟩,
    ⟨.polynomial 45,[19, 15, 17, 13, 22],⟨areaIndex (4,5,6),false,(5423/31250)⟩⟩, ⟨.polynomial 46,[2, 211, 218, 14, 9],⟨areaIndex (5,6,7),true,(11107/100000)⟩⟩,
    ⟨.polynomial 47,[19, 198, 3, 200, 20],⟨areaIndex (4,5,6),true,(129163/1000000)⟩⟩, ⟨.polynomial 20,[20, 1, 220, 0, 22],⟨areaIndex (4,6,7),true,(130961/1000000)⟩⟩,
    ⟨.polynomial 54,[4, 200, 17, 202, 3],⟨areaIndex (2,1,6),true,(49093/125000)⟩⟩, ⟨.polynomial 55,[18, 1, 215, 2, 20],⟨areaIndex (5,6,7),true,(115913/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(115913/1000000)⟩, ⟨areaIndex (2,1,6),true,(49093/125000)⟩, ⟨areaIndex (4,6,7),true,(130961/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(129163/1000000)⟩, ⟨areaIndex (5,6,7),true,(11107/100000)⟩, ⟨areaIndex (4,5,6),false,(5423/31250)⟩,
    ⟨areaIndex (2,4,6),true,(204753/500000)⟩, ⟨areaIndex (0,5,6),true,(302041/1000000)⟩, ⟨areaIndex (2,5,7),true,(70739/500000)⟩,
    ⟨areaIndex (0,4,8),true,(53059/125000)⟩, ⟨areaIndex (2,3,5),true,(467/3125)⟩, ⟨areaIndex (0,2,4),true,(60391/125000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 56,[204, 0, 2, 202, 5],⟨areaIndex (1,6,7),true,(66151/500000)⟩⟩, ⟨.polynomial 49,[31, 216, 223, 30, 147],⟨areaIndex (0,2,9),true,(63263/200000)⟩⟩,
    ⟨.polynomial 40,[15, 225, 218],⟨areaIndex (0,2,6),true,(400363/1000000)⟩⟩, ⟨.polynomial 26,[1, 225, 218],⟨areaIndex (0,2,8),true,(100463/200000)⟩⟩,
    ⟨.polynomial 1,[27, 11, 7],⟨areaIndex (0,4,5),true,(365443/500000)⟩⟩, ⟨.polynomial 1,[199, 12, 8],⟨areaIndex (0,4,6),false,(325793/1000000)⟩⟩,
    ⟨.polynomial 1,[200, 29, 9],⟨areaIndex (0,5,6),false,(41019/125000)⟩⟩, ⟨.polynomial 27,[233, 230, 9],⟨areaIndex (0,4,6),true,(316961/1000000)⟩⟩,
    ⟨.polynomial 41,[14, 27, 11],⟨areaIndex (2,4,5),true,(172403/200000)⟩⟩, ⟨.polynomial 41,[200, 28, 12],⟨areaIndex (2,4,6),false,(443791/1000000)⟩⟩,
    ⟨.polynomial 57,[201, 18, 27],⟨areaIndex (2,4,7),false,(211049/500000)⟩⟩, ⟨.polynomial 58,[17, 12, 215],⟨areaIndex (2,4,1),true,(3581/4000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,1),true,(3581/4000)⟩, ⟨areaIndex (2,4,7),false,(211049/500000)⟩, ⟨areaIndex (2,4,6),false,(443791/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(172403/200000)⟩, ⟨areaIndex (0,4,6),true,(316961/1000000)⟩, ⟨areaIndex (0,5,6),false,(41019/125000)⟩,
    ⟨areaIndex (0,4,6),false,(325793/1000000)⟩, ⟨areaIndex (0,4,5),true,(365443/500000)⟩, ⟨areaIndex (0,2,8),true,(100463/200000)⟩,
    ⟨areaIndex (0,2,6),true,(400363/1000000)⟩, ⟨areaIndex (0,2,9),true,(63263/200000)⟩, ⟨areaIndex (1,6,7),true,(66151/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 58,[202, 18, 216],⟨areaIndex (2,1,6),false,(9757/20000)⟩⟩, ⟨.polynomial 59,[0, 229, 12],⟨areaIndex (2,1,7),false,(65637/250000)⟩⟩,
    ⟨.polynomial 60,[11, 9, 213, 7, 8],⟨areaIndex (0,2,5),true,(109071/500000)⟩⟩, ⟨.polynomial 7,[0, 24, 11, 10, 207],⟨areaIndex (0,2,4),true,(561697/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 239, 13, 242, 10],⟨areaIndex (0,2,7),true,(274627/1000000)⟩⟩, ⟨.polynomial 61,[0, 5, 215, 6, 3],⟨areaIndex (0,2,4),true,(19607/31250)⟩⟩,
    ⟨.polynomial 35,[0, 21, 10, 9, 8],⟨areaIndex (0,4,5),true,(79827/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(79827/100000)⟩, ⟨areaIndex (0,2,4),true,(19607/31250)⟩, ⟨areaIndex (0,2,7),true,(274627/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(561697/1000000)⟩, ⟨areaIndex (0,2,5),true,(109071/500000)⟩, ⟨areaIndex (2,1,7),false,(65637/250000)⟩,
    ⟨areaIndex (2,1,6),false,(9757/20000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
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
  exact false_of_endpoints (l := 0) (u := 213)
    (index := areaIndex (0,4,5)) (low := (79827/100000)) (high := (34759349289/45917449000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpmmmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
