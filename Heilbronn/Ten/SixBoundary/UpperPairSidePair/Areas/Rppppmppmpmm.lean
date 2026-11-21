module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmppmpmm

/-! Scalar-area row `rppppmppmpmm` of the six-contact IIRR proof. -/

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


namespace rppppmppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,9),false,(5765977193/8635000000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,8),false,(279/2000)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,2,1),false,(893109/4646561)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
    ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,9) false ((5765977193/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC062 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,1) true ((893109/4646561)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (4,1,8) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,1,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,0,5,1,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨7,3,5,1,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,4,1,6⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,3,1,6,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (0,2,4,1))

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.affine (0,4,5,6))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (0,4,1,7))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (0,5,1,7))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (0,5,6,8))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (0,1,7,8))

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.affine (3,4,1,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (3,5,1,7))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (3,5,6,9))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (3,5,8,9))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (3,1,7,8))

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.affine (3,1,7,9))

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.affine (4,1,6,8))

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.affine (4,1,8,9))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (4,6,8,9))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (4,7,8,9))

def clause43 : Clause := [(rel43.index facts true).getD []]

def terms44 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply signed_clause hs terms44 _ (by decide +kernel)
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
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel45 : Relation := (.fan (4,5,8) 9)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (4,7,8) 9)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨0,5,1,7,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨4,3,5,1,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨5,3,4,6,8⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨5,3,1,6,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨1,2,3,4,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨7,2,5,1,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨8,3,4,1,6⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (0,4,5,1))

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.affine (0,1,6,7))

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.affine (2,4,8,9))

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.affine (3,4,5,1))

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.affine (3,5,6,8))

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.affine (3,1,8,9))

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.affine (4,5,6,7))

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.affine (5,1,6,9))

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.affine (5,6,7,8))

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.fan (0,4,1) 6)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.fan (2,4,8) 9)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (2,1,9) 7)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (5,7,9) 6)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨0,3,4,5,1⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨6,0,4,7,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨6,3,1,8,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨7,2,5,1,9⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨9,0,1,6,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.affine (0,4,1,9))

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.affine (0,4,8,9))

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (0,5,6,9))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.affine (2,1,7,9))

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.affine (3,4,5,8))

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.affine (3,4,8,9))

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.fan (0,4,8) 9)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨5,0,3,6,9⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨9,2,1,6,8⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.affine (2,5,6,9))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.affine (2,1,7,8))

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.affine (5,1,6,8))

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨0,2,4,5,7⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨5,0,2,4,7⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨5,2,3,6,9⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.affine (4,5,1,8))

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨1,4,5,8,9⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨8,2,4,1,6⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.affine (2,5,6,8))

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (3,5,1,9))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (4,5,1,9))

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.affine (2,3,5,8))

def clause112 : Clause := [(rel112.index facts false).getD []]

def rel113 : Relation := (.affine (2,5,1,7))

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.affine (2,5,1,8))

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.affine (3,5,1,8))

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.affine (2,4,5,1))

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.affine (4,5,1,7))

def clause121 : Clause := [(rel121.index facts true).getD []]

def terms122 : SignedPoly := [(3,[(1,8,3)]), (5,[(1,8,4)]), (-11,[(1,8,9)])]

def clause122 : Clause := [(terms122.index facts).getD []]

theorem clause122_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause122).Holds (areaVars W) := by
  apply signed_clause hs terms122 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).2
  change 11*sarea (W 1) (W 8) (W 9) ≤ max (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + max (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + max (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms122,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel123 : Relation := (.fan (4,1,9) 6)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause124 : Clause := [(rel124.index facts false).getD []]

def rel125 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.plucker ⟨5,3,4,1,8⟩)

def clause126 : Clause := [(rel126.index facts true).getD []]

def rel127 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.plucker ⟨1,3,5,8,9⟩)

def clause128 : Clause := [(rel128.index facts false).getD []]

def rel129 : Relation := (.plucker ⟨1,4,5,6,8⟩)

def clause129 : Clause := [(rel129.index facts false).getD []]

def rel130 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.affine (0,3,1,7))

def clause131 : Clause := [(rel131.index facts false).getD []]

def rel132 : Relation := (.affine (3,4,1,9))

def clause132 : Clause := [(rel132.index facts false).getD []]

def rel133 : Relation := (.affine (3,5,1,6))

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.fan (3,5,9) 6)

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨6,5,1,8,9⟩)

def clause136 : Clause := [(rel136.index facts false).getD []]

def rel137 : Relation := (.affine (3,4,6,9))

def clause137 : Clause := [(rel137.index facts true).getD []]

def rel138 : Relation := (.affine (3,6,8,9))

def clause138 : Clause := [(rel138.index facts true).getD []]

def terms139 : SignedPoly := [(-3,[(4,1,3)]), (-3,[(4,1,8)]), (11,[(4,1,9)])]

def clause139 : Clause := [(terms139.index facts).getD []]

theorem clause139_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause139).Holds (areaVars W) := by
  apply signed_clause hs terms139 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 4) (W 1)).1
  change min (3*sarea (W 4) (W 1) (W 3)) (5*sarea (W 4) (W 1) (W 3)) + min (3*sarea (W 4) (W 1) (W 4)) (5*sarea (W 4) (W 1) (W 4)) + min (3*sarea (W 4) (W 1) (W 8)) (5*sarea (W 4) (W 1) (W 8)) ≤ 11*sarea (W 4) (W 1) (W 9) at hb
  have hhC : 3*sarea (W 4) (W 1) (W 3) ≤ 5*sarea (W 4) (W 1) (W 3) := by
    have hd : 0 < sarea (W 4) (W 1) (W 3) := (show OrientHolds true (Bracket.eval W (4,1,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 4) (W 1) (W 8) ≤ 5*sarea (W 4) (W 1) (W 8) := by
    have hd : 0 < sarea (W 4) (W 1) (W 8) := (show OrientHolds true (Bracket.eval W (4,1,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₁₃, mul_zero, min_self, min_eq_left hhC, min_eq_left hhR] at hb
  norm_num [terms139,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel140 : Relation := (.fan (3,4,5) 6)

def clause140 : Clause := [(rel140.index facts true).getD []]

def rel141 : Relation := (.fan (3,4,1) 7)

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.fan (3,4,8) 9)

def clause142 : Clause := [(rel142.index facts false).getD []]

def rel143 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause144 : Clause := [(rel144.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144]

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
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    clause44_holds p hs,
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 false (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    clause122_holds p hs,
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 false (by decide) (by decide +kernel),
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 true (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 false (by decide) (by decide +kernel),
    equation_clause hs rel129 false (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 false (by decide) (by decide +kernel),
    equation_clause hs rel132 false (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 false (by decide) (by decide +kernel),
    equation_clause hs rel137 true (by decide) (by decide +kernel),
    equation_clause hs rel138 true (by decide) (by decide +kernel),
    clause139_holds p hs,
    equation_clause hs rel140 true (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 false (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[16, 61, 40],⟨areaIndex (0,4,7),false,(223233/500000)⟩⟩, ⟨.polynomial 0,[17, 65, 62],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 1,[17, 64, 63],⟨areaIndex (5,1,7),false,(12727/40000)⟩⟩, ⟨.polynomial 2,[7, 44, 29],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 3,[8, 39, 26],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 4,[76, 70, 75, 73, 22],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 5,[72, 67, 71, 68, 21],⟨areaIndex (0,4,7),true,(179479/1000000)⟩⟩, ⟨.polynomial 6,[78, 63, 77, 66, 26],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 61, 65, 62, 15],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩, ⟨.polynomial 8,[3, 63, 74, 0, 22],⟨areaIndex (0,3,4),true,(92371/500000)⟩⟩,
    ⟨.polynomial 9,[0, 50, 3, 64, 26],⟨areaIndex (3,4,7),true,(5379/25000)⟩⟩, ⟨.polynomial 10,[1, 50, 76, 64, 22],⟨areaIndex (0,4,8),true,(33337/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(33337/100000)⟩, ⟨areaIndex (3,4,7),true,(5379/25000)⟩, ⟨areaIndex (0,3,4),true,(92371/500000)⟩,
    ⟨areaIndex (2,3,4),true,(1851/15625)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,4,7),true,(179479/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,6,8),false,(547371/1000000)⟩,
    ⟨areaIndex (5,1,7),false,(12727/40000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,4,7),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[77, 50, 5, 53, 10],⟨areaIndex (0,4,6),true,(128439/1000000)⟩⟩, ⟨.polynomial 12,[67, 48, 65, 52, 23],⟨areaIndex (4,1,9),true,(75709/200000)⟩⟩,
    ⟨.polynomial 13,[3, 49, 66, 50, 24],⟨areaIndex (4,7,9),true,(13477/100000)⟩⟩, ⟨.polynomial 14,[85, 69, 80, 7, 28],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩,
    ⟨.polynomial 15,[0, 56, 81, 65, 27],⟨areaIndex (0,1,7),true,(107643/1000000)⟩⟩, ⟨.polynomial 16,[1, 56, 82, 65, 28],⟨areaIndex (0,1,8),true,(302023/1000000)⟩⟩,
    ⟨.polynomial 17,[59, 40, 57, 43, 13],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 18,[86, 61, 81, 8, 18],⟨areaIndex (3,5,7),true,(51467/500000)⟩⟩,
    ⟨.polynomial 19,[82, 60, 3, 62, 19],⟨areaIndex (5,1,7),true,(125383/1000000)⟩⟩, ⟨.polynomial 20,[83, 45, 4, 51, 18],⟨areaIndex (0,7,8),true,(30393/250000)⟩⟩,
    ⟨.polynomial 21,[2, 46, 71, 52, 19],⟨areaIndex (3,7,8),true,(27909/250000)⟩⟩, ⟨.polynomial 22,[3, 46, 72, 52, 20],⟨areaIndex (3,7,9),true,(27909/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27909/250000)⟩, ⟨areaIndex (3,7,8),true,(27909/250000)⟩, ⟨areaIndex (0,7,8),true,(30393/250000)⟩,
    ⟨areaIndex (5,1,7),true,(125383/1000000)⟩, ⟨areaIndex (3,5,7),true,(51467/500000)⟩, ⟨areaIndex (1,6,8),true,(133713/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(302023/1000000)⟩, ⟨areaIndex (0,1,7),true,(107643/1000000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(13477/100000)⟩, ⟨areaIndex (4,1,9),true,(75709/200000)⟩, ⟨areaIndex (0,4,6),true,(128439/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[12, 5, 6, 61, 28],⟨areaIndex (0,6,8),true,(87841/500000)⟩⟩, ⟨.polynomial 24,[31, 29, 73, 60, 78],⟨areaIndex (1,8,9),false,(314429/1000000)⟩⟩,
    ⟨.polynomial 25,[65, 47, 61, 7, 22],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 26,[74, 48, 72, 52, 1],⟨areaIndex (3,6,9),true,(27507/250000)⟩⟩,
    ⟨.polynomial 27,[14, 49, 63, 53, 2],⟨areaIndex (4,6,9),true,(13947/100000)⟩⟩, ⟨.polynomial 28,[47, 94, 42],⟨areaIndex (0,2,4),false,(97713/200000)⟩⟩,
    ⟨.polynomial 29,[17, 93, 73],⟨areaIndex (0,4,5),true,(314439/1000000)⟩⟩, ⟨.polynomial 30,[47, 14, 71],⟨areaIndex (0,4,7),false,(431823/1000000)⟩⟩,
    ⟨.polynomial 31,[94, 15, 11],⟨areaIndex (0,5,1),true,(163013/500000)⟩⟩, ⟨.polynomial 31,[48, 95, 16],⟨areaIndex (5,1,7),false,(75883/250000)⟩⟩,
    ⟨.polynomial 32,[97, 9, 66],⟨areaIndex (0,5,8),true,(180841/500000)⟩⟩, ⟨.polynomial 33,[18, 13, 59],⟨areaIndex (0,1,8),true,(64443/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64443/200000)⟩, ⟨areaIndex (0,5,8),true,(180841/500000)⟩, ⟨areaIndex (5,1,7),false,(75883/250000)⟩,
    ⟨areaIndex (0,5,1),true,(163013/500000)⟩, ⟨areaIndex (0,4,7),false,(431823/1000000)⟩, ⟨areaIndex (0,4,5),true,(314439/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(97713/200000)⟩, ⟨areaIndex (4,6,9),true,(13947/100000)⟩, ⟨areaIndex (3,6,9),true,(27507/250000)⟩,
    ⟨areaIndex (1,8,9),true,(14063/100000)⟩, ⟨areaIndex (1,8,9),false,(314429/1000000)⟩, ⟨areaIndex (0,6,8),true,(87841/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[47, 46, 75],⟨areaIndex (3,1,8),false,(153101/250000)⟩⟩, ⟨.polynomial 35,[17, 86, 16],⟨areaIndex (3,5,1),true,(321317/1000000)⟩⟩,
    ⟨.polynomial 36,[89, 10, 69],⟨areaIndex (3,5,9),true,(74007/250000)⟩⟩, ⟨.polynomial 37,[47, 45, 67],⟨areaIndex (3,5,8),false,(145949/200000)⟩⟩,
    ⟨.polynomial 38,[89, 17, 64],⟨areaIndex (3,1,8),true,(74409/250000)⟩⟩, ⟨.polynomial 39,[90, 17, 64],⟨areaIndex (3,1,9),true,(74409/250000)⟩⟩,
    ⟨.polynomial 40,[83, 46, 23],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 41,[47, 78, 16],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 42,[15, 79, 65],⟨areaIndex (4,6,8),true,(32547/100000)⟩⟩, ⟨.polynomial 43,[30, 80, 65],⟨areaIndex (4,7,8),true,(32077/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[58, 6, 49, 48, 47, 46],⟨areaIndex (3,5,9),false,(595089/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[58, 10, 50, 49, 48, 47],⟨areaIndex (3,1,9),false,(7573/12500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(7573/12500)⟩, ⟨areaIndex (3,5,9),false,(595089/1000000)⟩, ⟨areaIndex (4,7,8),true,(32077/100000)⟩,
    ⟨areaIndex (4,6,8),true,(32547/100000)⟩, ⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,6,8),false,(253329/500000)⟩,
    ⟨areaIndex (3,1,9),true,(74409/250000)⟩, ⟨areaIndex (3,1,8),true,(74409/250000)⟩, ⟨areaIndex (3,5,8),false,(145949/200000)⟩,
    ⟨areaIndex (3,5,9),true,(74007/250000)⟩, ⟨areaIndex (3,5,1),true,(321317/1000000)⟩, ⟨areaIndex (3,1,8),false,(153101/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[37, 2, 51, 50, 49, 48],⟨areaIndex (4,7,9),true,(73081/500000)⟩⟩, ⟨.polynomial 44,[10, 77],⟨areaIndex (4,5,9),true,(29177/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[9, 54, 53, 52, 51, 50],⟨areaIndex (1,8,9),false,(252177/1000000)⟩⟩, ⟨.polynomial 45,[1, 86, 79],⟨areaIndex (4,5,8),true,(52427/125000)⟩⟩,
    ⟨.polynomial 46,[3, 87, 72],⟨areaIndex (4,7,8),true,(166081/500000)⟩⟩, ⟨.polynomial 4,[124, 118, 123, 43, 70],⟨areaIndex (0,2,4),true,(40523/250000)⟩⟩,
    ⟨.polynomial 5,[23, 37, 119, 116, 69],⟨areaIndex (0,4,7),true,(48787/250000)⟩⟩, ⟨.polynomial 47,[117, 19, 20, 38, 70],⟨areaIndex (0,7,8),true,(8541/62500)⟩⟩,
    ⟨.polynomial 6,[127, 112, 126, 47, 26],⟨areaIndex (2,3,1),true,(30931/200000)⟩⟩, ⟨.polynomial 7,[0, 110, 114, 111, 20],⟨areaIndex (2,3,4),true,(175849/1000000)⟩⟩,
    ⟨.polynomial 8,[4, 112, 123, 0, 71],⟨areaIndex (0,3,4),true,(118407/500000)⟩⟩, ⟨.polynomial 48,[5, 99, 4, 115, 75],⟨areaIndex (2,4,7),true,(8829/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(8829/40000)⟩, ⟨areaIndex (0,3,4),true,(118407/500000)⟩, ⟨areaIndex (2,3,4),true,(175849/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(30931/200000)⟩, ⟨areaIndex (0,7,8),true,(8541/62500)⟩, ⟨areaIndex (0,4,7),true,(48787/250000)⟩,
    ⟨areaIndex (0,2,4),true,(40523/250000)⟩, ⟨areaIndex (4,7,8),true,(166081/500000)⟩, ⟨areaIndex (4,5,8),true,(52427/125000)⟩,
    ⟨areaIndex (1,8,9),false,(252177/1000000)⟩, ⟨areaIndex (4,5,9),true,(29177/125000)⟩, ⟨areaIndex (4,7,9),true,(73081/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 9,[1, 100, 5, 114, 76],⟨areaIndex (3,4,7),true,(246197/1000000)⟩⟩, ⟨.polynomial 10,[2, 100, 126, 114, 72],⟨areaIndex (0,4,8),true,(370803/1000000)⟩⟩,
    ⟨.polynomial 49,[127, 10, 0, 106, 66],⟨areaIndex (0,4,5),true,(443921/1000000)⟩⟩, ⟨.polynomial 50,[5, 102, 119, 116, 74],⟨areaIndex (2,4,8),true,(326977/1000000)⟩⟩,
    ⟨.polynomial 51,[6, 99, 0, 116, 74],⟨areaIndex (2,4,9),true,(68567/500000)⟩⟩, ⟨.polynomial 52,[119, 13, 118, 109, 69],⟨areaIndex (3,4,5),true,(10807/25000)⟩⟩,
    ⟨.polynomial 53,[0, 98, 117, 14, 26],⟨areaIndex (4,5,6),true,(108541/1000000)⟩⟩, ⟨.polynomial 54,[29, 98, 118, 101, 20],⟨areaIndex (5,1,6),true,(93817/1000000)⟩⟩,
    ⟨.polynomial 14,[138, 122, 133, 11, 81],⟨areaIndex (0,3,1),true,(86773/500000)⟩⟩, ⟨.polynomial 15,[0, 109, 134, 118, 80],⟨areaIndex (0,1,7),true,(117009/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 109, 135, 29, 81],⟨areaIndex (0,1,8),true,(169359/500000)⟩⟩, ⟨.polynomial 55,[14, 111, 127, 120, 82],⟨areaIndex (2,1,7),true,(111549/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(111549/1000000)⟩, ⟨areaIndex (0,1,8),true,(169359/500000)⟩, ⟨areaIndex (0,1,7),true,(117009/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(86773/500000)⟩, ⟨areaIndex (5,1,6),true,(93817/1000000)⟩, ⟨areaIndex (4,5,6),true,(108541/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(10807/25000)⟩, ⟨areaIndex (2,4,9),true,(68567/500000)⟩, ⟨areaIndex (2,4,8),true,(326977/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(443921/1000000)⟩, ⟨areaIndex (0,4,8),true,(370803/1000000)⟩, ⟨areaIndex (3,4,7),true,(246197/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 56,[15, 111, 128, 31, 83],⟨areaIndex (2,1,8),true,(162569/500000)⟩⟩, ⟨.polynomial 17,[114, 46, 112, 98, 29],⟨areaIndex (1,6,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 57,[114, 47, 60, 98, 78],⟨areaIndex (1,7,9),true,(1586/15625)⟩⟩, ⟨.polynomial 58,[144, 117, 137, 15, 43],⟨areaIndex (2,5,7),true,(107623/1000000)⟩⟩,
    ⟨.polynomial 18,[143, 118, 138, 15, 44],⟨areaIndex (3,5,7),true,(113109/1000000)⟩⟩, ⟨.polynomial 19,[139, 117, 7, 119, 45],⟨areaIndex (5,1,7),true,(67843/500000)⟩⟩,
    ⟨.polynomial 59,[2, 102, 6, 108, 44],⟨areaIndex (2,7,8),true,(33877/250000)⟩⟩, ⟨.polynomial 21,[2, 103, 128, 109, 45],⟨areaIndex (3,7,8),true,(120139/1000000)⟩⟩,
    ⟨.polynomial 23,[18, 6, 9, 35, 84],⟨areaIndex (0,6,8),true,(45771/200000)⟩⟩, ⟨.polynomial 60,[17, 54, 8, 116, 85],⟨areaIndex (2,8,9),true,(103931/1000000)⟩⟩,
    ⟨.polynomial 61,[135, 8, 41, 37, 86],⟨areaIndex (3,6,8),true,(9559/50000)⟩⟩, ⟨.polynomial 62,[38, 107, 30, 9, 87],⟨areaIndex (6,7,8),true,(55811/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(55811/500000)⟩, ⟨areaIndex (3,6,8),true,(9559/50000)⟩, ⟨areaIndex (2,8,9),true,(103931/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(45771/200000)⟩, ⟨areaIndex (3,7,8),true,(120139/1000000)⟩, ⟨areaIndex (2,7,8),true,(33877/250000)⟩,
    ⟨areaIndex (5,1,7),true,(67843/500000)⟩, ⟨areaIndex (3,5,7),true,(113109/1000000)⟩, ⟨areaIndex (2,5,7),true,(107623/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(1586/15625)⟩, ⟨areaIndex (1,6,8),true,(155321/1000000)⟩, ⟨areaIndex (2,1,8),true,(162569/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 25,[123, 105, 119, 10, 41],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 26,[43, 106, 130, 110, 34],⟨areaIndex (3,6,9),true,(72031/500000)⟩⟩,
    ⟨.polynomial 27,[72, 107, 121, 111, 35],⟨areaIndex (4,6,9),true,(1739/10000)⟩⟩, ⟨.polynomial 63,[103, 54, 92],⟨areaIndex (0,4,5),false,(359073/500000)⟩⟩,
    ⟨.polynomial 30,[104, 18, 128],⟨areaIndex (0,4,7),false,(422457/1000000)⟩⟩, ⟨.polynomial 31,[151, 19, 11],⟨areaIndex (0,5,1),true,(69139/200000)⟩⟩,
    ⟨.polynomial 31,[105, 152, 20],⟨areaIndex (5,1,7),false,(147083/500000)⟩⟩, ⟨.polynomial 32,[154, 10, 123],⟨areaIndex (0,5,8),true,(82971/200000)⟩⟩,
    ⟨.polynomial 64,[22, 152, 119],⟨areaIndex (0,1,6),true,(303009/1000000)⟩⟩, ⟨.polynomial 33,[23, 37, 117],⟨areaIndex (0,1,8),true,(69333/200000)⟩⟩,
    ⟨.polynomial 65,[29, 12, 129],⟨areaIndex (2,4,8),true,(66813/200000)⟩⟩, ⟨.polynomial 66,[106, 57, 100],⟨areaIndex (3,4,5),false,(869793/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(869793/1000000)⟩, ⟨areaIndex (2,4,8),true,(66813/200000)⟩, ⟨areaIndex (0,1,8),true,(69333/200000)⟩,
    ⟨areaIndex (0,1,6),true,(303009/1000000)⟩, ⟨areaIndex (0,5,8),true,(82971/200000)⟩, ⟨areaIndex (5,1,7),false,(147083/500000)⟩,
    ⟨areaIndex (0,5,1),true,(69139/200000)⟩, ⟨areaIndex (0,4,7),false,(422457/1000000)⟩, ⟨areaIndex (0,4,5),false,(359073/500000)⟩,
    ⟨areaIndex (4,6,9),true,(1739/10000)⟩, ⟨areaIndex (3,6,9),true,(72031/500000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 35,[19, 145, 18],⟨areaIndex (3,5,1),true,(68359/200000)⟩⟩, ⟨.polynomial 67,[148, 14, 129],⟨areaIndex (3,5,8),true,(18859/50000)⟩⟩,
    ⟨.polynomial 36,[149, 12, 129],⟨areaIndex (3,5,9),true,(165031/500000)⟩⟩, ⟨.polynomial 37,[52, 105, 127],⟨areaIndex (3,5,8),false,(657089/1000000)⟩⟩,
    ⟨.polynomial 38,[149, 20, 124],⟨areaIndex (3,1,8),true,(306139/1000000)⟩⟩, ⟨.polynomial 68,[53, 107, 16],⟨areaIndex (3,1,8),false,(604943/1000000)⟩⟩,
    ⟨.polynomial 69,[35, 140, 135],⟨areaIndex (4,5,7),true,(294541/1000000)⟩⟩, ⟨.polynomial 40,[144, 107, 29],⟨areaIndex (4,6,8),false,(9701/20000)⟩⟩,
    ⟨.polynomial 41,[108, 139, 19],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩, ⟨.polynomial 42,[18, 140, 126],⟨areaIndex (4,6,8),true,(3599/10000)⟩⟩,
    ⟨.polynomial 70,[38, 137, 131],⟨areaIndex (5,1,9),true,(279817/1000000)⟩⟩, ⟨.polynomial 71,[140, 139, 23],⟨areaIndex (5,7,8),true,(148811/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(148811/500000)⟩, ⟨areaIndex (5,1,9),true,(279817/1000000)⟩, ⟨areaIndex (4,6,8),true,(3599/10000)⟩,
    ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,6,8),false,(9701/20000)⟩, ⟨areaIndex (4,5,7),true,(294541/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(604943/1000000)⟩, ⟨areaIndex (3,1,8),true,(306139/1000000)⟩, ⟨areaIndex (3,5,8),false,(657089/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(165031/500000)⟩, ⟨areaIndex (3,5,8),true,(18859/50000)⟩, ⟨areaIndex (3,5,1),true,(68359/200000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[39, 173, 14, 111, 110, 109, 108],⟨areaIndex (0,1,9),true,(181351/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[51, 14, 112, 111, 110, 109],⟨areaIndex (2,4,9),true,(139067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[168, 50, 31, 113, 112, 111, 110],⟨areaIndex (2,7,9),true,(139427/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[15, 11, 114, 113, 112, 111],⟨areaIndex (3,5,9),false,(574567/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[123, 10, 115, 114, 113, 112],⟨areaIndex (3,1,9),false,(120761/200000)⟩⟩, ⟨.polynomial 44,[14, 141],⟨areaIndex (4,5,9),true,(253837/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[13, 118, 117, 116, 115, 114],⟨areaIndex (1,8,9),false,(124929/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[161, 153, 31, 118, 117, 116, 115],⟨areaIndex (6,7,9),true,(49039/500000)⟩⟩,
    ⟨.polynomial 72,[132, 23, 157],⟨areaIndex (0,4,6),false,(422457/1000000)⟩⟩, ⟨.polynomial 73,[7, 35, 152],⟨areaIndex (2,4,8),true,(167999/500000)⟩⟩,
    ⟨.polynomial 74,[46, 7, 43],⟨areaIndex (2,1,9),true,(2203/6250)⟩⟩, ⟨.polynomial 45,[5, 154, 147],⟨areaIndex (4,5,8),true,(439837/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(439837/1000000)⟩, ⟨areaIndex (2,1,9),true,(2203/6250)⟩, ⟨areaIndex (2,4,8),true,(167999/500000)⟩,
    ⟨areaIndex (0,4,6),false,(422457/1000000)⟩, ⟨areaIndex (6,7,9),true,(49039/500000)⟩, ⟨areaIndex (1,8,9),false,(124929/500000)⟩,
    ⟨areaIndex (4,5,9),true,(253837/1000000)⟩, ⟨areaIndex (3,1,9),false,(120761/200000)⟩, ⟨areaIndex (3,5,9),false,(574567/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(139427/1000000)⟩, ⟨areaIndex (2,4,9),true,(139067/1000000)⟩, ⟨areaIndex (0,1,9),true,(181351/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 2,[124, 161, 14],⟨areaIndex (1,6,8),false,(280471/1000000)⟩⟩, ⟨.polynomial 75,[154, 152, 5],⟨areaIndex (5,7,9),true,(142039/500000)⟩⟩,
    ⟨.polynomial 4,[193, 187, 192, 63, 139],⟨areaIndex (0,2,4),true,(171697/1000000)⟩⟩, ⟨.polynomial 4,[194, 188, 193, 64, 93],⟨areaIndex (0,3,1),true,(177183/1000000)⟩⟩,
    ⟨.polynomial 76,[65, 34, 0, 61, 140],⟨areaIndex (0,3,5),true,(196123/1000000)⟩⟩, ⟨.polynomial 5,[62, 55, 190, 187, 140],⟨areaIndex (0,4,7),true,(722/3125)⟩⟩,
    ⟨.polynomial 47,[188, 32, 34, 56, 141],⟨areaIndex (0,7,8),true,(6409/40000)⟩⟩, ⟨.polynomial 6,[198, 183, 197, 69, 97],⟨areaIndex (2,3,1),true,(82789/500000)⟩⟩,
    ⟨.polynomial 7,[0, 181, 185, 182, 26],⟨areaIndex (2,3,4),true,(36611/200000)⟩⟩, ⟨.polynomial 8,[6, 183, 194, 0, 142],⟨areaIndex (0,3,4),true,(49719/200000)⟩⟩,
    ⟨.polynomial 48,[7, 170, 4, 186, 146],⟨areaIndex (2,4,7),true,(254433/1000000)⟩⟩, ⟨.polynomial 10,[1, 170, 196, 184, 142],⟨areaIndex (0,4,8),true,(47409/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(47409/125000)⟩, ⟨areaIndex (2,4,7),true,(254433/1000000)⟩, ⟨areaIndex (0,3,4),true,(49719/200000)⟩,
    ⟨areaIndex (2,3,4),true,(36611/200000)⟩, ⟨areaIndex (2,3,1),true,(82789/500000)⟩, ⟨areaIndex (0,7,8),true,(6409/40000)⟩,
    ⟨areaIndex (0,4,7),true,(722/3125)⟩, ⟨areaIndex (0,3,5),true,(196123/1000000)⟩, ⟨areaIndex (0,3,1),true,(177183/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(171697/1000000)⟩, ⟨areaIndex (5,7,9),true,(142039/500000)⟩, ⟨areaIndex (1,6,8),false,(280471/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 77,[2, 167, 0, 184, 142],⟨areaIndex (0,4,9),true,(42809/250000)⟩⟩, ⟨.polynomial 49,[198, 13, 1, 177, 137],⟨areaIndex (0,4,5),true,(1451/3125)⟩⟩,
    ⟨.polynomial 51,[5, 169, 16, 186, 144],⟨areaIndex (2,4,9),true,(141559/1000000)⟩⟩, ⟨.polynomial 52,[189, 15, 188, 179, 139],⟨areaIndex (3,4,5),true,(112901/250000)⟩⟩,
    ⟨.polynomial 78,[11, 33, 198, 0, 48],⟨areaIndex (3,5,7),true,(3473/25000)⟩⟩, ⟨.polynomial 53,[1, 169, 188, 17, 37],⟨areaIndex (4,5,6),true,(15771/125000)⟩⟩,
    ⟨.polynomial 54,[41, 169, 189, 31, 26],⟨areaIndex (5,1,6),true,(50307/500000)⟩⟩, ⟨.polynomial 14,[209, 193, 204, 11, 152],⟨areaIndex (0,3,1),true,(453/2500)⟩⟩,
    ⟨.polynomial 15,[0, 180, 205, 189, 151],⟨areaIndex (0,1,7),true,(119221/1000000)⟩⟩, ⟨.polynomial 16,[1, 180, 206, 40, 152],⟨areaIndex (0,1,8),true,(350333/1000000)⟩⟩,
    ⟨.polynomial 55,[14, 182, 198, 191, 153],⟨areaIndex (2,1,7),true,(57353/500000)⟩⟩, ⟨.polynomial 17,[184, 58, 182, 168, 38],⟨areaIndex (1,6,8),true,(81573/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(81573/500000)⟩, ⟨areaIndex (2,1,7),true,(57353/500000)⟩, ⟨areaIndex (0,1,8),true,(350333/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(119221/1000000)⟩, ⟨areaIndex (0,3,1),true,(453/2500)⟩, ⟨areaIndex (5,1,6),true,(50307/500000)⟩,
    ⟨areaIndex (4,5,6),true,(15771/125000)⟩, ⟨areaIndex (3,5,7),true,(3473/25000)⟩, ⟨areaIndex (3,4,5),true,(112901/250000)⟩,
    ⟨areaIndex (2,4,9),true,(141559/1000000)⟩, ⟨areaIndex (0,4,5),true,(1451/3125)⟩, ⟨areaIndex (0,4,9),true,(42809/250000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 57,[184, 59, 130, 168, 148],⟨areaIndex (1,7,9),true,(6707/62500)⟩⟩, ⟨.polynomial 79,[205, 39, 64, 183, 28],⟨areaIndex (6,7,8),true,(16201/125000)⟩⟩,
    ⟨.polynomial 80,[196, 167, 63, 171, 25],⟨areaIndex (3,6,9),true,(2436/15625)⟩⟩, ⟨.polynomial 58,[216, 44, 209, 16, 58],⟨areaIndex (2,5,7),true,(120851/1000000)⟩⟩,
    ⟨.polynomial 19,[210, 188, 7, 45, 59],⟨areaIndex (5,1,7),true,(144541/1000000)⟩⟩, ⟨.polynomial 81,[1, 4, 6, 27, 58],⟨areaIndex (2,7,9),true,(77429/500000)⟩⟩,
    ⟨.polynomial 21,[13, 174, 199, 42, 59],⟨areaIndex (3,7,8),true,(138011/1000000)⟩⟩, ⟨.polynomial 22,[14, 6, 200, 29, 60],⟨areaIndex (3,7,9),true,(17561/125000)⟩⟩,
    ⟨.polynomial 23,[20, 8, 10, 46, 156],⟨areaIndex (0,6,8),true,(128149/500000)⟩⟩, ⟨.polynomial 61,[206, 9, 52, 47, 157],⟨areaIndex (3,6,8),true,(212303/1000000)⟩⟩,
    ⟨.polynomial 24,[207, 69, 53, 189, 158],⟨areaIndex (3,8,9),true,(9813/100000)⟩⟩, ⟨.polynomial 25,[194, 176, 190, 11, 51],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(164343/1000000)⟩, ⟨areaIndex (3,8,9),true,(9813/100000)⟩, ⟨areaIndex (3,6,8),true,(212303/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(128149/500000)⟩, ⟨areaIndex (3,7,9),true,(17561/125000)⟩, ⟨areaIndex (3,7,8),true,(138011/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(77429/500000)⟩, ⟨areaIndex (5,1,7),true,(144541/1000000)⟩, ⟨areaIndex (2,5,7),true,(120851/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(2436/15625)⟩, ⟨areaIndex (6,7,8),true,(16201/125000)⟩, ⟨areaIndex (1,7,9),true,(6707/62500)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 82,[23, 0, 47, 191, 51],⟨areaIndex (0,8,9),true,(127711/1000000)⟩⟩, ⟨.polynomial 83,[48, 178, 0, 182, 42],⟨areaIndex (0,6,9),true,(182537/1000000)⟩⟩,
    ⟨.polynomial 84,[23, 2, 39, 193, 53],⟨areaIndex (2,8,9),true,(115681/1000000)⟩⟩, ⟨.polynomial 27,[145, 180, 194, 184, 44],⟨areaIndex (4,6,9),true,(87757/500000)⟩⟩,
    ⟨.polynomial 63,[176, 70, 165],⟨areaIndex (0,4,5),false,(698477/1000000)⟩⟩, ⟨.polynomial 30,[177, 20, 201],⟨areaIndex (0,4,7),false,(84049/200000)⟩⟩,
    ⟨.polynomial 85,[227, 29, 57],⟨areaIndex (0,1,9),true,(190381/500000)⟩⟩, ⟨.polynomial 86,[30, 6, 198],⟨areaIndex (0,4,8),true,(391947/1000000)⟩⟩,
    ⟨.polynomial 31,[226, 23, 15],⟨areaIndex (0,5,1),true,(178381/500000)⟩⟩, ⟨.polynomial 31,[180, 227, 24],⟨areaIndex (5,1,7),false,(145977/500000)⟩⟩,
    ⟨.polynomial 32,[229, 13, 198],⟨areaIndex (0,5,8),true,(221149/500000)⟩⟩, ⟨.polynomial 87,[230, 9, 198],⟨areaIndex (0,5,9),true,(368537/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(368537/1000000)⟩, ⟨areaIndex (0,5,8),true,(221149/500000)⟩, ⟨areaIndex (5,1,7),false,(145977/500000)⟩,
    ⟨areaIndex (0,5,1),true,(178381/500000)⟩, ⟨areaIndex (0,4,8),true,(391947/1000000)⟩, ⟨areaIndex (0,1,9),true,(190381/500000)⟩,
    ⟨areaIndex (0,4,7),false,(84049/200000)⟩, ⟨areaIndex (0,4,5),false,(698477/1000000)⟩, ⟨areaIndex (4,6,9),true,(87757/500000)⟩,
    ⟨areaIndex (2,8,9),true,(115681/1000000)⟩, ⟨areaIndex (0,6,9),true,(182537/1000000)⟩, ⟨areaIndex (0,8,9),true,(127711/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 64,[27, 228, 195],⟨areaIndex (0,1,6),true,(305221/1000000)⟩⟩, ⟨.polynomial 33,[28, 42, 193],⟨areaIndex (0,1,8),true,(186223/500000)⟩⟩,
    ⟨.polynomial 65,[35, 11, 205],⟨areaIndex (2,4,8),true,(2189/6250)⟩⟩, ⟨.polynomial 88,[28, 21, 26],⟨areaIndex (2,1,9),true,(94219/250000)⟩⟩,
    ⟨.polynomial 66,[183, 75, 177],⟨areaIndex (3,4,5),false,(169863/200000)⟩⟩, ⟨.polynomial 89,[183, 75, 53],⟨areaIndex (3,4,5),true,(476017/1000000)⟩⟩,
    ⟨.polynomial 90,[226, 19, 209],⟨areaIndex (3,4,8),true,(28413/100000)⟩⟩, ⟨.polynomial 35,[38, 224, 26],⟨areaIndex (3,5,1),true,(376461/1000000)⟩⟩,
    ⟨.polynomial 67,[227, 22, 208],⟨areaIndex (3,5,8),true,(398303/1000000)⟩⟩, ⟨.polynomial 36,[228, 30, 208],⟨areaIndex (3,5,9),true,(21369/62500)⟩⟩,
    ⟨.polynomial 37,[66, 184, 206],⟨areaIndex (3,5,8),false,(636567/1000000)⟩⟩, ⟨.polynomial 38,[228, 28, 203],⟨areaIndex (3,1,8),true,(324011/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(324011/1000000)⟩, ⟨areaIndex (3,5,8),false,(636567/1000000)⟩, ⟨areaIndex (3,5,9),true,(21369/62500)⟩,
    ⟨areaIndex (3,5,8),true,(398303/1000000)⟩, ⟨areaIndex (3,5,1),true,(376461/1000000)⟩, ⟨areaIndex (3,4,8),true,(28413/100000)⟩,
    ⟨areaIndex (3,4,5),true,(476017/1000000)⟩, ⟨areaIndex (3,4,5),false,(169863/200000)⟩, ⟨areaIndex (2,1,9),true,(94219/250000)⟩,
    ⟨areaIndex (2,4,8),true,(2189/6250)⟩, ⟨areaIndex (0,1,8),true,(186223/500000)⟩, ⟨areaIndex (0,1,6),true,(305221/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 39,[229, 28, 35],⟨areaIndex (3,1,9),true,(213/625)⟩⟩, ⟨.polynomial 68,[68, 187, 25],⟨areaIndex (3,1,8),false,(297231/500000)⟩⟩,
    ⟨.polynomial 69,[44, 220, 215],⟨areaIndex (4,5,7),true,(39021/125000)⟩⟩, ⟨.polynomial 40,[224, 187, 39],⟨areaIndex (4,6,8),false,(19089/40000)⟩⟩,
    ⟨.polynomial 41,[188, 219, 28],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 42,[25, 220, 206],⟨areaIndex (4,6,8),true,(180757/500000)⟩⟩,
    ⟨.polynomial 70,[47, 217, 211],⟨areaIndex (5,1,9),true,(143307/500000)⟩⟩, ⟨.polynomial 71,[220, 219, 41],⟨areaIndex (5,7,8),true,(39451/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[58, 24, 191, 190, 189, 188],⟨areaIndex (0,4,9),true,(174693/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[60, 18, 192, 191, 190, 189],⟨areaIndex (2,4,9),true,(36361/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[17, 11, 193, 192, 191, 190],⟨areaIndex (3,5,9),false,(279831/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[202, 9, 194, 193, 192, 191],⟨areaIndex (3,1,9),false,(300473/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(300473/500000)⟩, ⟨areaIndex (3,5,9),false,(279831/500000)⟩, ⟨areaIndex (2,4,9),true,(36361/250000)⟩,
    ⟨areaIndex (0,4,9),true,(174693/1000000)⟩, ⟨areaIndex (5,7,8),true,(39451/125000)⟩, ⟨areaIndex (5,1,9),true,(143307/500000)⟩,
    ⟨areaIndex (4,6,8),true,(180757/500000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩, ⟨areaIndex (4,6,8),false,(19089/40000)⟩,
    ⟨areaIndex (4,5,7),true,(39021/125000)⟩, ⟨areaIndex (3,1,8),false,(297231/500000)⟩, ⟨areaIndex (3,1,9),true,(213/625)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 44,[14, 220],⟨areaIndex (4,5,9),true,(130471/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[13, 197, 196, 195, 194, 193],⟨areaIndex (1,8,9),false,(30623/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[240, 232, 48, 197, 196, 195, 194],⟨areaIndex (6,7,9),true,(12873/125000)⟩⟩, ⟨.polynomial 72,[211, 26, 236],⟨areaIndex (0,4,6),false,(84049/200000)⟩⟩,
    ⟨.polynomial 91,[7, 39, 231],⟨areaIndex (0,4,8),true,(98851/250000)⟩⟩, ⟨.polynomial 73,[7, 38, 232],⟨areaIndex (2,4,8),true,(2833/8000)⟩⟩,
    ⟨.polynomial 45,[5, 233, 226],⟨areaIndex (4,5,8),true,(223471/500000)⟩⟩, ⟨.polynomial 75,[232, 230, 4],⟨areaIndex (5,7,9),true,(36123/125000)⟩⟩,
    ⟨.polynomial 4,[271, 265, 270, 70, 217],⟨areaIndex (0,2,4),true,(17387/100000)⟩⟩, ⟨.polynomial 76,[71, 36, 61, 67, 217],⟨areaIndex (0,3,5),true,(52789/250000)⟩⟩,
    ⟨.polynomial 5,[68, 61, 267, 264, 217],⟨areaIndex (0,4,7),true,(237811/1000000)⟩⟩, ⟨.polynomial 47,[265, 33, 36, 62, 218],⟨areaIndex (0,7,8),true,(17329/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(17329/100000)⟩, ⟨areaIndex (0,4,7),true,(237811/1000000)⟩, ⟨areaIndex (0,3,5),true,(52789/250000)⟩,
    ⟨areaIndex (0,2,4),true,(17387/100000)⟩, ⟨areaIndex (5,7,9),true,(36123/125000)⟩, ⟨areaIndex (4,5,8),true,(223471/500000)⟩,
    ⟨areaIndex (2,4,8),true,(2833/8000)⟩, ⟨areaIndex (0,4,8),true,(98851/250000)⟩, ⟨areaIndex (0,4,6),false,(84049/200000)⟩,
    ⟨areaIndex (6,7,9),true,(12873/125000)⟩, ⟨areaIndex (1,8,9),false,(30623/125000)⟩, ⟨areaIndex (4,5,9),true,(130471/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 6,[275, 260, 274, 75, 174],⟨areaIndex (2,3,1),true,(3339/20000)⟩⟩, ⟨.polynomial 7,[0, 30, 262, 259, 23],⟨areaIndex (2,3,4),true,(188367/1000000)⟩⟩,
    ⟨.polynomial 8,[5, 260, 271, 0, 219],⟨areaIndex (0,3,4),true,(3173/12500)⟩⟩, ⟨.polynomial 48,[6, 247, 4, 263, 223],⟨areaIndex (2,4,7),true,(52183/200000)⟩⟩,
    ⟨.polynomial 77,[1, 243, 11, 260, 218],⟨areaIndex (0,4,9),true,(88533/500000)⟩⟩, ⟨.polynomial 49,[274, 10, 12, 253, 213],⟨areaIndex (0,4,5),true,(473089/1000000)⟩⟩,
    ⟨.polynomial 51,[4, 245, 12, 262, 220],⟨areaIndex (2,4,9),true,(9247/62500)⟩⟩, ⟨.polynomial 78,[9, 28, 273, 37, 50],⟨areaIndex (3,5,7),true,(157751/1000000)⟩⟩,
    ⟨.polynomial 92,[10, 243, 44, 263, 21],⟨areaIndex (0,5,6),true,(12041/125000)⟩⟩, ⟨.polynomial 53,[39, 245, 264, 14, 34],⟨areaIndex (4,5,6),true,(3371/25000)⟩⟩,
    ⟨.polynomial 54,[38, 245, 265, 27, 23],⟨areaIndex (5,1,6),true,(13773/125000)⟩⟩, ⟨.polynomial 14,[285, 269, 280, 10, 228],⟨areaIndex (0,3,1),true,(91081/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(91081/500000)⟩, ⟨areaIndex (5,1,6),true,(13773/125000)⟩, ⟨areaIndex (4,5,6),true,(3371/25000)⟩,
    ⟨areaIndex (0,5,6),true,(12041/125000)⟩, ⟨areaIndex (3,5,7),true,(157751/1000000)⟩, ⟨areaIndex (2,4,9),true,(9247/62500)⟩,
    ⟨areaIndex (0,4,5),true,(473089/1000000)⟩, ⟨areaIndex (0,4,9),true,(88533/500000)⟩, ⟨areaIndex (2,4,7),true,(52183/200000)⟩,
    ⟨areaIndex (0,3,4),true,(3173/12500)⟩, ⟨areaIndex (2,3,4),true,(188367/1000000)⟩, ⟨areaIndex (2,3,1),true,(3339/20000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 15,[0, 256, 281, 265, 227],⟨areaIndex (0,1,7),true,(119499/1000000)⟩⟩, ⟨.polynomial 55,[12, 257, 273, 266, 228],⟨areaIndex (2,1,7),true,(115103/1000000)⟩⟩,
    ⟨.polynomial 17,[259, 62, 257, 243, 33],⟨areaIndex (1,6,8),true,(167691/1000000)⟩⟩, ⟨.polynomial 57,[259, 63, 205, 243, 223],⟨areaIndex (1,7,9),true,(4421/40000)⟩⟩,
    ⟨.polynomial 79,[280, 34, 67, 258, 24],⟨areaIndex (6,7,8),true,(136721/1000000)⟩⟩, ⟨.polynomial 58,[290, 38, 283, 13, 59],⟨areaIndex (2,5,7),true,(63411/500000)⟩⟩,
    ⟨.polynomial 19,[284, 262, 5, 39, 60],⟨areaIndex (5,1,7),true,(150509/1000000)⟩⟩, ⟨.polynomial 59,[1, 247, 5, 35, 57],⟨areaIndex (2,7,8),true,(82413/500000)⟩⟩,
    ⟨.polynomial 81,[2, 4, 6, 24, 58],⟨areaIndex (2,7,9),true,(161943/1000000)⟩⟩, ⟨.polynomial 21,[13, 249, 274, 37, 59],⟨areaIndex (3,7,8),true,(30157/200000)⟩⟩,
    ⟨.polynomial 22,[14, 6, 275, 26, 60],⟨areaIndex (3,7,9),true,(151773/1000000)⟩⟩, ⟨.polynomial 23,[30, 8, 57, 41, 231],⟨areaIndex (0,6,8),true,(34251/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(34251/125000)⟩, ⟨areaIndex (3,7,9),true,(151773/1000000)⟩, ⟨areaIndex (3,7,8),true,(30157/200000)⟩,
    ⟨areaIndex (2,7,9),true,(161943/1000000)⟩, ⟨areaIndex (2,7,8),true,(82413/500000)⟩, ⟨areaIndex (5,1,7),true,(150509/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(63411/500000)⟩, ⟨areaIndex (6,7,8),true,(136721/1000000)⟩, ⟨areaIndex (1,7,9),true,(4421/40000)⟩,
    ⟨areaIndex (1,6,8),true,(167691/1000000)⟩, ⟨areaIndex (2,1,7),true,(115103/1000000)⟩, ⟨areaIndex (0,1,7),true,(119499/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 61,[53, 9, 48, 42, 232],⟨areaIndex (3,6,8),true,(224689/1000000)⟩⟩, ⟨.polynomial 24,[54, 73, 49, 264, 233],⟨areaIndex (3,8,9),true,(104759/1000000)⟩⟩,
    ⟨.polynomial 25,[269, 251, 265, 11, 46],⟨areaIndex (1,8,9),true,(167923/1000000)⟩⟩, ⟨.polynomial 82,[22, 0, 68, 266, 46],⟨areaIndex (0,8,9),true,(136849/1000000)⟩⟩,
    ⟨.polynomial 83,[69, 253, 0, 257, 38],⟨areaIndex (0,6,9),true,(196493/1000000)⟩⟩, ⟨.polynomial 84,[22, 2, 61, 268, 48],⟨areaIndex (2,8,9),true,(6291/50000)⟩⟩,
    ⟨.polynomial 93,[62, 255, 0, 259, 40],⟨areaIndex (2,6,9),true,(190831/1000000)⟩⟩, ⟨.polynomial 26,[54, 256, 5, 260, 41],⟨areaIndex (3,6,9),true,(169141/1000000)⟩⟩,
    ⟨.polynomial 27,[222, 257, 271, 261, 42],⟨areaIndex (4,6,9),true,(89503/500000)⟩⟩, ⟨.polynomial 63,[253, 72, 242],⟨areaIndex (0,4,5),false,(68741/100000)⟩⟩,
    ⟨.polynomial 30,[254, 21, 278],⟨areaIndex (0,4,7),false,(419967/1000000)⟩⟩, ⟨.polynomial 85,[304, 30, 54],⟨areaIndex (0,1,9),true,(197519/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(197519/500000)⟩, ⟨areaIndex (0,4,7),false,(419967/1000000)⟩, ⟨areaIndex (0,4,5),false,(68741/100000)⟩,
    ⟨areaIndex (4,6,9),true,(89503/500000)⟩, ⟨areaIndex (3,6,9),true,(169141/1000000)⟩, ⟨areaIndex (2,6,9),true,(190831/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(6291/50000)⟩, ⟨areaIndex (0,6,9),true,(196493/1000000)⟩, ⟨areaIndex (0,8,9),true,(136849/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(167923/1000000)⟩, ⟨areaIndex (3,8,9),true,(104759/1000000)⟩, ⟨areaIndex (3,6,8),true,(224689/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 86,[31, 8, 275],⟨areaIndex (0,4,8),true,(81383/200000)⟩⟩, ⟨.polynomial 31,[303, 24, 18],⟨areaIndex (0,5,1),true,(5672/15625)⟩⟩,
    ⟨.polynomial 31,[257, 304, 25],⟨areaIndex (5,1,7),false,(72919/250000)⟩⟩, ⟨.polynomial 32,[30, 15, 275],⟨areaIndex (0,5,8),true,(57917/125000)⟩⟩,
    ⟨.polynomial 87,[31, 11, 275],⟨areaIndex (0,5,9),true,(385821/1000000)⟩⟩, ⟨.polynomial 64,[28, 305, 272],⟨areaIndex (0,1,6),true,(305499/1000000)⟩⟩,
    ⟨.polynomial 33,[29, 42, 270],⟨areaIndex (0,1,8),true,(385789/1000000)⟩⟩, ⟨.polynomial 65,[36, 13, 282],⟨areaIndex (2,4,8),true,(91693/250000)⟩⟩,
    ⟨.polynomial 94,[303, 13, 279],⟨areaIndex (2,5,9),true,(376831/1000000)⟩⟩, ⟨.polynomial 95,[31, 25, 273],⟨areaIndex (2,1,8),true,(372929/1000000)⟩⟩,
    ⟨.polynomial 88,[32, 25, 30],⟨areaIndex (2,1,9),true,(387571/1000000)⟩⟩, ⟨.polynomial 66,[262, 75, 256],⟨areaIndex (3,4,5),false,(814649/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(814649/1000000)⟩, ⟨areaIndex (2,1,9),true,(387571/1000000)⟩, ⟨areaIndex (2,1,8),true,(372929/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(376831/1000000)⟩, ⟨areaIndex (2,4,8),true,(91693/250000)⟩, ⟨areaIndex (0,1,8),true,(385789/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(305499/1000000)⟩, ⟨areaIndex (0,5,9),true,(385821/1000000)⟩, ⟨areaIndex (0,5,8),true,(57917/125000)⟩,
    ⟨areaIndex (5,1,7),false,(72919/250000)⟩, ⟨areaIndex (0,5,1),true,(5672/15625)⟩, ⟨areaIndex (0,4,8),true,(81383/200000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 89,[262, 75, 53],⟨areaIndex (3,4,5),true,(100849/200000)⟩⟩, ⟨.polynomial 90,[305, 23, 288],⟨areaIndex (3,4,8),true,(290759/1000000)⟩⟩,
    ⟨.polynomial 35,[42, 303, 31],⟨areaIndex (3,5,1),true,(20063/50000)⟩⟩, ⟨.polynomial 67,[306, 26, 287],⟨areaIndex (3,5,8),true,(410689/1000000)⟩⟩,
    ⟨.polynomial 36,[307, 20, 287],⟨areaIndex (3,5,9),true,(355141/1000000)⟩⟩, ⟨.polynomial 37,[66, 263, 285],⟨areaIndex (3,5,8),false,(310831/500000)⟩⟩,
    ⟨.polynomial 38,[307, 32, 282],⟨areaIndex (3,1,8),true,(67357/200000)⟩⟩, ⟨.polynomial 39,[308, 32, 39],⟨areaIndex (3,1,9),true,(177649/500000)⟩⟩,
    ⟨.polynomial 68,[68, 266, 29],⟨areaIndex (3,1,8),false,(588023/1000000)⟩⟩, ⟨.polynomial 69,[47, 299, 294],⟨areaIndex (4,5,7),true,(8021/25000)⟩⟩,
    ⟨.polynomial 40,[303, 266, 43],⟨areaIndex (4,6,8),false,(11817/25000)⟩⟩, ⟨.polynomial 41,[267, 298, 32],⟨areaIndex (4,1,9),false,(7382/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(7382/15625)⟩, ⟨areaIndex (4,6,8),false,(11817/25000)⟩, ⟨areaIndex (4,5,7),true,(8021/25000)⟩,
    ⟨areaIndex (3,1,8),false,(588023/1000000)⟩, ⟨areaIndex (3,1,9),true,(177649/500000)⟩, ⟨areaIndex (3,1,8),true,(67357/200000)⟩,
    ⟨areaIndex (3,5,8),false,(310831/500000)⟩, ⟨areaIndex (3,5,9),true,(355141/1000000)⟩, ⟨areaIndex (3,5,8),true,(410689/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(20063/50000)⟩, ⟨areaIndex (3,4,8),true,(290759/1000000)⟩, ⟨areaIndex (3,4,5),true,(100849/200000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 42,[27, 299, 285],⟨areaIndex (4,6,8),true,(182503/500000)⟩⟩, ⟨.polynomial 96,[50, 297, 46],⟨areaIndex (5,1,8),true,(2967/8000)⟩⟩,
    ⟨.polynomial 70,[51, 297, 291],⟨areaIndex (5,1,9),true,(37023/125000)⟩⟩, ⟨.polynomial 71,[300, 299, 46],⟨areaIndex (5,7,8),true,(322721/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[61, 27, 271, 270, 269, 268],⟨areaIndex (0,4,9),true,(36041/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[63, 21, 272, 271, 270, 269],⟨areaIndex (2,4,9),true,(151401/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[18, 12, 273, 272, 271, 270],⟨areaIndex (3,5,9),false,(1687/3125)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[282, 10, 274, 273, 272, 271],⟨areaIndex (3,1,9),false,(59919/100000)⟩⟩,
    ⟨.polynomial 44,[15, 300],⟨areaIndex (4,5,9),true,(67221/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[14, 277, 276, 275, 274, 273],⟨areaIndex (1,8,9),false,(483/2000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[320, 312, 53, 277, 276, 275, 274],⟨areaIndex (6,7,9),true,(104923/1000000)⟩⟩, ⟨.polynomial 72,[291, 29, 316],⟨areaIndex (0,4,6),false,(419967/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(419967/1000000)⟩, ⟨areaIndex (6,7,9),true,(104923/1000000)⟩, ⟨areaIndex (1,8,9),false,(483/2000)⟩,
    ⟨areaIndex (4,5,9),true,(67221/250000)⟩, ⟨areaIndex (3,1,9),false,(59919/100000)⟩, ⟨areaIndex (3,5,9),false,(1687/3125)⟩,
    ⟨areaIndex (2,4,9),true,(151401/1000000)⟩, ⟨areaIndex (0,4,9),true,(36041/200000)⟩, ⟨areaIndex (5,7,8),true,(322721/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(37023/125000)⟩, ⟨areaIndex (5,1,8),true,(2967/8000)⟩, ⟨areaIndex (4,6,8),true,(182503/500000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 91,[7, 44, 311],⟨areaIndex (0,4,8),true,(205027/500000)⟩⟩, ⟨.polynomial 73,[7, 43, 312],⟨areaIndex (2,4,8),true,(370221/1000000)⟩⟩,
    ⟨.polynomial 45,[5, 313, 306],⟨areaIndex (4,5,8),true,(113721/250000)⟩⟩, ⟨.polynomial 75,[312, 310, 4],⟨areaIndex (5,7,9),true,(290923/1000000)⟩⟩,
    ⟨.polynomial 4,[351, 345, 350, 73, 297],⟨areaIndex (0,2,4),true,(87419/500000)⟩⟩, ⟨.polynomial 97,[0, 343, 350, 71, 42],⟨areaIndex (0,2,5),true,(3587/25000)⟩⟩,
    ⟨.polynomial 76,[75, 40, 66, 72, 298],⟨areaIndex (0,3,5),true,(54469/250000)⟩⟩, ⟨.polynomial 47,[345, 36, 39, 66, 298],⟨areaIndex (0,7,8),true,(180981/1000000)⟩⟩,
    ⟨.polynomial 6,[355, 340, 354, 78, 254],⟨areaIndex (2,3,1),true,(167961/1000000)⟩⟩, ⟨.polynomial 7,[0, 31, 342, 339, 24],⟨areaIndex (2,3,4),true,(48203/250000)⟩⟩,
    ⟨.polynomial 98,[1, 30, 343, 31, 25],⟨areaIndex (2,3,5),true,(180769/1000000)⟩⟩, ⟨.polynomial 8,[6, 341, 352, 1, 300],⟨areaIndex (0,3,4),true,(257633/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(257633/1000000)⟩, ⟨areaIndex (2,3,5),true,(180769/1000000)⟩, ⟨areaIndex (2,3,4),true,(48203/250000)⟩,
    ⟨areaIndex (2,3,1),true,(167961/1000000)⟩, ⟨areaIndex (0,7,8),true,(180981/1000000)⟩, ⟨areaIndex (0,3,5),true,(54469/250000)⟩,
    ⟨areaIndex (0,2,5),true,(3587/25000)⟩, ⟨areaIndex (0,2,4),true,(87419/500000)⟩, ⟨areaIndex (5,7,9),true,(290923/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(113721/250000)⟩, ⟨areaIndex (2,4,8),true,(370221/1000000)⟩, ⟨areaIndex (0,4,8),true,(205027/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 77,[0, 323, 11, 340, 298],⟨areaIndex (0,4,9),true,(11381/62500)⟩⟩, ⟨.polynomial 49,[354, 10, 12, 333, 293],⟨areaIndex (0,4,5),true,(482463/1000000)⟩⟩,
    ⟨.polynomial 51,[4, 325, 12, 342, 300],⟨areaIndex (2,4,9),true,(76777/500000)⟩⟩, ⟨.polynomial 99,[347, 12, 13, 335, 295],⟨areaIndex (2,4,5),true,(119353/250000)⟩⟩,
    ⟨.polynomial 100,[10, 30, 354, 0, 54],⟨areaIndex (2,5,7),true,(32889/250000)⟩⟩, ⟨.polynomial 78,[10, 31, 355, 40, 55],⟨areaIndex (3,5,7),true,(16991/100000)⟩⟩,
    ⟨.polynomial 92,[11, 325, 49, 345, 23],⟨areaIndex (0,5,6),true,(13/125)⟩⟩, ⟨.polynomial 101,[8, 326, 46, 346, 24],⟨areaIndex (2,5,6),true,(96059/1000000)⟩⟩,
    ⟨.polynomial 53,[43, 328, 347, 17, 38],⟨areaIndex (4,5,6),true,(35871/250000)⟩⟩, ⟨.polynomial 54,[42, 328, 348, 30, 26],⟨areaIndex (5,1,6),true,(2403/20000)⟩⟩,
    ⟨.polynomial 14,[368, 352, 363, 13, 311],⟨areaIndex (0,3,1),true,(18287/100000)⟩⟩, ⟨.polynomial 15,[0, 339, 364, 348, 310],⟨areaIndex (0,1,7),true,(14963/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(14963/125000)⟩, ⟨areaIndex (0,3,1),true,(18287/100000)⟩, ⟨areaIndex (5,1,6),true,(2403/20000)⟩,
    ⟨areaIndex (4,5,6),true,(35871/250000)⟩, ⟨areaIndex (2,5,6),true,(96059/1000000)⟩, ⟨areaIndex (0,5,6),true,(13/125)⟩,
    ⟨areaIndex (3,5,7),true,(16991/100000)⟩, ⟨areaIndex (2,5,7),true,(32889/250000)⟩, ⟨areaIndex (2,4,5),true,(119353/250000)⟩,
    ⟨areaIndex (2,4,9),true,(76777/500000)⟩, ⟨areaIndex (0,4,5),true,(482463/1000000)⟩, ⟨areaIndex (0,4,9),true,(11381/62500)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 55,[15, 340, 356, 349, 311],⟨areaIndex (2,1,7),true,(23079/200000)⟩⟩, ⟨.polynomial 17,[342, 70, 340, 326, 37],⟨areaIndex (1,6,8),true,(169667/1000000)⟩⟩,
    ⟨.polynomial 57,[342, 71, 288, 326, 306],⟨areaIndex (1,7,9),true,(111887/1000000)⟩⟩, ⟨.polynomial 79,[363, 38, 75, 341, 27],⟨areaIndex (6,7,8),true,(141507/1000000)⟩⟩,
    ⟨.polynomial 19,[366, 344, 4, 42, 65],⟨areaIndex (5,1,7),true,(153233/1000000)⟩⟩, ⟨.polynomial 59,[12, 329, 4, 37, 62],⟨areaIndex (2,7,8),true,(169623/1000000)⟩⟩,
    ⟨.polynomial 81,[13, 3, 5, 26, 63],⟨areaIndex (2,7,9),true,(82781/500000)⟩⟩, ⟨.polynomial 21,[13, 331, 356, 39, 64],⟨areaIndex (3,7,8),true,(157073/1000000)⟩⟩,
    ⟨.polynomial 22,[14, 5, 357, 28, 65],⟨areaIndex (3,7,9),true,(157937/1000000)⟩⟩, ⟨.polynomial 23,[32, 7, 62, 44, 313],⟨areaIndex (0,6,8),true,(286877/1000000)⟩⟩,
    ⟨.polynomial 60,[32, 79, 60, 345, 314],⟨areaIndex (2,8,9),true,(66031/500000)⟩⟩, ⟨.polynomial 61,[57, 9, 52, 46, 315],⟨areaIndex (3,6,8),true,(234889/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(234889/1000000)⟩, ⟨areaIndex (2,8,9),true,(66031/500000)⟩, ⟨areaIndex (0,6,8),true,(286877/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(157937/1000000)⟩, ⟨areaIndex (3,7,8),true,(157073/1000000)⟩, ⟨areaIndex (2,7,9),true,(82781/500000)⟩,
    ⟨areaIndex (2,7,8),true,(169623/1000000)⟩, ⟨areaIndex (5,1,7),true,(153233/1000000)⟩, ⟨areaIndex (6,7,8),true,(141507/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(111887/1000000)⟩, ⟨areaIndex (1,6,8),true,(169667/1000000)⟩, ⟨areaIndex (2,1,7),true,(23079/200000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 24,[58, 81, 53, 347, 316],⟨areaIndex (3,8,9),true,(27321/250000)⟩⟩, ⟨.polynomial 25,[352, 334, 348, 11, 50],⟨areaIndex (1,8,9),true,(84963/500000)⟩⟩,
    ⟨.polynomial 82,[25, 0, 74, 349, 50],⟨areaIndex (0,8,9),true,(17907/125000)⟩⟩, ⟨.polynomial 83,[75, 336, 0, 340, 41],⟨areaIndex (0,6,9),true,(207293/1000000)⟩⟩,
    ⟨.polynomial 93,[65, 337, 5, 341, 42],⟨areaIndex (2,6,9),true,(200107/1000000)⟩⟩, ⟨.polynomial 26,[57, 338, 4, 342, 43],⟨areaIndex (3,6,9),true,(178907/1000000)⟩⟩,
    ⟨.polynomial 27,[304, 339, 353, 343, 44],⟨areaIndex (4,6,9),true,(45397/250000)⟩⟩, ⟨.polynomial 63,[335, 77, 324],⟨areaIndex (0,4,5),false,(170291/250000)⟩⟩,
    ⟨.polynomial 30,[336, 20, 360],⟨areaIndex (0,4,7),false,(209881/500000)⟩⟩, ⟨.polynomial 85,[386, 32, 57],⟨areaIndex (0,1,9),true,(6307/15625)⟩⟩,
    ⟨.polynomial 86,[33, 7, 357],⟨areaIndex (0,4,8),true,(26147/62500)⟩⟩, ⟨.polynomial 31,[385, 23, 18],⟨areaIndex (0,5,1),true,(365937/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(365937/1000000)⟩, ⟨areaIndex (0,4,8),true,(26147/62500)⟩, ⟨areaIndex (0,1,9),true,(6307/15625)⟩,
    ⟨areaIndex (0,4,7),false,(209881/500000)⟩, ⟨areaIndex (0,4,5),false,(170291/250000)⟩, ⟨areaIndex (4,6,9),true,(45397/250000)⟩,
    ⟨areaIndex (3,6,9),true,(178907/1000000)⟩, ⟨areaIndex (2,6,9),true,(200107/1000000)⟩, ⟨areaIndex (0,6,9),true,(207293/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(17907/125000)⟩, ⟨areaIndex (1,8,9),true,(84963/500000)⟩, ⟨areaIndex (3,8,9),true,(27321/250000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 31,[339, 386, 24],⟨areaIndex (5,1,7),false,(291471/1000000)⟩⟩, ⟨.polynomial 32,[30, 15, 357],⟨areaIndex (0,5,8),true,(483877/1000000)⟩⟩,
    ⟨.polynomial 87,[31, 10, 357],⟨areaIndex (0,5,9),true,(404293/1000000)⟩⟩, ⟨.polynomial 33,[27, 43, 351],⟨areaIndex (0,1,8),true,(78737/200000)⟩⟩,
    ⟨.polynomial 65,[37, 17, 363],⟨areaIndex (2,4,8),true,(47327/125000)⟩⟩, ⟨.polynomial 94,[33, 12, 360],⟨areaIndex (2,5,9),true,(194583/500000)⟩⟩,
    ⟨.polynomial 95,[29, 24, 354],⟨areaIndex (2,1,8),true,(189009/500000)⟩⟩, ⟨.polynomial 88,[30, 24, 28],⟨areaIndex (2,1,9),true,(98211/250000)⟩⟩,
    ⟨.polynomial 66,[343, 77, 337],⟨areaIndex (3,4,5),false,(15797/20000)⟩⟩, ⟨.polynomial 89,[343, 77, 54],⟨areaIndex (3,4,5),true,(524573/1000000)⟩⟩,
    ⟨.polynomial 90,[386, 21, 369],⟨areaIndex (3,4,8),true,(73821/250000)⟩⟩, ⟨.polynomial 35,[41, 384, 30],⟨areaIndex (3,5,1),true,(416143/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(416143/1000000)⟩, ⟨areaIndex (3,4,8),true,(73821/250000)⟩, ⟨areaIndex (3,4,5),true,(524573/1000000)⟩,
    ⟨areaIndex (3,4,5),false,(15797/20000)⟩, ⟨areaIndex (2,1,9),true,(98211/250000)⟩, ⟨areaIndex (2,1,8),true,(189009/500000)⟩,
    ⟨areaIndex (2,5,9),true,(194583/500000)⟩, ⟨areaIndex (2,4,8),true,(47327/125000)⟩, ⟨areaIndex (0,1,8),true,(78737/200000)⟩,
    ⟨areaIndex (0,5,9),true,(404293/1000000)⟩, ⟨areaIndex (0,5,8),true,(483877/1000000)⟩, ⟨areaIndex (5,1,7),false,(291471/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 67,[387, 24, 368],⟨areaIndex (3,5,8),true,(420889/1000000)⟩⟩, ⟨.polynomial 36,[388, 19, 368],⟨areaIndex (3,5,9),true,(364907/1000000)⟩⟩,
    ⟨.polynomial 37,[67, 344, 366],⟨areaIndex (3,5,8),false,(7523/12500)⟩⟩, ⟨.polynomial 38,[388, 31, 363],⟨areaIndex (3,1,8),true,(343073/1000000)⟩⟩,
    ⟨.polynomial 39,[389, 31, 37],⟨areaIndex (3,1,9),true,(45353/125000)⟩⟩, ⟨.polynomial 68,[69, 347, 27],⟨areaIndex (3,1,8),false,(73033/125000)⟩⟩,
    ⟨.polynomial 102,[347, 346, 76],⟨areaIndex (4,5,8),false,(294101/500000)⟩⟩, ⟨.polynomial 102,[348, 64, 347],⟨areaIndex (5,1,8),false,(504193/1000000)⟩⟩,
    ⟨.polynomial 69,[47, 382, 377],⟨areaIndex (4,5,7),true,(82371/250000)⟩⟩, ⟨.polynomial 40,[386, 349, 43],⟨areaIndex (4,6,8),false,(29419/62500)⟩⟩,
    ⟨.polynomial 41,[350, 381, 32],⟨areaIndex (4,1,9),false,(94089/200000)⟩⟩, ⟨.polynomial 42,[28, 382, 368],⟨areaIndex (4,6,8),true,(91897/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(91897/250000)⟩, ⟨areaIndex (4,1,9),false,(94089/200000)⟩, ⟨areaIndex (4,6,8),false,(29419/62500)⟩,
    ⟨areaIndex (4,5,7),true,(82371/250000)⟩, ⟨areaIndex (5,1,8),false,(504193/1000000)⟩, ⟨areaIndex (4,5,8),false,(294101/500000)⟩,
    ⟨areaIndex (3,1,8),false,(73033/125000)⟩, ⟨areaIndex (3,1,9),true,(45353/125000)⟩, ⟨areaIndex (3,1,8),true,(343073/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(7523/12500)⟩, ⟨areaIndex (3,5,9),true,(364907/1000000)⟩, ⟨areaIndex (3,5,8),true,(420889/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 96,[50, 380, 46],⟨areaIndex (5,1,8),true,(382817/1000000)⟩⟩, ⟨.polynomial 70,[51, 380, 374],⟨areaIndex (5,1,9),true,(6123/20000)⟩⟩,
    ⟨.polynomial 71,[383, 382, 46],⟨areaIndex (5,7,8),true,(327507/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[63, 28, 354, 353, 352, 351],⟨areaIndex (0,4,9),true,(184359/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[66, 23, 355, 354, 353, 352],⟨areaIndex (2,4,9),true,(38961/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[20, 14, 356, 355, 354, 353],⟨areaIndex (3,5,9),false,(523161/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[365, 12, 357, 356, 355, 354],⟨areaIndex (3,1,9),false,(119633/200000)⟩⟩, ⟨.polynomial 44,[17, 383],⟨areaIndex (4,5,9),true,(34343/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[16, 360, 359, 358, 357, 356],⟨areaIndex (1,8,9),false,(47957/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[403, 395, 53, 360, 359, 358, 357],⟨areaIndex (6,7,9),true,(106229/1000000)⟩⟩,
    ⟨.polynomial 91,[6, 43, 393],⟨areaIndex (0,4,8),true,(84123/200000)⟩⟩, ⟨.polynomial 73,[6, 48, 394],⟨areaIndex (2,4,8),true,(190453/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(190453/500000)⟩, ⟨areaIndex (0,4,8),true,(84123/200000)⟩, ⟨areaIndex (6,7,9),true,(106229/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(47957/200000)⟩, ⟨areaIndex (4,5,9),true,(34343/125000)⟩, ⟨areaIndex (3,1,9),false,(119633/200000)⟩,
    ⟨areaIndex (3,5,9),false,(523161/1000000)⟩, ⟨areaIndex (2,4,9),true,(38961/250000)⟩, ⟨areaIndex (0,4,9),true,(184359/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(327507/1000000)⟩, ⟨areaIndex (5,1,9),true,(6123/20000)⟩, ⟨areaIndex (5,1,8),true,(382817/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 45,[4, 395, 388],⟨areaIndex (4,5,8),true,(57593/125000)⟩⟩, ⟨.polynomial 75,[394, 392, 3],⟨areaIndex (5,7,9),true,(292229/1000000)⟩⟩,
    ⟨.polynomial 4,[433, 427, 432, 74, 379],⟨areaIndex (0,2,4),true,(87769/500000)⟩⟩, ⟨.polynomial 97,[0, 425, 432, 73, 42],⟨areaIndex (0,2,5),true,(72891/500000)⟩⟩,
    ⟨.polynomial 76,[76, 40, 65, 74, 380],⟨areaIndex (0,3,5),true,(27873/125000)⟩⟩, ⟨.polynomial 47,[427, 37, 39, 65, 380],⟨areaIndex (0,7,8),true,(187503/1000000)⟩⟩,
    ⟨.polynomial 6,[437, 422, 436, 80, 336],⟨areaIndex (2,3,1),true,(168807/1000000)⟩⟩, ⟨.polynomial 7,[0, 32, 424, 421, 25],⟨areaIndex (2,3,4),true,(195781/1000000)⟩⟩,
    ⟨.polynomial 98,[1, 31, 425, 32, 26],⟨areaIndex (2,3,5),true,(187843/1000000)⟩⟩, ⟨.polynomial 8,[6, 423, 434, 1, 382],⟨areaIndex (0,3,4),true,(65051/250000)⟩⟩,
    ⟨.polynomial 77,[0, 405, 11, 422, 380],⟨areaIndex (0,4,9),true,(185677/1000000)⟩⟩, ⟨.polynomial 49,[436, 10, 12, 415, 375],⟨areaIndex (0,4,5),true,(122337/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(122337/250000)⟩, ⟨areaIndex (0,4,9),true,(185677/1000000)⟩, ⟨areaIndex (0,3,4),true,(65051/250000)⟩,
    ⟨areaIndex (2,3,5),true,(187843/1000000)⟩, ⟨areaIndex (2,3,4),true,(195781/1000000)⟩, ⟨areaIndex (2,3,1),true,(168807/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(187503/1000000)⟩, ⟨areaIndex (0,3,5),true,(27873/125000)⟩, ⟨areaIndex (0,2,5),true,(72891/500000)⟩,
    ⟨areaIndex (0,2,4),true,(87769/500000)⟩, ⟨areaIndex (5,7,9),true,(292229/1000000)⟩, ⟨areaIndex (4,5,8),true,(57593/125000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 51,[4, 407, 12, 424, 382],⟨areaIndex (2,4,9),true,(78639/500000)⟩⟩, ⟨.polynomial 99,[429, 12, 13, 417, 377],⟨areaIndex (2,4,5),true,(60539/125000)⟩⟩,
    ⟨.polynomial 100,[10, 29, 436, 0, 54],⟨areaIndex (2,5,7),true,(136639/1000000)⟩⟩, ⟨.polynomial 78,[10, 30, 437, 41, 55],⟨areaIndex (3,5,7),true,(179479/1000000)⟩⟩,
    ⟨.polynomial 92,[11, 407, 49, 427, 22],⟨areaIndex (0,5,6),true,(27877/250000)⟩⟩, ⟨.polynomial 101,[8, 408, 47, 428, 23],⟨areaIndex (2,5,6),true,(25643/250000)⟩⟩,
    ⟨.polynomial 53,[44, 410, 429, 17, 39],⟨areaIndex (4,5,6),true,(152257/1000000)⟩⟩, ⟨.polynomial 54,[43, 410, 430, 29, 25],⟨areaIndex (5,1,6),true,(64199/500000)⟩⟩,
    ⟨.polynomial 14,[450, 434, 445, 13, 393],⟨areaIndex (0,3,1),true,(183463/1000000)⟩⟩, ⟨.polynomial 15,[0, 421, 446, 430, 392],⟨areaIndex (0,1,7),true,(959/8000)⟩⟩,
    ⟨.polynomial 55,[15, 422, 438, 431, 393],⟨areaIndex (2,1,7),true,(115639/1000000)⟩⟩, ⟨.polynomial 103,[388, 26, 36, 39, 422],⟨areaIndex (5,1,9),false,(104941/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,1,9),false,(104941/250000)⟩, ⟨areaIndex (2,1,7),true,(115639/1000000)⟩, ⟨areaIndex (0,1,7),true,(959/8000)⟩,
    ⟨areaIndex (0,3,1),true,(183463/1000000)⟩, ⟨areaIndex (5,1,6),true,(64199/500000)⟩, ⟨areaIndex (4,5,6),true,(152257/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(25643/250000)⟩, ⟨areaIndex (0,5,6),true,(27877/250000)⟩, ⟨areaIndex (3,5,7),true,(179479/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(136639/1000000)⟩, ⟨areaIndex (2,4,5),true,(60539/125000)⟩, ⟨areaIndex (2,4,9),true,(78639/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 17,[425, 70, 423, 409, 37],⟨areaIndex (1,6,8),true,(34157/200000)⟩⟩, ⟨.polynomial 57,[425, 71, 371, 409, 389],⟨areaIndex (1,7,9),true,(112649/1000000)⟩⟩,
    ⟨.polynomial 19,[448, 426, 4, 41, 65],⟨areaIndex (5,1,7),true,(155907/1000000)⟩⟩, ⟨.polynomial 59,[12, 411, 4, 36, 62],⟨areaIndex (2,7,8),true,(173533/1000000)⟩⟩,
    ⟨.polynomial 81,[13, 2, 5, 26, 63],⟨areaIndex (2,7,9),true,(42187/250000)⟩⟩, ⟨.polynomial 21,[13, 413, 438, 38, 64],⟨areaIndex (3,7,8),true,(40441/250000)⟩⟩,
    ⟨.polynomial 104,[31, 76, 62, 425, 394],⟨areaIndex (0,8,9),true,(73691/500000)⟩⟩, ⟨.polynomial 105,[31, 6, 60, 43, 395],⟨areaIndex (2,6,8),true,(139089/500000)⟩⟩,
    ⟨.polynomial 60,[32, 78, 61, 427, 396],⟨areaIndex (2,8,9),true,(27239/200000)⟩⟩, ⟨.polynomial 106,[58, 421, 56, 428, 50],⟨areaIndex (3,8,9),true,(113233/1000000)⟩⟩,
    ⟨.polynomial 61,[59, 9, 54, 46, 398],⟨areaIndex (3,6,8),true,(240723/1000000)⟩⟩, ⟨.polynomial 25,[434, 416, 430, 10, 49],⟨areaIndex (1,8,9),true,(170861/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(170861/1000000)⟩, ⟨areaIndex (3,6,8),true,(240723/1000000)⟩, ⟨areaIndex (3,8,9),true,(113233/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(27239/200000)⟩, ⟨areaIndex (2,6,8),true,(139089/500000)⟩, ⟨areaIndex (0,8,9),true,(73691/500000)⟩,
    ⟨areaIndex (3,7,8),true,(40441/250000)⟩, ⟨areaIndex (2,7,9),true,(42187/250000)⟩, ⟨areaIndex (2,7,8),true,(173533/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(155907/1000000)⟩, ⟨areaIndex (1,7,9),true,(112649/1000000)⟩, ⟨areaIndex (1,6,8),true,(34157/200000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 83,[74, 417, 5, 421, 39],⟨areaIndex (0,6,9),true,(42743/200000)⟩⟩, ⟨.polynomial 93,[65, 418, 4, 422, 40],⟨areaIndex (2,6,9),true,(102593/500000)⟩⟩,
    ⟨.polynomial 26,[57, 419, 4, 423, 41],⟨areaIndex (3,6,9),true,(184637/1000000)⟩⟩, ⟨.polynomial 27,[385, 420, 434, 424, 42],⟨areaIndex (4,6,9),true,(182887/1000000)⟩⟩,
    ⟨.polynomial 63,[416, 76, 405],⟨areaIndex (0,4,5),false,(135647/200000)⟩⟩, ⟨.polynomial 30,[417, 19, 441],⟨areaIndex (0,4,7),false,(419591/1000000)⟩⟩,
    ⟨.polynomial 85,[467, 31, 55],⟨areaIndex (0,1,9),true,(25577/62500)⟩⟩, ⟨.polynomial 86,[32, 12, 438],⟨areaIndex (0,4,8),true,(426059/1000000)⟩⟩,
    ⟨.polynomial 31,[466, 22, 17],⟨areaIndex (0,5,1),true,(184391/500000)⟩⟩, ⟨.polynomial 87,[28, 8, 436],⟨areaIndex (0,5,9),true,(418223/1000000)⟩⟩,
    ⟨.polynomial 33,[24, 40, 430],⟨areaIndex (0,1,8),true,(200189/500000)⟩⟩, ⟨.polynomial 65,[34, 14, 442],⟨areaIndex (2,4,8),true,(386473/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(386473/1000000)⟩, ⟨areaIndex (0,1,8),true,(200189/500000)⟩, ⟨areaIndex (0,5,9),true,(418223/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(184391/500000)⟩, ⟨areaIndex (0,4,8),true,(426059/1000000)⟩, ⟨areaIndex (0,1,9),true,(25577/62500)⟩,
    ⟨areaIndex (0,4,7),false,(419591/1000000)⟩, ⟨areaIndex (0,4,5),false,(135647/200000)⟩, ⟨areaIndex (4,6,9),true,(182887/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(184637/1000000)⟩, ⟨areaIndex (2,6,9),true,(102593/500000)⟩, ⟨areaIndex (0,6,9),true,(42743/200000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 107,[30, 16, 440],⟨areaIndex (2,5,8),true,(379/800)⟩⟩, ⟨.polynomial 94,[31, 11, 440],⟨areaIndex (2,5,9),true,(200379/500000)⟩⟩,
    ⟨.polynomial 95,[27, 22, 434],⟨areaIndex (2,1,8),true,(95543/250000)⟩⟩, ⟨.polynomial 88,[28, 22, 25],⟨areaIndex (2,1,9),true,(99259/250000)⟩⟩,
    ⟨.polynomial 66,[423, 76, 417],⟨areaIndex (3,4,5),false,(774967/1000000)⟩⟩, ⟨.polynomial 66,[79, 77, 418],⟨areaIndex (3,4,1),true,(71501/100000)⟩⟩,
    ⟨.polynomial 89,[424, 77, 53],⟨areaIndex (3,4,5),true,(540633/1000000)⟩⟩, ⟨.polynomial 90,[467, 21, 450],⟨areaIndex (3,4,8),true,(299233/1000000)⟩⟩,
    ⟨.polynomial 35,[40, 465, 29],⟨areaIndex (3,5,1),true,(214193/500000)⟩⟩, ⟨.polynomial 108,[0, 79, 33],⟨areaIndex (3,1,9),true,(373529/1000000)⟩⟩,
    ⟨.polynomial 67,[469, 23, 450],⟨areaIndex (3,5,8),true,(426723/1000000)⟩⟩, ⟨.polynomial 36,[470, 20, 450],⟨areaIndex (3,5,9),true,(370637/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(370637/1000000)⟩, ⟨areaIndex (3,5,8),true,(426723/1000000)⟩, ⟨areaIndex (3,1,9),true,(373529/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(214193/500000)⟩, ⟨areaIndex (3,4,8),true,(299233/1000000)⟩, ⟨areaIndex (3,4,5),true,(540633/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(71501/100000)⟩, ⟨areaIndex (3,4,5),false,(774967/1000000)⟩, ⟨areaIndex (2,1,9),true,(99259/250000)⟩,
    ⟨areaIndex (2,1,8),true,(95543/250000)⟩, ⟨areaIndex (2,5,9),true,(200379/500000)⟩, ⟨areaIndex (2,5,8),true,(379/800)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 37,[66, 426, 448],⟨areaIndex (3,5,8),false,(585161/1000000)⟩⟩, ⟨.polynomial 38,[470, 31, 445],⟨areaIndex (3,1,8),true,(86941/250000)⟩⟩,
    ⟨.polynomial 68,[67, 428, 26],⟨areaIndex (3,1,8),false,(18197/31250)⟩⟩, ⟨.polynomial 102,[428, 427, 74],⟨areaIndex (4,5,8),false,(28813/50000)⟩⟩,
    ⟨.polynomial 102,[429, 63, 428],⟨areaIndex (5,1,8),false,(498333/1000000)⟩⟩, ⟨.polynomial 109,[69, 78, 75],⟨areaIndex (4,5,1),true,(110449/1000000)⟩⟩,
    ⟨.polynomial 69,[47, 464, 459],⟨areaIndex (4,5,7),true,(338257/1000000)⟩⟩, ⟨.polynomial 41,[431, 462, 31],⟨areaIndex (4,1,9),false,(46951/100000)⟩⟩,
    ⟨.polynomial 42,[28, 463, 449],⟨areaIndex (4,6,8),true,(368887/1000000)⟩⟩, ⟨.polynomial 96,[49, 461, 44],⟨areaIndex (5,1,8),true,(392183/1000000)⟩⟩,
    ⟨.polynomial 70,[50, 461, 455],⟨areaIndex (5,1,9),true,(157199/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[61, 27, 434, 433, 432, 431],⟨areaIndex (0,4,9),true,(93581/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(93581/500000)⟩, ⟨areaIndex (5,1,9),true,(157199/500000)⟩, ⟨areaIndex (5,1,8),true,(392183/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(368887/1000000)⟩, ⟨areaIndex (4,1,9),false,(46951/100000)⟩, ⟨areaIndex (4,5,7),true,(338257/1000000)⟩,
    ⟨areaIndex (4,5,1),true,(110449/1000000)⟩, ⟨areaIndex (5,1,8),false,(498333/1000000)⟩, ⟨areaIndex (4,5,8),false,(28813/50000)⟩,
    ⟨areaIndex (3,1,8),false,(18197/31250)⟩, ⟨areaIndex (3,1,8),true,(86941/250000)⟩, ⟨areaIndex (3,5,8),false,(585161/1000000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[64, 24, 435, 434, 433, 432],⟨areaIndex (2,4,9),true,(39699/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[20, 12, 436, 435, 434, 433],⟨areaIndex (3,5,9),false,(63981/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[445, 11, 437, 436, 435, 434],⟨areaIndex (3,1,9),false,(597631/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[21, 474, 438, 437, 436, 435],⟨areaIndex (4,1,9),true,(15371/40000)⟩⟩,
    ⟨.polynomial 44,[16, 464],⟨areaIndex (4,5,9),true,(139091/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[15, 441, 440, 439, 438, 437],⟨areaIndex (1,8,9),false,(119253/500000)⟩⟩,
    ⟨.polynomial 91,[6, 47, 473],⟨areaIndex (0,4,8),true,(53443/125000)⟩⟩, ⟨.polynomial 73,[6, 46, 474],⟨areaIndex (2,4,8),true,(387991/1000000)⟩⟩,
    ⟨.polynomial 45,[3, 475, 468],⟨areaIndex (4,5,8),true,(232091/500000)⟩⟩, ⟨.polynomial 4,[512, 506, 511, 71, 458],⟨areaIndex (0,2,4),true,(44003/250000)⟩⟩,
    ⟨.polynomial 97,[0, 504, 511, 70, 40],⟨areaIndex (0,2,5),true,(147473/1000000)⟩⟩, ⟨.polynomial 76,[73, 38, 62, 71, 459],⟨areaIndex (0,3,5),true,(226931/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(226931/1000000)⟩, ⟨areaIndex (0,2,5),true,(147473/1000000)⟩, ⟨areaIndex (0,2,4),true,(44003/250000)⟩,
    ⟨areaIndex (4,5,8),true,(232091/500000)⟩, ⟨areaIndex (2,4,8),true,(387991/1000000)⟩, ⟨areaIndex (0,4,8),true,(53443/125000)⟩,
    ⟨areaIndex (1,8,9),false,(119253/500000)⟩, ⟨areaIndex (4,5,9),true,(139091/500000)⟩, ⟨areaIndex (4,1,9),true,(15371/40000)⟩,
    ⟨areaIndex (3,1,9),false,(597631/1000000)⟩, ⟨areaIndex (3,5,9),false,(63981/125000)⟩, ⟨areaIndex (2,4,9),true,(39699/250000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 6,[515, 500, 514, 76, 414],⟨areaIndex (2,3,1),true,(42343/250000)⟩⟩, ⟨.polynomial 7,[0, 29, 502, 31, 22],⟨areaIndex (2,3,4),true,(201231/1000000)⟩⟩,
    ⟨.polynomial 98,[1, 27, 503, 29, 23],⟨areaIndex (2,3,5),true,(24067/125000)⟩⟩, ⟨.polynomial 8,[5, 33, 512, 1, 460],⟨areaIndex (0,3,4),true,(26809/100000)⟩⟩,
    ⟨.polynomial 77,[0, 483, 9, 500, 458],⟨areaIndex (0,4,9),true,(94859/500000)⟩⟩, ⟨.polynomial 49,[514, 8, 10, 23, 453],⟨areaIndex (0,4,5),true,(125913/250000)⟩⟩,
    ⟨.polynomial 51,[4, 485, 10, 502, 460],⟨areaIndex (2,4,9),true,(20087/125000)⟩⟩, ⟨.polynomial 99,[507, 10, 11, 25, 455],⟨areaIndex (2,4,5),true,(99539/200000)⟩⟩,
    ⟨.polynomial 100,[9, 25, 514, 0, 51],⟨areaIndex (2,5,7),true,(141793/1000000)⟩⟩, ⟨.polynomial 78,[9, 26, 515, 38, 52],⟨areaIndex (3,5,7),true,(187309/1000000)⟩⟩,
    ⟨.polynomial 92,[10, 485, 48, 505, 20],⟨areaIndex (0,5,6),true,(5861/50000)⟩⟩, ⟨.polynomial 101,[8, 486, 45, 506, 21],⟨areaIndex (2,5,6),true,(53899/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(53899/500000)⟩, ⟨areaIndex (0,5,6),true,(5861/50000)⟩, ⟨areaIndex (3,5,7),true,(187309/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(141793/1000000)⟩, ⟨areaIndex (2,4,5),true,(99539/200000)⟩, ⟨areaIndex (2,4,9),true,(20087/125000)⟩,
    ⟨areaIndex (0,4,5),true,(125913/250000)⟩, ⟨areaIndex (0,4,9),true,(94859/500000)⟩, ⟨areaIndex (0,3,4),true,(26809/100000)⟩,
    ⟨areaIndex (2,3,5),true,(24067/125000)⟩, ⟨areaIndex (2,3,4),true,(201231/1000000)⟩, ⟨areaIndex (2,3,1),true,(42343/250000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 53,[41, 488, 507, 15, 35],⟨areaIndex (4,5,6),true,(31939/200000)⟩⟩, ⟨.polynomial 54,[40, 488, 508, 26, 23],⟨areaIndex (5,1,6),true,(134959/1000000)⟩⟩,
    ⟨.polynomial 14,[528, 44, 523, 13, 471],⟨areaIndex (0,3,1),true,(23229/125000)⟩⟩, ⟨.polynomial 15,[0, 499, 524, 508, 470],⟨areaIndex (0,1,7),true,(1507/12500)⟩⟩,
    ⟨.polynomial 55,[15, 500, 516, 509, 471],⟨areaIndex (2,1,7),true,(115803/1000000)⟩⟩, ⟨.polynomial 103,[466, 23, 33, 36, 500],⟨areaIndex (5,1,9),false,(25919/62500)⟩⟩,
    ⟨.polynomial 17,[503, 66, 501, 487, 34],⟨areaIndex (1,6,8),true,(17131/100000)⟩⟩, ⟨.polynomial 19,[525, 503, 3, 36, 61],⟨areaIndex (5,1,7),true,(159029/1000000)⟩⟩,
    ⟨.polynomial 23,[25, 1, 57, 35, 468],⟨areaIndex (0,6,8),true,(150631/500000)⟩⟩, ⟨.polynomial 110,[25, 493, 56, 500, 41],⟨areaIndex (2,8,9),true,(2173/15625)⟩⟩,
    ⟨.polynomial 105,[26, 3, 55, 37, 470],⟨areaIndex (2,6,8),true,(56573/200000)⟩⟩, ⟨.polynomial 106,[51, 495, 48, 502, 43],⟨areaIndex (3,8,9),true,(58579/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(58579/500000)⟩, ⟨areaIndex (2,6,8),true,(56573/200000)⟩, ⟨areaIndex (2,8,9),true,(2173/15625)⟩,
    ⟨areaIndex (0,6,8),true,(150631/500000)⟩, ⟨areaIndex (5,1,7),true,(159029/1000000)⟩, ⟨areaIndex (1,6,8),true,(17131/100000)⟩,
    ⟨areaIndex (5,1,9),false,(25919/62500)⟩, ⟨areaIndex (2,1,7),true,(115803/1000000)⟩, ⟨areaIndex (0,1,7),true,(1507/12500)⟩,
    ⟨areaIndex (0,3,1),true,(23229/125000)⟩, ⟨areaIndex (5,1,6),true,(134959/1000000)⟩, ⟨areaIndex (4,5,6),true,(31939/200000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 61,[52, 5, 46, 39, 472],⟨areaIndex (3,6,8),true,(30603/125000)⟩⟩, ⟨.polynomial 111,[508, 497, 504, 39, 45],⟨areaIndex (1,8,9),true,(87647/500000)⟩⟩,
    ⟨.polynomial 82,[21, 0, 67, 505, 42],⟨areaIndex (0,8,9),true,(37973/250000)⟩⟩, ⟨.polynomial 93,[59, 492, 5, 496, 33],⟨areaIndex (2,6,9),true,(209043/1000000)⟩⟩,
    ⟨.polynomial 26,[54, 493, 4, 497, 34],⟨areaIndex (3,6,9),true,(47833/250000)⟩⟩, ⟨.polynomial 27,[37, 494, 508, 498, 35],⟨areaIndex (4,6,9),true,(93051/500000)⟩⟩,
    ⟨.polynomial 63,[490, 69, 479],⟨areaIndex (0,4,5),false,(67539/100000)⟩⟩, ⟨.polynomial 29,[0, 20, 18],⟨areaIndex (0,4,6),false,(15939/40000)⟩⟩,
    ⟨.polynomial 30,[492, 16, 516],⟨areaIndex (0,4,7),false,(209453/500000)⟩⟩, ⟨.polynomial 85,[542, 28, 49],⟨areaIndex (0,1,9),true,(6472/15625)⟩⟩,
    ⟨.polynomial 86,[29, 7, 513],⟨areaIndex (0,4,8),true,(43461/100000)⟩⟩, ⟨.polynomial 31,[541, 19, 15],⟨areaIndex (0,5,1),true,(372589/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(372589/1000000)⟩, ⟨areaIndex (0,4,8),true,(43461/100000)⟩, ⟨areaIndex (0,1,9),true,(6472/15625)⟩,
    ⟨areaIndex (0,4,7),false,(209453/500000)⟩, ⟨areaIndex (0,4,6),false,(15939/40000)⟩, ⟨areaIndex (0,4,5),false,(67539/100000)⟩,
    ⟨areaIndex (4,6,9),true,(93051/500000)⟩, ⟨areaIndex (3,6,9),true,(47833/250000)⟩, ⟨areaIndex (2,6,9),true,(209043/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(37973/250000)⟩, ⟨areaIndex (1,8,9),true,(87647/500000)⟩, ⟨areaIndex (3,6,8),true,(30603/125000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 112,[33, 494, 61],⟨areaIndex (2,5,8),true,(479759/1000000)⟩⟩, ⟨.polynomial 65,[30, 15, 516],⟨areaIndex (2,4,8),true,(6137/15625)⟩⟩,
    ⟨.polynomial 113,[29, 21, 18],⟨areaIndex (2,5,1),true,(3333/8000)⟩⟩, ⟨.polynomial 114,[0, 2, 58],⟨areaIndex (2,1,8),true,(398051/1000000)⟩⟩,
    ⟨.polynomial 107,[28, 17, 516],⟨areaIndex (2,5,8),true,(483663/1000000)⟩⟩, ⟨.polynomial 94,[29, 13, 516],⟨areaIndex (2,5,9),true,(409841/1000000)⟩⟩,
    ⟨.polynomial 66,[497, 69, 491],⟨areaIndex (3,4,5),false,(190681/250000)⟩⟩, ⟨.polynomial 66,[72, 70, 492],⟨areaIndex (3,4,1),true,(743313/1000000)⟩⟩,
    ⟨.polynomial 89,[498, 69, 47],⟨areaIndex (3,4,5),true,(109981/200000)⟩⟩, ⟨.polynomial 90,[541, 21, 524],⟨areaIndex (3,4,8),true,(151579/500000)⟩⟩,
    ⟨.polynomial 35,[36, 539, 26],⟨areaIndex (3,5,1),true,(219669/500000)⟩⟩, ⟨.polynomial 115,[0, 72, 66],⟨areaIndex (3,1,8),true,(22983/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(22983/62500)⟩, ⟨areaIndex (3,5,1),true,(219669/500000)⟩, ⟨areaIndex (3,4,8),true,(151579/500000)⟩,
    ⟨areaIndex (3,4,5),true,(109981/200000)⟩, ⟨areaIndex (3,4,1),true,(743313/1000000)⟩, ⟨areaIndex (3,4,5),false,(190681/250000)⟩,
    ⟨areaIndex (2,5,9),true,(409841/1000000)⟩, ⟨areaIndex (2,5,8),true,(483663/1000000)⟩, ⟨areaIndex (2,1,8),true,(398051/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(3333/8000)⟩, ⟨areaIndex (2,4,8),true,(6137/15625)⟩, ⟨areaIndex (2,5,8),true,(479759/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 108,[1, 72, 30],⟨areaIndex (3,1,9),true,(395271/1000000)⟩⟩, ⟨.polynomial 67,[544, 24, 525],⟨areaIndex (3,5,8),true,(53853/125000)⟩⟩,
    ⟨.polynomial 36,[545, 21, 525],⟨areaIndex (3,5,9),true,(94333/250000)⟩⟩, ⟨.polynomial 37,[61, 501, 523],⟨areaIndex (3,5,8),false,(71731/125000)⟩⟩,
    ⟨.polynomial 68,[61, 502, 26],⟨areaIndex (3,1,8),false,(577337/1000000)⟩⟩, ⟨.polynomial 102,[502, 501, 67],⟨areaIndex (4,5,8),false,(283447/500000)⟩⟩,
    ⟨.polynomial 102,[503, 57, 502],⟨areaIndex (5,1,8),false,(98979/200000)⟩⟩, ⟨.polynomial 109,[62, 71, 68],⟨areaIndex (4,5,1),true,(12307/100000)⟩⟩,
    ⟨.polynomial 69,[43, 538, 533],⟨areaIndex (4,5,7),true,(69139/200000)⟩⟩, ⟨.polynomial 41,[505, 536, 31],⟨areaIndex (4,1,9),false,(465077/1000000)⟩⟩,
    ⟨.polynomial 42,[28, 537, 523],⟨areaIndex (4,6,8),true,(186051/500000)⟩⟩, ⟨.polynomial 96,[45, 535, 40],⟨areaIndex (5,1,8),true,(399269/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(399269/1000000)⟩, ⟨areaIndex (4,6,8),true,(186051/500000)⟩, ⟨areaIndex (4,1,9),false,(465077/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(69139/200000)⟩, ⟨areaIndex (4,5,1),true,(12307/100000)⟩, ⟨areaIndex (5,1,8),false,(98979/200000)⟩,
    ⟨areaIndex (4,5,8),false,(283447/500000)⟩, ⟨areaIndex (3,1,8),false,(577337/1000000)⟩, ⟨areaIndex (3,5,8),false,(71731/125000)⟩,
    ⟨areaIndex (3,5,9),true,(94333/250000)⟩, ⟨areaIndex (3,5,8),true,(53853/125000)⟩, ⟨areaIndex (3,1,9),true,(395271/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 70,[46, 535, 529],⟨areaIndex (5,1,9),true,(320959/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[57, 26, 508, 507, 506, 505],⟨areaIndex (0,4,9),true,(38329/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[60, 24, 509, 508, 507, 506],⟨areaIndex (2,4,9),true,(161999/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[20, 11, 510, 509, 508, 507],⟨areaIndex (3,5,9),false,(503197/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[20, 547, 511, 510, 509, 508],⟨areaIndex (4,1,9),true,(195997/500000)⟩⟩, ⟨.polynomial 44,[14, 537],⟨areaIndex (4,5,9),true,(282199/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[18, 514, 513, 512, 511, 510],⟨areaIndex (1,8,9),false,(233061/1000000)⟩⟩, ⟨.polynomial 91,[5, 40, 546],⟨areaIndex (0,4,8),true,(436537/1000000)⟩⟩,
    ⟨.polynomial 73,[5, 46, 547],⟨areaIndex (2,4,8),true,(394071/1000000)⟩⟩, ⟨.polynomial 45,[3, 548, 541],⟨areaIndex (4,5,8),true,(468199/1000000)⟩⟩,
    ⟨.polynomial 4,[585, 579, 584, 66, 531],⟨areaIndex (0,2,4),true,(88733/500000)⟩⟩, ⟨.polynomial 97,[0, 577, 584, 65, 38],⟨areaIndex (0,2,5),true,(37803/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(37803/250000)⟩, ⟨areaIndex (0,2,4),true,(88733/500000)⟩, ⟨areaIndex (4,5,8),true,(468199/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(394071/1000000)⟩, ⟨areaIndex (0,4,8),true,(436537/1000000)⟩, ⟨areaIndex (1,8,9),false,(233061/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(282199/1000000)⟩, ⟨areaIndex (4,1,9),true,(195997/500000)⟩, ⟨areaIndex (3,5,9),false,(503197/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(161999/1000000)⟩, ⟨areaIndex (0,4,9),true,(38329/200000)⟩, ⟨areaIndex (5,1,9),true,(320959/1000000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 76,[68, 36, 57, 66, 532],⟨areaIndex (0,3,5),true,(59099/250000)⟩⟩, ⟨.polynomial 6,[588, 573, 587, 71, 487],⟨areaIndex (2,3,1),true,(17041/100000)⟩⟩,
    ⟨.polynomial 7,[0, 28, 575, 30, 21],⟨areaIndex (2,3,4),true,(209217/1000000)⟩⟩, ⟨.polynomial 98,[1, 25, 576, 28, 22],⟨areaIndex (2,3,5),true,(98967/500000)⟩⟩,
    ⟨.polynomial 116,[66, 28, 26, 569, 529],⟨areaIndex (3,7,8),true,(176859/1000000)⟩⟩, ⟨.polynomial 117,[572, 0, 67, 52, 25],⟨areaIndex (3,6,7),true,(4343/40000)⟩⟩,
    ⟨.polynomial 8,[7, 34, 587, 3, 535],⟨areaIndex (0,3,4),true,(279807/1000000)⟩⟩, ⟨.polynomial 77,[0, 558, 11, 575, 533],⟨areaIndex (0,4,9),true,(97683/500000)⟩⟩,
    ⟨.polynomial 49,[589, 10, 12, 24, 528],⟨areaIndex (0,4,5),true,(3227/6250)⟩⟩, ⟨.polynomial 99,[581, 11, 12, 25, 529],⟨areaIndex (2,4,5),true,(254597/500000)⟩⟩,
    ⟨.polynomial 100,[10, 25, 588, 0, 51],⟨areaIndex (2,5,7),true,(18439/125000)⟩⟩, ⟨.polynomial 78,[10, 26, 589, 38, 52],⟨areaIndex (3,5,7),true,(196719/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(196719/1000000)⟩, ⟨areaIndex (2,5,7),true,(18439/125000)⟩, ⟨areaIndex (2,4,5),true,(254597/500000)⟩,
    ⟨areaIndex (0,4,5),true,(3227/6250)⟩, ⟨areaIndex (0,4,9),true,(97683/500000)⟩, ⟨areaIndex (0,3,4),true,(279807/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(4343/40000)⟩, ⟨areaIndex (3,7,8),true,(176859/1000000)⟩, ⟨areaIndex (2,3,5),true,(98967/500000)⟩,
    ⟨areaIndex (2,3,4),true,(209217/1000000)⟩, ⟨areaIndex (2,3,1),true,(17041/100000)⟩, ⟨areaIndex (0,3,5),true,(59099/250000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 101,[8, 559, 42, 579, 20],⟨areaIndex (2,5,6),true,(112327/1000000)⟩⟩, ⟨.polynomial 118,[46, 15, 44, 29, 30],⟨areaIndex (2,4,5),true,(514427/1000000)⟩⟩,
    ⟨.polynomial 53,[41, 562, 581, 16, 34],⟨areaIndex (4,5,6),true,(164997/1000000)⟩⟩, ⟨.polynomial 54,[40, 562, 582, 26, 23],⟨areaIndex (5,1,6),true,(35129/250000)⟩⟩,
    ⟨.polynomial 14,[602, 44, 597, 14, 545],⟨areaIndex (0,3,1),true,(189217/1000000)⟩⟩, ⟨.polynomial 15,[0, 573, 598, 582, 544],⟨areaIndex (0,1,7),true,(60769/500000)⟩⟩,
    ⟨.polynomial 55,[16, 574, 590, 583, 545],⟨areaIndex (2,1,7),true,(116103/1000000)⟩⟩, ⟨.polynomial 17,[576, 65, 574, 560, 33],⟨areaIndex (1,6,8),true,(17383/100000)⟩⟩,
    ⟨.polynomial 79,[596, 33, 71, 574, 60],⟨areaIndex (6,7,8),true,(39289/250000)⟩⟩, ⟨.polynomial 19,[599, 577, 3, 36, 60],⟨areaIndex (5,1,7),true,(162237/1000000)⟩⟩,
    ⟨.polynomial 105,[25, 2, 54, 35, 542],⟨areaIndex (2,6,8),true,(295371/1000000)⟩⟩, ⟨.polynomial 106,[49, 567, 45, 574, 41],⟨areaIndex (3,8,9),true,(120411/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(120411/1000000)⟩, ⟨areaIndex (2,6,8),true,(295371/1000000)⟩, ⟨areaIndex (5,1,7),true,(162237/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(39289/250000)⟩, ⟨areaIndex (1,6,8),true,(17383/100000)⟩, ⟨areaIndex (2,1,7),true,(116103/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(60769/500000)⟩, ⟨areaIndex (0,3,1),true,(189217/1000000)⟩, ⟨areaIndex (5,1,6),true,(35129/250000)⟩,
    ⟨areaIndex (4,5,6),true,(164997/1000000)⟩, ⟨areaIndex (2,4,5),true,(514427/1000000)⟩, ⟨areaIndex (2,5,6),true,(112327/1000000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 61,[50, 4, 48, 37, 544],⟨areaIndex (3,6,8),true,(258437/1000000)⟩⟩, ⟨.polynomial 111,[580, 569, 576, 37, 43],⟨areaIndex (1,8,9),true,(22419/125000)⟩⟩,
    ⟨.polynomial 82,[18, 0, 64, 577, 40],⟨areaIndex (0,8,9),true,(19771/125000)⟩⟩, ⟨.polynomial 26,[50, 564, 3, 568, 32],⟨areaIndex (3,6,9),true,(12861/62500)⟩⟩,
    ⟨.polynomial 119,[35, 572, 579, 39, 33],⟨areaIndex (4,5,9),true,(142247/500000)⟩⟩, ⟨.polynomial 27,[36, 566, 580, 570, 34],⟨areaIndex (4,6,9),true,(19353/100000)⟩⟩,
    ⟨.polynomial 63,[562, 66, 551],⟨areaIndex (0,4,5),false,(671583/1000000)⟩⟩, ⟨.polynomial 85,[612, 23, 45],⟨areaIndex (0,1,9),true,(424289/1000000)⟩⟩,
    ⟨.polynomial 86,[24, 5, 583],⟨areaIndex (0,4,8),true,(223267/500000)⟩⟩, ⟨.polynomial 31,[611, 15, 11],⟨areaIndex (0,5,1),true,(15071/40000)⟩⟩,
    ⟨.polynomial 31,[565, 612, 12],⟨areaIndex (0,1,7),false,(124469/500000)⟩⟩, ⟨.polynomial 120,[564, 68, 556],⟨areaIndex (2,4,5),false,(799437/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(799437/1000000)⟩, ⟨areaIndex (0,1,7),false,(124469/500000)⟩, ⟨areaIndex (0,5,1),true,(15071/40000)⟩,
    ⟨areaIndex (0,4,8),true,(223267/500000)⟩, ⟨areaIndex (0,1,9),true,(424289/1000000)⟩, ⟨areaIndex (0,4,5),false,(671583/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(19353/100000)⟩, ⟨areaIndex (4,5,9),true,(142247/500000)⟩, ⟨areaIndex (3,6,9),true,(12861/62500)⟩,
    ⟨areaIndex (0,8,9),true,(19771/125000)⟩, ⟨areaIndex (1,8,9),true,(22419/125000)⟩, ⟨areaIndex (3,6,8),true,(258437/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 120,[22, 69, 557],⟨areaIndex (2,4,1),true,(352673/500000)⟩⟩, ⟨.polynomial 113,[26, 18, 15],⟨areaIndex (2,5,1),true,(106463/250000)⟩⟩,
    ⟨.polynomial 107,[25, 15, 586],⟨areaIndex (2,5,8),true,(250349/500000)⟩⟩, ⟨.polynomial 66,[566, 64, 560],⟨areaIndex (3,4,5),false,(187943/250000)⟩⟩,
    ⟨.polynomial 66,[67, 65, 561],⟨areaIndex (3,4,1),true,(763537/1000000)⟩⟩, ⟨.polynomial 89,[567, 63, 43],⟨areaIndex (3,4,5),true,(558023/1000000)⟩⟩,
    ⟨.polynomial 90,[610, 18, 593],⟨areaIndex (3,4,8),true,(306411/1000000)⟩⟩, ⟨.polynomial 35,[31, 608, 21],⟨areaIndex (3,5,1),true,(112989/250000)⟩⟩,
    ⟨.polynomial 35,[569, 609, 22],⟨areaIndex (3,5,7),false,(360763/1000000)⟩⟩, ⟨.polynomial 115,[1, 67, 62],⟨areaIndex (3,1,8),true,(77577/200000)⟩⟩,
    ⟨.polynomial 67,[613, 21, 594],⟨areaIndex (3,5,8),true,(444437/1000000)⟩⟩, ⟨.polynomial 36,[614, 19, 594],⟨areaIndex (3,5,9),true,(12243/31250)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(12243/31250)⟩, ⟨areaIndex (3,5,8),true,(444437/1000000)⟩, ⟨areaIndex (3,1,8),true,(77577/200000)⟩,
    ⟨areaIndex (3,5,7),false,(360763/1000000)⟩, ⟨areaIndex (3,5,1),true,(112989/250000)⟩, ⟨areaIndex (3,4,8),true,(306411/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(558023/1000000)⟩, ⟨areaIndex (3,4,1),true,(763537/1000000)⟩, ⟨areaIndex (3,4,5),false,(187943/250000)⟩,
    ⟨areaIndex (2,5,8),true,(250349/500000)⟩, ⟨areaIndex (2,5,1),true,(106463/250000)⟩, ⟨areaIndex (2,4,1),true,(352673/500000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 37,[56, 570, 592],⟨areaIndex (3,5,8),false,(565197/1000000)⟩⟩, ⟨.polynomial 121,[570, 64, 27],⟨areaIndex (4,1,7),true,(141113/500000)⟩⟩,
    ⟨.polynomial 102,[571, 570, 62],⟨areaIndex (4,5,8),false,(8747/15625)⟩⟩, ⟨.polynomial 102,[572, 53, 571],⟨areaIndex (5,1,8),false,(245439/500000)⟩⟩,
    ⟨.polynomial 109,[23, 66, 63],⟨areaIndex (4,5,1),true,(17547/125000)⟩⟩, ⟨.polynomial 69,[38, 607, 602],⟨areaIndex (4,5,7),true,(350997/1000000)⟩⟩,
    ⟨.polynomial 41,[574, 605, 28],⟨areaIndex (4,1,9),false,(461019/1000000)⟩⟩, ⟨.polynomial 42,[25, 606, 592],⟨areaIndex (4,6,8),true,(37953/100000)⟩⟩,
    ⟨.polynomial 96,[40, 604, 36],⟨areaIndex (5,1,8),true,(203673/500000)⟩⟩, ⟨.polynomial 96,[41, 5, 605],⟨areaIndex (1,6,8),false,(128681/500000)⟩⟩,
    ⟨.polynomial 70,[42, 605, 599],⟨areaIndex (5,1,9),true,(81629/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[52, 26, 578, 577, 576, 575],⟨areaIndex (0,4,9),true,(198093/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(198093/1000000)⟩, ⟨areaIndex (5,1,9),true,(81629/250000)⟩, ⟨areaIndex (1,6,8),false,(128681/500000)⟩,
    ⟨areaIndex (5,1,8),true,(203673/500000)⟩, ⟨areaIndex (4,6,8),true,(37953/100000)⟩, ⟨areaIndex (4,1,9),false,(461019/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(350997/1000000)⟩, ⟨areaIndex (4,5,1),true,(17547/125000)⟩, ⟨areaIndex (5,1,8),false,(245439/500000)⟩,
    ⟨areaIndex (4,5,8),false,(8747/15625)⟩, ⟨areaIndex (4,1,7),true,(141113/500000)⟩, ⟨areaIndex (3,5,8),false,(565197/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[20, 11, 579, 578, 577, 576],⟨areaIndex (3,5,9),false,(24793/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[20, 616, 580, 579, 578, 577],⟨areaIndex (4,1,9),true,(39751/100000)⟩⟩,
    ⟨.polynomial 44,[14, 606],⟨areaIndex (4,5,9),true,(58173/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[17, 583, 582, 581, 580, 579],⟨areaIndex (1,8,9),false,(56891/250000)⟩⟩,
    ⟨.polynomial 122,[584, 38],⟨areaIndex (3,1,8),false,(564661/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[59, 619, 44, 584, 583, 582, 581],⟨areaIndex (6,7,9),true,(14343/125000)⟩⟩,
    ⟨.polynomial 0,[598, 48, 16],⟨areaIndex (0,4,7),false,(207351/500000)⟩⟩, ⟨.polynomial 91,[7, 40, 618],⟨areaIndex (0,4,8),true,(449261/1000000)⟩⟩,
    ⟨.polynomial 45,[5, 619, 612],⟨areaIndex (4,5,8),true,(95373/200000)⟩⟩, ⟨.polynomial 123,[14, 39, 610],⟨areaIndex (4,1,6),false,(174489/1000000)⟩⟩,
    ⟨.polynomial 75,[619, 617, 4],⟨areaIndex (5,7,9),true,(37593/125000)⟩⟩, ⟨.polynomial 4,[658, 652, 657, 64, 604],⟨areaIndex (0,2,4),true,(44907/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(44907/250000)⟩, ⟨areaIndex (5,7,9),true,(37593/125000)⟩, ⟨areaIndex (4,1,6),false,(174489/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(95373/200000)⟩, ⟨areaIndex (0,4,8),true,(449261/1000000)⟩, ⟨areaIndex (0,4,7),false,(207351/500000)⟩,
    ⟨areaIndex (6,7,9),true,(14343/125000)⟩, ⟨areaIndex (3,1,8),false,(564661/1000000)⟩, ⟨areaIndex (1,8,9),false,(56891/250000)⟩,
    ⟨areaIndex (4,5,9),true,(58173/200000)⟩, ⟨areaIndex (4,1,9),true,(39751/100000)⟩, ⟨areaIndex (3,5,9),false,(24793/50000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 97,[0, 650, 657, 63, 5],⟨areaIndex (0,2,5),true,(156071/1000000)⟩⟩, ⟨.polynomial 5,[64, 55, 654, 651, 604],⟨areaIndex (0,4,7),true,(789/3125)⟩⟩,
    ⟨.polynomial 6,[661, 37, 660, 71, 560],⟨areaIndex (2,3,1),true,(17409/100000)⟩⟩, ⟨.polynomial 7,[0, 32, 648, 34, 10],⟨areaIndex (2,3,4),true,(3441/15625)⟩⟩,
    ⟨.polynomial 98,[1, 29, 649, 32, 11],⟨areaIndex (2,3,5),true,(211461/1000000)⟩⟩, ⟨.polynomial 8,[5, 36, 658, 1, 606],⟨areaIndex (0,3,4),true,(292811/1000000)⟩⟩,
    ⟨.polynomial 124,[0, 24, 4, 36, 47],⟨areaIndex (3,4,7),true,(181411/500000)⟩⟩, ⟨.polynomial 77,[1, 630, 11, 647, 605],⟨areaIndex (0,4,9),true,(202383/1000000)⟩⟩,
    ⟨.polynomial 49,[661, 11, 12, 27, 600],⟨areaIndex (0,4,5),true,(268629/500000)⟩⟩, ⟨.polynomial 125,[8, 39, 0, 4, 45],⟨areaIndex (0,3,5),true,(62763/250000)⟩⟩,
    ⟨.polynomial 78,[0, 28, 660, 40, 51],⟨areaIndex (3,5,7),true,(52121/250000)⟩⟩, ⟨.polynomial 118,[45, 14, 44, 30, 31],⟨areaIndex (2,4,5),true,(556879/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(556879/1000000)⟩, ⟨areaIndex (3,5,7),true,(52121/250000)⟩, ⟨areaIndex (0,3,5),true,(62763/250000)⟩,
    ⟨areaIndex (0,4,5),true,(268629/500000)⟩, ⟨areaIndex (0,4,9),true,(202383/1000000)⟩, ⟨areaIndex (3,4,7),true,(181411/500000)⟩,
    ⟨areaIndex (0,3,4),true,(292811/1000000)⟩, ⟨areaIndex (2,3,5),true,(211461/1000000)⟩, ⟨areaIndex (2,3,4),true,(3441/15625)⟩,
    ⟨areaIndex (2,3,1),true,(17409/100000)⟩, ⟨areaIndex (0,4,7),true,(789/3125)⟩, ⟨areaIndex (0,2,5),true,(156071/1000000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 126,[40, 15, 37, 31, 32],⟨areaIndex (3,4,5),true,(566149/1000000)⟩⟩, ⟨.polynomial 53,[0, 633, 652, 16, 36],⟨areaIndex (4,5,6),true,(85811/500000)⟩⟩,
    ⟨.polynomial 54,[42, 633, 653, 27, 25],⟨areaIndex (5,1,6),true,(36501/250000)⟩⟩, ⟨.polynomial 127,[654, 16, 4, 634, 26],⟨areaIndex (5,6,7),true,(95507/1000000)⟩⟩,
    ⟨.polynomial 14,[674, 47, 669, 13, 617],⟨areaIndex (0,3,1),true,(38739/200000)⟩⟩, ⟨.polynomial 15,[0, 39, 670, 654, 616],⟨areaIndex (0,1,7),true,(123479/1000000)⟩⟩,
    ⟨.polynomial 128,[46, 64, 44, 31, 38],⟨areaIndex (3,1,9),true,(423139/1000000)⟩⟩, ⟨.polynomial 129,[612, 33, 21, 39, 646],⟨areaIndex (5,1,6),false,(2589/12500)⟩⟩,
    ⟨.polynomial 17,[649, 66, 647, 633, 37],⟨areaIndex (1,6,8),true,(88089/500000)⟩⟩, ⟨.polynomial 18,[26, 48, 671, 14, 39],⟨areaIndex (0,3,7),false,(82527/250000)⟩⟩,
    ⟨.polynomial 19,[672, 44, 4, 40, 27],⟨areaIndex (5,1,7),true,(167801/1000000)⟩⟩, ⟨.polynomial 106,[52, 639, 48, 646, 44],⟨areaIndex (3,8,9),true,(124737/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(124737/1000000)⟩, ⟨areaIndex (5,1,7),true,(167801/1000000)⟩, ⟨areaIndex (0,3,7),false,(82527/250000)⟩,
    ⟨areaIndex (1,6,8),true,(88089/500000)⟩, ⟨areaIndex (5,1,6),false,(2589/12500)⟩, ⟨areaIndex (3,1,9),true,(423139/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(123479/1000000)⟩, ⟨areaIndex (0,3,1),true,(38739/200000)⟩, ⟨areaIndex (5,6,7),true,(95507/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(36501/250000)⟩, ⟨areaIndex (4,5,6),true,(85811/500000)⟩, ⟨areaIndex (3,4,5),true,(566149/1000000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 61,[53, 3, 50, 40, 616],⟨areaIndex (3,6,8),true,(54869/200000)⟩⟩, ⟨.polynomial 111,[652, 641, 648, 40, 46],⟨areaIndex (1,8,9),true,(45741/250000)⟩⟩,
    ⟨.polynomial 82,[18, 0, 66, 649, 43],⟨areaIndex (0,8,9),true,(16591/100000)⟩⟩, ⟨.polynomial 130,[621, 44, 667, 1, 650],⟨areaIndex (3,1,9),false,(585401/1000000)⟩⟩,
    ⟨.polynomial 26,[9, 637, 4, 641, 36],⟨areaIndex (3,6,9),true,(223903/1000000)⟩⟩, ⟨.polynomial 119,[39, 645, 652, 42, 37],⟨areaIndex (4,5,9),true,(73973/250000)⟩⟩,
    ⟨.polynomial 27,[40, 639, 653, 643, 38],⟨areaIndex (4,6,9),true,(200459/1000000)⟩⟩, ⟨.polynomial 131,[9, 68, 668],⟨areaIndex (0,3,1),false,(243023/500000)⟩⟩,
    ⟨.polynomial 63,[636, 70, 625],⟨areaIndex (0,4,5),false,(667397/1000000)⟩⟩, ⟨.polynomial 86,[25, 6, 656],⟨areaIndex (0,4,8),true,(461293/1000000)⟩⟩,
    ⟨.polynomial 31,[684, 16, 11],⟨areaIndex (0,5,1),true,(9607/25000)⟩⟩, ⟨.polynomial 120,[636, 69, 628],⟨areaIndex (2,4,5),false,(79021/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(79021/100000)⟩, ⟨areaIndex (0,5,1),true,(9607/25000)⟩, ⟨areaIndex (0,4,8),true,(461293/1000000)⟩,
    ⟨areaIndex (0,4,5),false,(667397/1000000)⟩, ⟨areaIndex (0,3,1),false,(243023/500000)⟩, ⟨areaIndex (4,6,9),true,(200459/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(73973/250000)⟩, ⟨areaIndex (3,6,9),true,(223903/1000000)⟩, ⟨areaIndex (3,1,9),false,(585401/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(16591/100000)⟩, ⟨areaIndex (1,8,9),true,(45741/250000)⟩, ⟨areaIndex (3,6,8),true,(54869/200000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 120,[24, 70, 629],⟨areaIndex (2,4,1),true,(30281/40000)⟩⟩, ⟨.polynomial 66,[636, 65, 630],⟨areaIndex (3,4,5),false,(369577/500000)⟩⟩,
    ⟨.polynomial 66,[25, 66, 631],⟨areaIndex (3,4,1),true,(792399/1000000)⟩⟩, ⟨.polynomial 132,[679, 11, 56],⟨areaIndex (3,4,1),false,(47671/50000)⟩⟩,
    ⟨.polynomial 90,[680, 16, 663],⟨areaIndex (3,4,8),true,(310737/1000000)⟩⟩, ⟨.polynomial 133,[69, 680, 21],⟨areaIndex (3,1,6),true,(84459/250000)⟩⟩,
    ⟨.polynomial 35,[31, 679, 19],⟨areaIndex (3,5,1),true,(93857/200000)⟩⟩, ⟨.polynomial 115,[0, 68, 63],⟨areaIndex (3,1,8),true,(105711/250000)⟩⟩,
    ⟨.polynomial 67,[683, 19, 664],⟨areaIndex (3,5,8),true,(92069/200000)⟩⟩, ⟨.polynomial 36,[684, 16, 664],⟨areaIndex (3,5,9),true,(409903/1000000)⟩⟩,
    ⟨.polynomial 37,[57, 640, 662],⟨areaIndex (3,5,8),false,(27893/50000)⟩⟩, ⟨.polynomial 121,[640, 65, 24],⟨areaIndex (4,1,7),true,(73273/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(73273/250000)⟩, ⟨areaIndex (3,5,8),false,(27893/50000)⟩, ⟨areaIndex (3,5,9),true,(409903/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(92069/200000)⟩, ⟨areaIndex (3,1,8),true,(105711/250000)⟩, ⟨areaIndex (3,5,1),true,(93857/200000)⟩,
    ⟨areaIndex (3,1,6),true,(84459/250000)⟩, ⟨areaIndex (3,4,8),true,(310737/1000000)⟩, ⟨areaIndex (3,4,1),false,(47671/50000)⟩,
    ⟨areaIndex (3,4,1),true,(792399/1000000)⟩, ⟨areaIndex (3,4,5),false,(369577/500000)⟩, ⟨areaIndex (2,4,1),true,(30281/40000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 102,[641, 640, 63],⟨areaIndex (4,5,8),false,(551731/1000000)⟩⟩, ⟨.polynomial 102,[642, 52, 641],⟨areaIndex (5,1,8),false,(120553/250000)⟩⟩,
    ⟨.polynomial 109,[20, 67, 63],⟨areaIndex (4,5,1),true,(161389/1000000)⟩⟩, ⟨.polynomial 109,[644, 68, 64],⟨areaIndex (4,5,9),false,(360209/1000000)⟩⟩,
    ⟨.polynomial 69,[38, 678, 36],⟨areaIndex (4,5,7),true,(360129/1000000)⟩⟩, ⟨.polynomial 41,[645, 676, 27],⟨areaIndex (4,1,9),false,(457407/1000000)⟩⟩,
    ⟨.polynomial 42,[23, 677, 663],⟨areaIndex (4,6,8),true,(386459/1000000)⟩⟩, ⟨.polynomial 96,[40, 5, 675],⟨areaIndex (1,6,8),false,(30401/125000)⟩⟩,
    ⟨.polynomial 70,[41, 675, 669],⟨areaIndex (5,1,9),true,(83001/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[51, 23, 648, 647, 646, 645],⟨areaIndex (0,4,9),true,(6427/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[20, 11, 649, 648, 647, 646],⟨areaIndex (3,5,9),false,(488123/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[20, 686, 650, 649, 648, 647],⟨areaIndex (4,1,9),true,(405381/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(405381/1000000)⟩, ⟨areaIndex (3,5,9),false,(488123/1000000)⟩, ⟨areaIndex (0,4,9),true,(6427/31250)⟩,
    ⟨areaIndex (5,1,9),true,(83001/250000)⟩, ⟨areaIndex (1,6,8),false,(30401/125000)⟩, ⟨areaIndex (4,6,8),true,(386459/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(457407/1000000)⟩, ⟨areaIndex (4,5,7),true,(360129/1000000)⟩, ⟨areaIndex (4,5,9),false,(360209/1000000)⟩,
    ⟨areaIndex (4,5,1),true,(161389/1000000)⟩, ⟨areaIndex (5,1,8),false,(120553/250000)⟩, ⟨areaIndex (4,5,8),false,(551731/1000000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 44,[14, 676],⟨areaIndex (4,5,9),true,(301741/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[17, 653, 652, 651, 650, 649],⟨areaIndex (1,8,9),false,(21803/100000)⟩⟩,
    ⟨.polynomial 122,[654, 36],⟨areaIndex (3,1,8),false,(551417/1000000)⟩⟩, ⟨.polynomial 0,[667, 45, 15],⟨areaIndex (0,4,7),false,(80379/200000)⟩⟩,
    ⟨.polynomial 91,[6, 37, 687],⟨areaIndex (0,4,8),true,(232287/500000)⟩⟩, ⟨.polynomial 134,[6, 704, 684],⟨areaIndex (3,6,9),false,(302123/1000000)⟩⟩,
    ⟨.polynomial 45,[5, 689, 682],⟨areaIndex (4,5,8),true,(487741/1000000)⟩⟩, ⟨.polynomial 4,[726, 720, 725, 61, 35],⟨areaIndex (0,2,4),true,(11801/62500)⟩⟩,
    ⟨.polynomial 97,[0, 718, 725, 59, 4],⟨areaIndex (0,2,5),true,(10501/62500)⟩⟩, ⟨.polynomial 6,[728, 32, 727, 65, 627],⟨areaIndex (2,3,1),true,(93011/500000)⟩⟩,
    ⟨.polynomial 98,[0, 25, 715, 27, 7],⟨areaIndex (2,3,5),true,(117223/500000)⟩⟩, ⟨.polynomial 49,[724, 4, 6, 20, 663],⟨areaIndex (0,4,5),true,(563793/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(563793/1000000)⟩, ⟨areaIndex (2,3,5),true,(117223/500000)⟩, ⟨areaIndex (2,3,1),true,(93011/500000)⟩,
    ⟨areaIndex (0,2,5),true,(10501/62500)⟩, ⟨areaIndex (0,2,4),true,(11801/62500)⟩, ⟨areaIndex (4,5,8),true,(487741/1000000)⟩,
    ⟨areaIndex (3,6,9),false,(302123/1000000)⟩, ⟨areaIndex (0,4,8),true,(232287/500000)⟩, ⟨areaIndex (0,4,7),false,(80379/200000)⟩,
    ⟨areaIndex (3,1,8),false,(551417/1000000)⟩, ⟨areaIndex (1,8,9),false,(21803/100000)⟩, ⟨areaIndex (4,5,9),true,(301741/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 52,[33, 5, 31, 21, 664],⟨areaIndex (3,4,5),true,(595381/1000000)⟩⟩, ⟨.polynomial 12,[671, 19, 34, 696, 700],⟨areaIndex (3,4,9),false,(118563/1000000)⟩⟩,
    ⟨.polynomial 125,[5, 1, 2, 3, 38],⟨areaIndex (0,3,5),true,(293861/1000000)⟩⟩, ⟨.polynomial 78,[0, 22, 725, 2, 42],⟨areaIndex (3,5,7),true,(60383/250000)⟩⟩,
    ⟨.polynomial 126,[33, 9, 31, 25, 26],⟨areaIndex (3,4,5),true,(9824/15625)⟩⟩, ⟨.polynomial 53,[0, 697, 716, 10, 30],⟨areaIndex (4,5,6),true,(93063/500000)⟩⟩,
    ⟨.polynomial 54,[35, 697, 717, 21, 19],⟨areaIndex (5,1,6),true,(76333/500000)⟩⟩, ⟨.polynomial 14,[737, 40, 732, 9, 680],⟨areaIndex (0,3,1),true,(204767/1000000)⟩⟩,
    ⟨.polynomial 15,[0, 32, 733, 717, 40],⟨areaIndex (0,1,7),true,(65321/500000)⟩⟩, ⟨.polynomial 16,[1, 708, 734, 37, 41],⟨areaIndex (0,1,8),true,(456841/1000000)⟩⟩,
    ⟨.polynomial 135,[47, 709, 0, 31, 686],⟨areaIndex (5,1,8),true,(415923/1000000)⟩⟩, ⟨.polynomial 128,[40, 57, 39, 26, 33],⟨areaIndex (3,1,9),true,(117297/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(117297/250000)⟩, ⟨areaIndex (5,1,8),true,(415923/1000000)⟩, ⟨areaIndex (0,1,8),true,(456841/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(65321/500000)⟩, ⟨areaIndex (0,3,1),true,(204767/1000000)⟩, ⟨areaIndex (5,1,6),true,(76333/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93063/500000)⟩, ⟨areaIndex (3,4,5),true,(9824/15625)⟩, ⟨areaIndex (3,5,7),true,(60383/250000)⟩,
    ⟨areaIndex (0,3,5),true,(293861/1000000)⟩, ⟨areaIndex (3,4,9),false,(118563/1000000)⟩, ⟨areaIndex (3,4,5),true,(595381/1000000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 103,[677, 22, 30, 34, 711],⟨areaIndex (5,1,9),false,(388729/1000000)⟩⟩, ⟨.polynomial 80,[43, 694, 60, 698, 19],⟨areaIndex (1,6,8),true,(94221/500000)⟩⟩,
    ⟨.polynomial 136,[7, 695, 706, 699, 30],⟨areaIndex (5,6,9),true,(93939/1000000)⟩⟩, ⟨.polynomial 19,[737, 39, 6, 34, 23],⟨areaIndex (5,1,7),true,(184887/1000000)⟩⟩,
    ⟨.polynomial 61,[47, 2, 44, 33, 680],⟨areaIndex (3,6,8),true,(302667/1000000)⟩⟩, ⟨.polynomial 111,[716, 705, 712, 6, 40],⟨areaIndex (1,8,9),true,(187089/1000000)⟩⟩,
    ⟨.polynomial 130,[730, 0, 6, 713, 36],⟨areaIndex (3,8,9),true,(66717/500000)⟩⟩, ⟨.polynomial 26,[7, 700, 0, 704, 29],⟨areaIndex (3,6,9),true,(128523/500000)⟩⟩,
    ⟨.polynomial 26,[26, 30, 1, 705, 701],⟨areaIndex (3,1,9),false,(287433/500000)⟩⟩, ⟨.polynomial 119,[33, 709, 716, 36, 31],⟨areaIndex (4,5,9),true,(314529/1000000)⟩⟩,
    ⟨.polynomial 119,[34, 710, 717, 37, 42],⟨areaIndex (1,8,9),true,(9519/50000)⟩⟩, ⟨.polynomial 27,[35, 704, 718, 708, 33],⟨areaIndex (4,6,9),true,(106291/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(106291/500000)⟩, ⟨areaIndex (1,8,9),true,(9519/50000)⟩, ⟨areaIndex (4,5,9),true,(314529/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(287433/500000)⟩, ⟨areaIndex (3,6,9),true,(128523/500000)⟩, ⟨areaIndex (3,8,9),true,(66717/500000)⟩,
    ⟨areaIndex (1,8,9),true,(187089/1000000)⟩, ⟨areaIndex (3,6,8),true,(302667/1000000)⟩, ⟨areaIndex (5,1,7),true,(184887/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(93939/1000000)⟩, ⟨areaIndex (1,6,8),true,(94221/500000)⟩, ⟨areaIndex (5,1,9),false,(388729/1000000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 66,[19, 56, 689],⟨areaIndex (3,5,1),false,(55039/100000)⟩⟩, ⟨.polynomial 66,[20, 54, 690],⟨areaIndex (3,4,1),true,(174463/200000)⟩⟩,
    ⟨.polynomial 137,[24, 6, 2],⟨areaIndex (3,4,6),true,(70213/200000)⟩⟩, ⟨.polynomial 35,[23, 736, 11],⟨areaIndex (3,5,1),true,(519419/1000000)⟩⟩,
    ⟨.polynomial 115,[0, 55, 50],⟨areaIndex (3,1,8),true,(31097/62500)⟩⟩, ⟨.polynomial 108,[1, 8, 16],⟨areaIndex (3,5,9),false,(27761/62500)⟩⟩,
    ⟨.polynomial 108,[2, 56, 9],⟨areaIndex (5,1,9),true,(44307/125000)⟩⟩, ⟨.polynomial 36,[742, 1, 16],⟨areaIndex (3,6,9),false,(257237/1000000)⟩⟩,
    ⟨.polynomial 37,[2, 698, 720],⟨areaIndex (3,5,8),false,(7909/15625)⟩⟩, ⟨.polynomial 138,[16, 1, 714],⟨areaIndex (3,8,9),true,(13843/100000)⟩⟩,
    ⟨.polynomial 121,[699, 53, 18],⟨areaIndex (4,1,7),true,(31931/100000)⟩⟩, ⟨.polynomial 109,[700, 13, 4],⟨areaIndex (4,1,9),true,(443279/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(443279/1000000)⟩, ⟨areaIndex (4,1,7),true,(31931/100000)⟩, ⟨areaIndex (3,8,9),true,(13843/100000)⟩,
    ⟨areaIndex (3,5,8),false,(7909/15625)⟩, ⟨areaIndex (3,6,9),false,(257237/1000000)⟩, ⟨areaIndex (5,1,9),true,(44307/125000)⟩,
    ⟨areaIndex (3,5,9),false,(27761/62500)⟩, ⟨areaIndex (3,1,8),true,(31097/62500)⟩, ⟨areaIndex (3,5,1),true,(519419/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(70213/200000)⟩, ⟨areaIndex (3,4,1),true,(174463/200000)⟩, ⟨areaIndex (3,5,1),false,(55039/100000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 41,[0, 731, 13],⟨areaIndex (4,1,8),true,(726659/1000000)⟩⟩, ⟨.polynomial 41,[701, 732, 14],⟨areaIndex (4,1,9),false,(449991/1000000)⟩⟩,
    ⟨.polynomial 139,[1, 0],⟨areaIndex (3,4,1),false,(230827/250000)⟩⟩, ⟨.polynomial 140,[12, 750, 33],⟨areaIndex (3,4,5),true,(630191/1000000)⟩⟩,
    ⟨.polynomial 141,[1, 749, 5],⟨areaIndex (3,4,7),false,(255499/500000)⟩⟩, ⟨.polynomial 142,[753, 7, 736],⟨areaIndex (3,4,8),true,(32443/100000)⟩⟩,
    ⟨.polynomial 143,[2, 751, 16, 38, 1],⟨areaIndex (3,5,1),true,(527007/1000000)⟩⟩, ⟨.polynomial 143,[2, 18, 3, 752, 39],⟨areaIndex (3,4,1),false,(184357/200000)⟩⟩,
    ⟨.polynomial 144,[4, 15, 2, 1, 11],⟨areaIndex (3,4,1),true,(191447/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(191447/200000)⟩, ⟨areaIndex (3,4,1),false,(184357/200000)⟩, ⟨areaIndex (3,5,1),true,(527007/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(32443/100000)⟩, ⟨areaIndex (3,4,7),false,(255499/500000)⟩, ⟨areaIndex (3,4,5),true,(630191/1000000)⟩,
    ⟨areaIndex (3,4,1),false,(230827/250000)⟩, ⟨areaIndex (4,1,9),false,(449991/1000000)⟩, ⟨areaIndex (4,1,8),true,(726659/1000000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,4,1)) (low := (191447/200000)) (high := (184357/200000)) hb58
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmppmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
