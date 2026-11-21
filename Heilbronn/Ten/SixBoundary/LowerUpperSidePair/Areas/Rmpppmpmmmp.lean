module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmpmmmp

/-! Scalar-area row `rmpppmpmmmp` of the six-contact BIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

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
open UpperPairSidePair (cost_seed cap_seed zero_seed equation_clause quad_cost_clause signed_clause)
open UpperPairSidePair.ScalarTrace

namespace rmpppmpmmmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (1,6,8),false,(1697845810031659129/2459523134761000000)⟩, ⟨areaIndex (4,1,9),false,(16865932234155493/25254596950000000)⟩,
    ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,7,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,1,7),true,(279/1000)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (1,6,8) true ((1697845810031659129/2459523134761000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (4,1,9) true ((16865932234155493/25254596950000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC039 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,7,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.originalDomain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,4) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,5,1) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨2,4,5,1,6⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨2,5,1,6,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,2,1,7,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,2,5,1,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,2,3,4,5⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨6,2,4,5,1⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨7,2,3,1,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,2,3,1,7⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨8,2,5,1,7⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,2,1,6,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨9,3,6,7,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (0,2,4,6))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (2,5,1,6))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (2,1,6,8))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (3,7,8,9))

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.affine (4,5,8,9))

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.affine (4,1,7,8))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.affine (4,1,8,9))

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.affine (4,6,8,9))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (5,6,8,9))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (1,6,8,9))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (6,7,8,9))

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.quad (3,8,4,5) [7, 9] false)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.quad (4,5,9,8) [7] false)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.quad (4,1,9,8) [7] false)

def clause43 : Clause := [(rel43.index facts true).getD []]

def terms44 : SignedPoly := [(-5,[(5,9,3)]), (-3,[(5,9,4)]), (-3,[(5,9,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply signed_clause hs terms44 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).1
  change min (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + min (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + min (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) ≤ 11*sarea (W 5) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 5) (W 9) (W 8) ≤ 5*sarea (W 5) (W 9) (W 8) := by
    have hd : 0 < sarea (W 5) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms45 : SignedPoly := [(-5,[(1,9,3)]), (-3,[(1,9,4)]), (-3,[(1,9,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply signed_clause hs terms45 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 9)).1
  change min (3*sarea (W 1) (W 9) (W 3)) (5*sarea (W 1) (W 9) (W 3)) + min (3*sarea (W 1) (W 9) (W 4)) (5*sarea (W 1) (W 9) (W 4)) + min (3*sarea (W 1) (W 9) (W 8)) (5*sarea (W 1) (W 9) (W 8)) ≤ 11*sarea (W 1) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 9) (W 3) ≤ 3*sarea (W 1) (W 9) (W 3) := by
    have hd : sarea (W 1) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 9) (W 4) ≤ 5*sarea (W 1) (W 9) (W 4) := by
    have hd : 0 < sarea (W 1) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (1,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 1) (W 9) (W 8) ≤ 5*sarea (W 1) (W 9) (W 8) := by
    have hd : 0 < sarea (W 1) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (1,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel46 : Relation := (.fan (2,1,8) 6)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (2,1,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (4,6,8) 9)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.fan (6,7,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨3,0,2,4,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨1,2,3,5,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨6,2,3,7,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨6,2,5,1,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨6,2,1,7,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨8,2,3,5,6⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨9,2,3,4,1⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.affine (2,4,5,1))

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.affine (2,5,8,9))

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.affine (2,1,6,7))

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.affine (2,7,8,9))

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.affine (3,5,8,9))

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.affine (3,1,8,9))

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.affine (4,5,1,8))

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.affine (4,5,6,7))

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.fan (2,7,8) 9)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨2,3,1,7,8⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨3,4,5,6,8⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨5,2,4,1,9⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨8,3,5,1,9⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨9,5,1,7,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.affine (3,4,8,9))

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.affine (4,1,7,9))

def clause83 : Clause := [(rel83.index facts false).getD []]

def terms84 : SignedPoly := [(1,[(4,5,8)]), (1,[(3,4,8)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause84.Holds (areaVars W) := by
  apply signed_clause hs terms84 _ (by decide +kernel)
  simpa [terms84,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.1

def rel85 : Relation := (.fan (5,6,8) 9)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨5,2,1,7,8⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.plucker ⟨8,5,1,6,9⟩)

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨9,2,4,5,6⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨9,5,1,6,8⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.affine (2,4,5,7))

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (3,6,8,9))

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.fan (2,1,9) 6)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨9,3,4,5,6⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.affine (2,3,8,9))

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.affine (2,1,8,9))

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨2,5,1,6,9⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.affine (2,4,8,9))

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.affine (2,1,6,9))

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨8,2,4,5,1⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (2,5,1,9))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (4,5,1,9))

def clause109 : Clause := [(rel109.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,5) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,5,9,8) [7] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,1,9,8) [7] false (by decide +kernel),
    clause44_holds p hs,
    clause45_holds p hs,
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    clause84_holds p hs,
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 68, 66],⟨areaIndex (2,4,6),false,(244573/500000)⟩⟩, ⟨.polynomial 1,[14, 57, 55],⟨areaIndex (5,1,6),false,(43/100)⟩⟩,
    ⟨.polynomial 2,[11, 50, 30],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 2,[12, 51, 45],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 3,[12, 46, 28],⟨areaIndex (3,5,9),false,(201267/500000)⟩⟩, ⟨.polynomial 4,[12, 47, 27],⟨areaIndex (3,1,9),false,(433419/1000000)⟩⟩,
    ⟨.polynomial 5,[66, 60, 65, 62, 19],⟨areaIndex (2,4,6),true,(146897/1000000)⟩⟩, ⟨.polynomial 6,[63, 59, 62, 61, 20],⟨areaIndex (2,6,8),true,(146897/1000000)⟩⟩,
    ⟨.polynomial 7,[72, 57, 70, 58, 15],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 8,[73, 52, 71, 55, 16],⟨areaIndex (2,3,7),true,(139631/1000000)⟩⟩,
    ⟨.polynomial 9,[1, 44, 69, 59, 24],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩, ⟨.polynomial 10,[2, 42, 4, 60, 25],⟨areaIndex (3,4,6),true,(33731/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(33731/250000)⟩, ⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,7),true,(139631/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (2,6,8),true,(146897/1000000)⟩, ⟨areaIndex (2,4,6),true,(146897/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(433419/1000000)⟩, ⟨areaIndex (3,5,9),false,(201267/500000)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (5,1,6),false,(43/100)⟩, ⟨areaIndex (2,4,6),false,(244573/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[3, 40, 70, 60, 21],⟨areaIndex (2,4,9),true,(124991/1000000)⟩⟩, ⟨.polynomial 12,[72, 50, 0, 54, 18],⟨areaIndex (2,4,5),true,(38417/125000)⟩⟩,
    ⟨.polynomial 13,[78, 55, 71, 3, 29],⟨areaIndex (3,5,1),true,(65171/500000)⟩⟩, ⟨.polynomial 14,[72, 49, 67, 56, 30],⟨areaIndex (5,1,8),true,(143769/1000000)⟩⟩,
    ⟨.polynomial 15,[72, 52, 70, 56, 15],⟨areaIndex (5,1,6),true,(106091/1000000)⟩⟩, ⟨.polynomial 16,[7, 40, 70, 60, 27],⟨areaIndex (3,1,7),true,(111973/1000000)⟩⟩,
    ⟨.polynomial 17,[80, 52, 70, 67, 25],⟨areaIndex (2,4,8),true,(177241/500000)⟩⟩, ⟨.polynomial 18,[81, 42, 71, 62, 26],⟨areaIndex (2,7,8),true,(81639/250000)⟩⟩,
    ⟨.polynomial 19,[72, 46, 0, 4, 32],⟨areaIndex (1,7,8),true,(124389/1000000)⟩⟩, ⟨.polynomial 20,[73, 42, 13, 43, 25],⟨areaIndex (2,8,9),true,(56643/500000)⟩⟩,
    ⟨.polynomial 21,[17, 18, 70, 46, 64],⟨areaIndex (4,5,9),false,(108013/200000)⟩⟩, ⟨.polynomial 22,[17, 19, 71, 45, 65],⟨areaIndex (4,1,9),false,(294319/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(294319/500000)⟩, ⟨areaIndex (4,5,9),false,(108013/200000)⟩, ⟨areaIndex (2,8,9),true,(56643/500000)⟩,
    ⟨areaIndex (1,7,8),true,(124389/1000000)⟩, ⟨areaIndex (2,7,8),true,(81639/250000)⟩, ⟨areaIndex (2,4,8),true,(177241/500000)⟩,
    ⟨areaIndex (3,1,7),true,(111973/1000000)⟩, ⟨areaIndex (5,1,6),true,(106091/1000000)⟩, ⟨areaIndex (5,1,8),true,(143769/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(65171/500000)⟩, ⟨areaIndex (2,4,5),true,(38417/125000)⟩, ⟨areaIndex (2,4,9),true,(124991/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[72, 45, 68, 52, 21],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩, ⟨.polynomial 24,[73, 45, 67, 54, 21],⟨areaIndex (3,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 25,[70, 46, 0, 47, 23],⟨areaIndex (6,7,9),true,(67167/500000)⟩⟩, ⟨.polynomial 26,[64, 48, 2, 51, 23],⟨areaIndex (5,6,9),true,(126301/500000)⟩⟩,
    ⟨.polynomial 27,[61, 49, 3, 50, 24],⟨areaIndex (1,6,9),true,(126301/500000)⟩⟩, ⟨.polynomial 28,[97, 95, 22],⟨areaIndex (0,2,4),true,(332897/1000000)⟩⟩,
    ⟨.polynomial 29,[86, 84, 13],⟨areaIndex (2,5,1),true,(292091/1000000)⟩⟩, ⟨.polynomial 30,[85, 42, 23],⟨areaIndex (1,6,8),false,(85911/125000)⟩⟩,
    ⟨.polynomial 31,[6, 74, 52],⟨areaIndex (3,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 32,[10, 29, 57],⟨areaIndex (4,5,8),false,(296663/500000)⟩⟩,
    ⟨.polynomial 33,[69, 64, 13],⟨areaIndex (4,1,8),true,(310389/1000000)⟩⟩, ⟨.polynomial 34,[11, 31, 57],⟨areaIndex (4,1,8),false,(641899/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(641899/1000000)⟩, ⟨areaIndex (4,1,8),true,(310389/1000000)⟩, ⟨areaIndex (4,5,8),false,(296663/500000)⟩,
    ⟨areaIndex (3,7,8),true,(76067/250000)⟩, ⟨areaIndex (1,6,8),false,(85911/125000)⟩, ⟨areaIndex (2,5,1),true,(292091/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(332897/1000000)⟩, ⟨areaIndex (1,6,9),true,(126301/500000)⟩, ⟨areaIndex (5,6,9),true,(126301/500000)⟩,
    ⟨areaIndex (6,7,9),true,(67167/500000)⟩, ⟨areaIndex (3,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,6,9),true,(29567/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[11, 64, 57],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩, ⟨.polynomial 36,[9, 61, 58],⟨areaIndex (5,6,8),true,(219301/500000)⟩⟩,
    ⟨.polynomial 37,[9, 60, 59],⟨areaIndex (1,6,8),true,(219301/500000)⟩⟩, ⟨.polynomial 38,[12, 60, 59],⟨areaIndex (6,7,8),true,(160167/500000)⟩⟩,
    ⟨.polynomial 39,[49],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩, ⟨.polynomial 40,[50],⟨areaIndex (3,4,5),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 41,[51],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩, ⟨.polynomial 42,[39],⟨areaIndex (4,5,9),true,(302739/1000000)⟩⟩,
    ⟨.polynomial 43,[40],⟨areaIndex (4,1,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[109, 104, 97, 48, 47, 46, 45],⟨areaIndex (2,1,9),true,(505363/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[34, 9, 49, 48, 47, 46],⟨areaIndex (4,6,9),true,(119779/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[55, 85, 50, 49, 48, 47],⟨areaIndex (5,8,9),false,(7657/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(7657/40000)⟩, ⟨areaIndex (4,6,9),true,(119779/1000000)⟩, ⟨areaIndex (2,1,9),true,(505363/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(302739/1000000)⟩, ⟨areaIndex (4,5,9),true,(302739/1000000)⟩, ⟨areaIndex (3,4,1),true,(411739/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(411739/1000000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩, ⟨areaIndex (6,7,8),true,(160167/500000)⟩,
    ⟨areaIndex (1,6,8),true,(219301/500000)⟩, ⟨areaIndex (5,6,8),true,(219301/500000)⟩, ⟨areaIndex (4,6,8),true,(76067/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 44,[4, 72],⟨areaIndex (3,5,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 45,[4, 71],⟨areaIndex (3,1,9),true,(237443/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[95, 82, 10, 53, 52, 51, 50],⟨areaIndex (6,7,9),true,(31/200)⟩⟩, ⟨.polynomial 46,[62, 105, 12],⟨areaIndex (2,6,8),false,(395583/1000000)⟩⟩,
    ⟨.polynomial 47,[6, 30, 74],⟨areaIndex (2,1,8),true,(711649/1000000)⟩⟩, ⟨.polynomial 3,[4, 95, 77],⟨areaIndex (3,5,8),true,(423443/1000000)⟩⟩,
    ⟨.polynomial 4,[4, 96, 76],⟨areaIndex (3,1,8),true,(423443/1000000)⟩⟩, ⟨.polynomial 48,[8, 83, 76],⟨areaIndex (4,6,8),true,(305779/1000000)⟩⟩,
    ⟨.polynomial 49,[5, 77, 76],⟨areaIndex (6,7,8),true,(341/1000)⟩⟩, ⟨.polynomial 5,[43, 111, 116, 113, 70],⟨areaIndex (2,4,6),true,(6047/40000)⟩⟩,
    ⟨.polynomial 50,[127, 107, 17, 120, 74],⟨areaIndex (0,3,8),true,(553/4000)⟩⟩, ⟨.polynomial 51,[126, 4, 0, 106, 77],⟨areaIndex (3,6,8),true,(103609/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(103609/1000000)⟩, ⟨areaIndex (0,3,8),true,(553/4000)⟩, ⟨areaIndex (2,4,6),true,(6047/40000)⟩,
    ⟨areaIndex (6,7,8),true,(341/1000)⟩, ⟨areaIndex (4,6,8),true,(305779/1000000)⟩, ⟨areaIndex (3,1,8),true,(423443/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(423443/1000000)⟩, ⟨areaIndex (2,1,8),true,(711649/1000000)⟩, ⟨areaIndex (2,6,8),false,(395583/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(31/200)⟩, ⟨areaIndex (3,1,9),true,(237443/1000000)⟩, ⟨areaIndex (3,5,9),true,(237443/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 7,[124, 109, 122, 17, 67],⟨areaIndex (2,3,4),true,(93743/500000)⟩⟩, ⟨.polynomial 52,[125, 7, 123, 46, 68],⟨areaIndex (2,3,5),true,(105149/500000)⟩⟩,
    ⟨.polynomial 8,[126, 29, 124, 44, 69],⟨areaIndex (2,3,7),true,(7693/50000)⟩⟩, ⟨.polynomial 53,[33, 98, 128, 122, 80],⟨areaIndex (2,4,7),true,(116683/1000000)⟩⟩,
    ⟨.polynomial 10,[3, 8, 6, 113, 78],⟨areaIndex (3,4,6),true,(19129/125000)⟩⟩, ⟨.polynomial 11,[4, 93, 46, 113, 74],⟨areaIndex (2,4,9),true,(151697/1000000)⟩⟩,
    ⟨.polynomial 12,[125, 22, 0, 107, 42],⟨areaIndex (2,4,5),true,(190447/500000)⟩⟩, ⟨.polynomial 54,[2, 95, 115, 11, 76],⟨areaIndex (4,6,9),true,(128421/1000000)⟩⟩,
    ⟨.polynomial 55,[6, 30, 124, 14, 80],⟨areaIndex (3,5,6),true,(29369/200000)⟩⟩, ⟨.polynomial 56,[109, 95, 108, 31, 35],⟨areaIndex (5,6,7),true,(112479/1000000)⟩⟩,
    ⟨.polynomial 57,[134, 54, 39, 15, 81],⟨areaIndex (3,5,1),true,(88329/500000)⟩⟩, ⟨.polynomial 14,[40, 36, 18, 112, 86],⟨areaIndex (5,1,8),true,(39593/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(39593/250000)⟩, ⟨areaIndex (3,5,1),true,(88329/500000)⟩, ⟨areaIndex (5,6,7),true,(112479/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(29369/200000)⟩, ⟨areaIndex (4,6,9),true,(128421/1000000)⟩, ⟨areaIndex (2,4,5),true,(190447/500000)⟩,
    ⟨areaIndex (2,4,9),true,(151697/1000000)⟩, ⟨areaIndex (3,4,6),true,(19129/125000)⟩, ⟨areaIndex (2,4,7),true,(116683/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(7693/50000)⟩, ⟨areaIndex (2,3,5),true,(105149/500000)⟩, ⟨areaIndex (2,3,4),true,(93743/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 58,[135, 15, 123, 12, 20],⟨areaIndex (3,6,7),true,(4181/40000)⟩⟩, ⟨.polynomial 59,[129, 34, 127, 35, 71],⟨areaIndex (2,6,8),true,(4743/25000)⟩⟩,
    ⟨.polynomial 59,[130, 35, 128, 36, 22],⟨areaIndex (5,1,6),true,(206227/1000000)⟩⟩, ⟨.polynomial 60,[129, 18, 126, 36, 23],⟨areaIndex (1,6,7),true,(183281/1000000)⟩⟩,
    ⟨.polynomial 61,[138, 38, 2, 22, 88],⟨areaIndex (3,6,8),true,(135139/1000000)⟩⟩, ⟨.polynomial 20,[24, 98, 3, 99, 45],⟨areaIndex (2,8,9),true,(7623/62500)⟩⟩,
    ⟨.polynomial 62,[23, 104, 45, 6, 86],⟨areaIndex (1,7,8),true,(148789/1000000)⟩⟩, ⟨.polynomial 63,[140, 34, 33, 127, 73],⟨areaIndex (2,4,9),true,(43349/250000)⟩⟩,
    ⟨.polynomial 64,[0, 104, 2, 36, 76],⟨areaIndex (2,5,9),true,(362709/1000000)⟩⟩, ⟨.polynomial 65,[1, 101, 3, 110, 77],⟨areaIndex (2,7,9),true,(187807/1000000)⟩⟩,
    ⟨.polynomial 21,[130, 106, 124, 38, 78],⟨areaIndex (3,5,9),true,(25163/100000)⟩⟩, ⟨.polynomial 22,[131, 105, 125, 38, 79],⟨areaIndex (3,1,9),true,(25163/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(25163/100000)⟩, ⟨areaIndex (3,5,9),true,(25163/100000)⟩, ⟨areaIndex (2,7,9),true,(187807/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(362709/1000000)⟩, ⟨areaIndex (2,4,9),true,(43349/250000)⟩, ⟨areaIndex (1,7,8),true,(148789/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(7623/62500)⟩, ⟨areaIndex (3,6,8),true,(135139/1000000)⟩, ⟨areaIndex (1,6,7),true,(183281/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(206227/1000000)⟩, ⟨areaIndex (2,6,8),true,(4743/25000)⟩, ⟨areaIndex (3,6,7),true,(4181/40000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 26,[40, 105, 16, 108, 80],⟨areaIndex (5,6,9),true,(34269/125000)⟩⟩, ⟨.polynomial 27,[40, 106, 17, 107, 81],⟨areaIndex (1,6,9),true,(34269/125000)⟩⟩,
    ⟨.polynomial 28,[154, 152, 28],⟨areaIndex (0,2,4),true,(13487/40000)⟩⟩, ⟨.polynomial 66,[102, 56, 93],⟨areaIndex (2,4,5),false,(883427/1000000)⟩⟩,
    ⟨.polynomial 29,[144, 142, 13],⟨areaIndex (2,5,1),true,(392227/1000000)⟩⟩, ⟨.polynomial 67,[8, 11, 113],⟨areaIndex (2,5,8),true,(577677/1000000)⟩⟩,
    ⟨.polynomial 68,[144, 141, 14],⟨areaIndex (2,1,7),true,(369281/1000000)⟩⟩, ⟨.polynomial 30,[145, 17, 52],⟨areaIndex (2,1,8),true,(360661/500000)⟩⟩,
    ⟨.polynomial 30,[146, 103, 18],⟨areaIndex (1,6,8),false,(128893/200000)⟩⟩, ⟨.polynomial 69,[11, 15, 113],⟨areaIndex (2,7,8),true,(16111/40000)⟩⟩,
    ⟨.polynomial 70,[11, 136, 118],⟨areaIndex (3,5,8),true,(43763/100000)⟩⟩, ⟨.polynomial 71,[11, 137, 117],⟨areaIndex (3,1,8),true,(43763/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(43763/100000)⟩, ⟨areaIndex (3,5,8),true,(43763/100000)⟩, ⟨areaIndex (2,7,8),true,(16111/40000)⟩,
    ⟨areaIndex (1,6,8),false,(128893/200000)⟩, ⟨areaIndex (2,1,8),true,(360661/500000)⟩, ⟨areaIndex (2,1,7),true,(369281/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(577677/1000000)⟩, ⟨areaIndex (2,5,1),true,(392227/1000000)⟩, ⟨areaIndex (2,4,5),false,(883427/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(13487/40000)⟩, ⟨areaIndex (1,6,9),true,(34269/125000)⟩, ⟨areaIndex (5,6,9),true,(34269/125000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 72,[102, 134, 60],⟨areaIndex (5,1,8),false,(274031/500000)⟩⟩, ⟨.polynomial 73,[136, 129, 27],⟨areaIndex (4,5,6),true,(298479/1000000)⟩⟩,
    ⟨.polynomial 33,[133, 128, 19],⟨areaIndex (4,1,8),true,(334789/1000000)⟩⟩, ⟨.polynomial 35,[31, 127, 120],⟨areaIndex (4,6,8),true,(314421/1000000)⟩⟩,
    ⟨.polynomial 36,[15, 124, 121],⟨areaIndex (5,6,8),true,(57519/125000)⟩⟩, ⟨.polynomial 37,[15, 123, 122],⟨areaIndex (1,6,8),true,(57519/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[166, 161, 10, 105, 104, 103, 102],⟨areaIndex (2,1,9),true,(102563/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[40, 39, 9, 106, 105, 104, 103],⟨areaIndex (2,7,9),true,(204847/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[31, 136, 47, 107, 106, 105, 104],⟨areaIndex (6,7,9),true,(163779/1000000)⟩⟩, ⟨.polynomial 46,[159, 31, 3],⟨areaIndex (2,1,8),true,(92859/125000)⟩⟩,
    ⟨.polynomial 46,[117, 160, 4],⟨areaIndex (2,6,8),false,(374033/1000000)⟩⟩, ⟨.polynomial 74,[3, 29, 127],⟨areaIndex (2,7,8),true,(83963/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(83963/200000)⟩, ⟨areaIndex (2,6,8),false,(374033/1000000)⟩, ⟨areaIndex (2,1,8),true,(92859/125000)⟩,
    ⟨areaIndex (6,7,9),true,(163779/1000000)⟩, ⟨areaIndex (2,7,9),true,(204847/1000000)⟩, ⟨areaIndex (2,1,9),true,(102563/200000)⟩,
    ⟨areaIndex (1,6,8),true,(57519/125000)⟩, ⟨areaIndex (5,6,8),true,(57519/125000)⟩, ⟨areaIndex (4,6,8),true,(314421/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(334789/1000000)⟩, ⟨areaIndex (4,5,6),true,(298479/1000000)⟩, ⟨areaIndex (5,1,8),false,(274031/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 49,[3, 129, 128],⟨areaIndex (6,7,8),true,(349779/1000000)⟩⟩, ⟨.polynomial 75,[173, 1, 171, 18, 120],⟨areaIndex (2,3,7),true,(163367/1000000)⟩⟩,
    ⟨.polynomial 5,[43, 164, 169, 166, 123],⟨areaIndex (2,4,6),true,(162281/1000000)⟩⟩, ⟨.polynomial 6,[167, 5, 21, 165, 124],⟨areaIndex (2,6,8),true,(24921/125000)⟩⟩,
    ⟨.polynomial 52,[176, 17, 174, 41, 119],⟨areaIndex (2,3,5),true,(111821/500000)⟩⟩, ⟨.polynomial 76,[71, 36, 162, 44, 121],⟨areaIndex (3,4,6),true,(41039/250000)⟩⟩,
    ⟨.polynomial 53,[27, 149, 179, 173, 131],⟨areaIndex (2,4,7),true,(117169/1000000)⟩⟩, ⟨.polynomial 12,[174, 71, 35, 156, 91],⟨areaIndex (2,4,5),true,(192161/500000)⟩⟩,
    ⟨.polynomial 54,[2, 144, 164, 16, 125],⟨areaIndex (4,6,9),true,(66977/500000)⟩⟩, ⟨.polynomial 55,[4, 16, 173, 22, 129],⟨areaIndex (3,5,6),true,(5007/31250)⟩⟩,
    ⟨.polynomial 77,[29, 156, 28, 159, 30],⟨areaIndex (5,1,8),true,(46171/250000)⟩⟩, ⟨.polynomial 78,[30, 75, 38, 160, 31],⟨areaIndex (5,1,9),true,(86297/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(86297/500000)⟩, ⟨areaIndex (5,1,8),true,(46171/250000)⟩, ⟨areaIndex (3,5,6),true,(5007/31250)⟩,
    ⟨areaIndex (4,6,9),true,(66977/500000)⟩, ⟨areaIndex (2,4,5),true,(192161/500000)⟩, ⟨areaIndex (2,4,7),true,(117169/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(41039/250000)⟩, ⟨areaIndex (2,3,5),true,(111821/500000)⟩, ⟨areaIndex (2,6,8),true,(24921/125000)⟩,
    ⟨areaIndex (2,4,6),true,(162281/1000000)⟩, ⟨areaIndex (2,3,7),true,(163367/1000000)⟩, ⟨areaIndex (6,7,8),true,(349779/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 56,[22, 146, 159, 19, 86],⟨areaIndex (5,6,7),true,(11891/100000)⟩⟩, ⟨.polynomial 57,[185, 2, 32, 25, 132],⟨areaIndex (3,5,1),true,(3761/15625)⟩⟩,
    ⟨.polynomial 14,[33, 23, 16, 163, 137],⟨areaIndex (5,1,8),true,(202351/1000000)⟩⟩, ⟨.polynomial 59,[179, 21, 177, 22, 16],⟨areaIndex (5,1,6),true,(9153/40000)⟩⟩,
    ⟨.polynomial 60,[178, 15, 175, 22, 17],⟨areaIndex (1,6,7),true,(100691/500000)⟩⟩, ⟨.polynomial 20,[19, 146, 13, 147, 32],⟨areaIndex (2,8,9),true,(13597/100000)⟩⟩,
    ⟨.polynomial 62,[30, 152, 93, 3, 134],⟨areaIndex (1,7,8),true,(21721/125000)⟩⟩, ⟨.polynomial 79,[32, 149, 169, 4, 134],⟨areaIndex (5,8,9),true,(96087/1000000)⟩⟩,
    ⟨.polynomial 80,[29, 149, 28, 150, 35],⟨areaIndex (4,8,9),true,(23421/250000)⟩⟩, ⟨.polynomial 63,[190, 84, 26, 177, 123],⟨areaIndex (2,4,9),true,(34999/200000)⟩⟩,
    ⟨.polynomial 64,[0, 2, 4, 86, 126],⟨areaIndex (2,5,9),true,(198201/500000)⟩⟩, ⟨.polynomial 21,[179, 3, 173, 87, 127],⟨areaIndex (3,5,9),true,(253593/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(253593/1000000)⟩, ⟨areaIndex (2,5,9),true,(198201/500000)⟩, ⟨areaIndex (2,4,9),true,(34999/200000)⟩,
    ⟨areaIndex (4,8,9),true,(23421/250000)⟩, ⟨areaIndex (5,8,9),true,(96087/1000000)⟩, ⟨areaIndex (1,7,8),true,(21721/125000)⟩,
    ⟨areaIndex (2,8,9),true,(13597/100000)⟩, ⟨areaIndex (1,6,7),true,(100691/500000)⟩, ⟨areaIndex (5,1,6),true,(9153/40000)⟩,
    ⟨areaIndex (5,1,8),true,(202351/1000000)⟩, ⟨areaIndex (3,5,1),true,(3761/15625)⟩, ⟨areaIndex (5,6,7),true,(11891/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 21,[127, 128, 180, 4, 174],⟨areaIndex (4,5,9),false,(268489/500000)⟩⟩, ⟨.polynomial 26,[89, 154, 16, 5, 129],⟨areaIndex (5,6,9),true,(140249/500000)⟩⟩,
    ⟨.polynomial 27,[89, 155, 17, 156, 130],⟨areaIndex (1,6,9),true,(277671/1000000)⟩⟩, ⟨.polynomial 81,[15, 155, 160, 157, 87],⟨areaIndex (1,7,9),true,(129033/1000000)⟩⟩,
    ⟨.polynomial 28,[204, 202, 25],⟨areaIndex (0,2,4),true,(348281/1000000)⟩⟩, ⟨.polynomial 66,[152, 48, 143],⟨areaIndex (2,4,5),false,(783291/1000000)⟩⟩,
    ⟨.polynomial 29,[194, 192, 14],⟨areaIndex (2,5,1),true,(16593/40000)⟩⟩, ⟨.polynomial 67,[8, 13, 11],⟨areaIndex (2,5,8),true,(628459/1000000)⟩⟩,
    ⟨.polynomial 67,[152, 14, 12],⟨areaIndex (2,5,9),false,(664243/1000000)⟩⟩, ⟨.polynomial 68,[195, 192, 16],⟨areaIndex (2,1,7),true,(193691/500000)⟩⟩,
    ⟨.polynomial 30,[196, 30, 40],⟨areaIndex (2,1,8),true,(18813/25000)⟩⟩, ⟨.polynomial 30,[197, 154, 31],⟨areaIndex (1,6,8),false,(634817/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(634817/1000000)⟩, ⟨areaIndex (2,1,8),true,(18813/25000)⟩, ⟨areaIndex (2,1,7),true,(193691/500000)⟩,
    ⟨areaIndex (2,5,9),false,(664243/1000000)⟩, ⟨areaIndex (2,5,8),true,(628459/1000000)⟩, ⟨areaIndex (2,5,1),true,(16593/40000)⟩,
    ⟨areaIndex (2,4,5),false,(783291/1000000)⟩, ⟨areaIndex (0,2,4),true,(348281/1000000)⟩, ⟨areaIndex (1,7,9),true,(129033/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(277671/1000000)⟩, ⟨areaIndex (5,6,9),true,(140249/500000)⟩, ⟨areaIndex (4,5,9),false,(268489/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 69,[40, 18, 164],⟨areaIndex (2,7,8),true,(433817/1000000)⟩⟩, ⟨.polynomial 82,[193, 187, 16],⟨areaIndex (3,4,8),true,(69921/250000)⟩⟩,
    ⟨.polynomial 70,[14, 188, 18],⟨areaIndex (3,5,8),true,(11067/25000)⟩⟩, ⟨.polynomial 70,[155, 189, 19],⟨areaIndex (3,5,9),false,(399447/1000000)⟩⟩,
    ⟨.polynomial 73,[187, 180, 27],⟨areaIndex (4,5,6),true,(30491/100000)⟩⟩, ⟨.polynomial 32,[16, 145, 21],⟨areaIndex (4,5,8),false,(36697/62500)⟩⟩,
    ⟨.polynomial 33,[185, 180, 23],⟨areaIndex (4,1,8),true,(44971/125000)⟩⟩, ⟨.polynomial 83,[186, 180, 15],⟨areaIndex (4,1,9),true,(315033/1000000)⟩⟩,
    ⟨.polynomial 35,[35, 23, 173],⟨areaIndex (4,6,8),true,(160319/500000)⟩⟩, ⟨.polynomial 36,[19, 25, 174],⟨areaIndex (5,6,8),true,(93917/200000)⟩⟩,
    ⟨.polynomial 37,[19, 176, 175],⟨areaIndex (1,6,8),true,(463671/1000000)⟩⟩, ⟨.polynomial 37,[11, 177, 176],⟨areaIndex (1,6,9),false,(448817/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(448817/1000000)⟩, ⟨areaIndex (1,6,8),true,(463671/1000000)⟩, ⟨areaIndex (5,6,8),true,(93917/200000)⟩,
    ⟨areaIndex (4,6,8),true,(160319/500000)⟩, ⟨areaIndex (4,1,9),true,(315033/1000000)⟩, ⟨areaIndex (4,1,8),true,(44971/125000)⟩,
    ⟨areaIndex (4,5,8),false,(36697/62500)⟩, ⟨areaIndex (4,5,6),true,(30491/100000)⟩, ⟨areaIndex (3,5,9),false,(399447/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(11067/25000)⟩, ⟨areaIndex (3,4,8),true,(69921/250000)⟩, ⟨areaIndex (2,7,8),true,(433817/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 84,[10],⟨areaIndex (4,5,8),true,(69921/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[221, 216, 14, 160, 159, 158, 157],⟨areaIndex (2,1,9),true,(521323/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[221, 47, 46, 161, 160, 159, 158],⟨areaIndex (2,6,9),true,(17613/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[49, 44, 14, 162, 161, 160, 159],⟨areaIndex (2,7,9),true,(216127/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[42, 11, 6, 163, 162, 161, 160],⟨areaIndex (5,6,9),true,(56811/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[169, 4, 164, 163, 162, 161],⟨areaIndex (5,8,9),false,(95619/500000)⟩⟩,
    ⟨.polynomial 46,[216, 50, 7],⟨areaIndex (2,1,8),true,(756039/1000000)⟩⟩, ⟨.polynomial 46,[174, 217, 8],⟨areaIndex (2,6,8),false,(185257/500000)⟩⟩,
    ⟨.polynomial 74,[4, 38, 184],⟨areaIndex (2,7,8),true,(445097/1000000)⟩⟩, ⟨.polynomial 85,[4, 37, 186],⟨areaIndex (5,6,8),true,(236571/500000)⟩⟩,
    ⟨.polynomial 75,[230, 1, 228, 24, 177],⟨areaIndex (2,3,7),true,(17279/100000)⟩⟩, ⟨.polynomial 86,[231, 41, 229, 9, 178],⟨areaIndex (2,3,9),true,(18641/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(18641/200000)⟩, ⟨areaIndex (2,3,7),true,(17279/100000)⟩, ⟨areaIndex (5,6,8),true,(236571/500000)⟩,
    ⟨areaIndex (2,7,8),true,(445097/1000000)⟩, ⟨areaIndex (2,6,8),false,(185257/500000)⟩, ⟨areaIndex (2,1,8),true,(756039/1000000)⟩,
    ⟨areaIndex (5,8,9),false,(95619/500000)⟩, ⟨areaIndex (5,6,9),true,(56811/200000)⟩, ⟨areaIndex (2,7,9),true,(216127/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(17613/125000)⟩, ⟨areaIndex (2,1,9),true,(521323/1000000)⟩, ⟨areaIndex (4,5,8),true,(69921/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 5,[52, 222, 227, 224, 181],⟨areaIndex (2,4,6),true,(81399/500000)⟩⟩, ⟨.polynomial 6,[225, 6, 29, 223, 182],⟨areaIndex (2,6,8),true,(209023/1000000)⟩⟩,
    ⟨.polynomial 52,[234, 23, 232, 48, 177],⟨areaIndex (2,3,5),true,(58883/250000)⟩⟩, ⟨.polynomial 53,[34, 206, 236, 230, 188],⟨areaIndex (2,4,7),true,(118431/1000000)⟩⟩,
    ⟨.polynomial 55,[1, 6, 228, 25, 184],⟨areaIndex (3,5,6),true,(34053/200000)⟩⟩, ⟨.polynomial 77,[34, 16, 33, 214, 35],⟨areaIndex (5,1,8),true,(44547/200000)⟩⟩,
    ⟨.polynomial 78,[35, 130, 43, 215, 36],⟨areaIndex (5,1,9),true,(207393/1000000)⟩⟩, ⟨.polynomial 87,[36, 201, 35, 202, 78],⟨areaIndex (2,5,7),true,(177033/1000000)⟩⟩,
    ⟨.polynomial 56,[27, 202, 215, 10, 26],⟨areaIndex (5,6,7),true,(30809/250000)⟩⟩, ⟨.polynomial 57,[241, 3, 38, 81, 188],⟨areaIndex (3,5,1),true,(13141/50000)⟩⟩,
    ⟨.polynomial 59,[234, 23, 232, 12, 14],⟨areaIndex (5,1,6),true,(117571/500000)⟩⟩, ⟨.polynomial 61,[241, 13, 9, 32, 191],⟨areaIndex (3,6,8),true,(152329/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(152329/1000000)⟩, ⟨areaIndex (5,1,6),true,(117571/500000)⟩, ⟨areaIndex (3,5,1),true,(13141/50000)⟩,
    ⟨areaIndex (5,6,7),true,(30809/250000)⟩, ⟨areaIndex (2,5,7),true,(177033/1000000)⟩, ⟨areaIndex (5,1,9),true,(207393/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(44547/200000)⟩, ⟨areaIndex (3,5,6),true,(34053/200000)⟩, ⟨areaIndex (2,4,7),true,(118431/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(58883/250000)⟩, ⟨areaIndex (2,6,8),true,(209023/1000000)⟩, ⟨areaIndex (2,4,6),true,(81399/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 19,[17, 206, 15, 6, 192],⟨areaIndex (1,7,8),true,(37811/200000)⟩⟩, ⟨.polynomial 20,[18, 202, 11, 203, 37],⟨areaIndex (2,8,9),true,(7069/50000)⟩⟩,
    ⟨.polynomial 80,[31, 203, 29, 204, 38],⟨areaIndex (4,8,9),true,(49839/500000)⟩⟩, ⟨.polynomial 88,[9, 204, 17, 205, 39],⟨areaIndex (5,8,9),true,(20389/200000)⟩⟩,
    ⟨.polynomial 63,[16, 32, 26, 232, 178],⟨areaIndex (2,4,9),true,(22451/125000)⟩⟩, ⟨.polynomial 89,[0, 24, 26, 141, 44],⟨areaIndex (4,6,9),true,(70513/500000)⟩⟩,
    ⟨.polynomial 64,[1, 2, 4, 142, 182],⟨areaIndex (2,5,9),true,(13057/31250)⟩⟩, ⟨.polynomial 21,[235, 3, 229, 143, 183],⟨areaIndex (3,5,9),true,(128659/500000)⟩⟩,
    ⟨.polynomial 21,[40, 184, 236, 4, 230],⟨areaIndex (4,5,9),false,(105253/200000)⟩⟩, ⟨.polynomial 26,[145, 210, 3, 5, 185],⟨areaIndex (5,6,9),true,(36349/125000)⟩⟩,
    ⟨.polynomial 27,[38, 211, 4, 212, 186],⟨areaIndex (1,6,9),true,(4531/15625)⟩⟩, ⟨.polynomial 90,[16, 212, 1, 213, 35],⟨areaIndex (5,8,9),true,(103229/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(103229/1000000)⟩, ⟨areaIndex (1,6,9),true,(4531/15625)⟩, ⟨areaIndex (5,6,9),true,(36349/125000)⟩,
    ⟨areaIndex (4,5,9),false,(105253/200000)⟩, ⟨areaIndex (3,5,9),true,(128659/500000)⟩, ⟨areaIndex (2,5,9),true,(13057/31250)⟩,
    ⟨areaIndex (4,6,9),true,(70513/500000)⟩, ⟨areaIndex (2,4,9),true,(22451/125000)⟩, ⟨areaIndex (5,8,9),true,(20389/200000)⟩,
    ⟨areaIndex (4,8,9),true,(49839/500000)⟩, ⟨areaIndex (2,8,9),true,(7069/50000)⟩, ⟨areaIndex (1,7,8),true,(37811/200000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 81,[17, 212, 217, 214, 30],⟨areaIndex (1,7,9),true,(73041/500000)⟩⟩, ⟨.polynomial 28,[261, 259, 24],⟨areaIndex (0,2,4),true,(174399/500000)⟩⟩,
    ⟨.polynomial 66,[209, 55, 200],⟨areaIndex (2,4,5),false,(760693/1000000)⟩⟩, ⟨.polynomial 91,[23, 19, 234],⟨areaIndex (2,4,5),true,(24279/62500)⟩⟩,
    ⟨.polynomial 91,[1, 24, 235],⟨areaIndex (2,5,7),false,(274631/500000)⟩⟩, ⟨.polynomial 29,[253, 251, 18],⟨areaIndex (2,5,1),true,(210571/500000)⟩⟩,
    ⟨.polynomial 67,[11, 16, 6],⟨areaIndex (2,5,8),true,(662433/1000000)⟩⟩, ⟨.polynomial 30,[253, 210, 29],⟨areaIndex (1,6,8),false,(312581/500000)⟩⟩,
    ⟨.polynomial 69,[40, 18, 220],⟨areaIndex (2,7,8),true,(450507/1000000)⟩⟩, ⟨.polynomial 82,[249, 243, 18],⟨areaIndex (3,4,8),true,(142839/500000)⟩⟩,
    ⟨.polynomial 82,[211, 250, 19],⟨areaIndex (3,8,9),false,(139583/1000000)⟩⟩, ⟨.polynomial 70,[15, 245, 11],⟨areaIndex (3,5,8),true,(453547/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(453547/1000000)⟩, ⟨areaIndex (3,8,9),false,(139583/1000000)⟩, ⟨areaIndex (3,4,8),true,(142839/500000)⟩,
    ⟨areaIndex (2,7,8),true,(450507/1000000)⟩, ⟨areaIndex (1,6,8),false,(312581/500000)⟩, ⟨areaIndex (2,5,8),true,(662433/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(210571/500000)⟩, ⟨areaIndex (2,5,7),false,(274631/500000)⟩, ⟨areaIndex (2,4,5),true,(24279/62500)⟩,
    ⟨areaIndex (2,4,5),false,(760693/1000000)⟩, ⟨areaIndex (0,2,4),true,(174399/500000)⟩, ⟨areaIndex (1,7,9),true,(73041/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 70,[212, 246, 12],⟨areaIndex (3,5,9),false,(78461/200000)⟩⟩, ⟨.polynomial 92,[25, 2, 226],⟨areaIndex (3,6,9),true,(52873/500000)⟩⟩,
    ⟨.polynomial 73,[245, 238, 29],⟨areaIndex (4,5,6),true,(77309/250000)⟩⟩, ⟨.polynomial 32,[18, 203, 15],⟨areaIndex (4,5,8),false,(569297/1000000)⟩⟩,
    ⟨.polynomial 33,[243, 238, 27],⟨areaIndex (4,1,8),true,(75011/200000)⟩⟩, ⟨.polynomial 83,[244, 238, 16],⟨areaIndex (4,1,9),true,(166041/500000)⟩⟩,
    ⟨.polynomial 35,[24, 27, 231],⟨areaIndex (4,6,8),true,(41713/125000)⟩⟩, ⟨.polynomial 36,[21, 19, 232],⟨areaIndex (5,6,8),true,(487021/1000000)⟩⟩,
    ⟨.polynomial 37,[21, 234, 233],⟨areaIndex (1,6,8),true,(29749/62500)⟩⟩, ⟨.polynomial 37,[13, 235, 234],⟨areaIndex (1,6,9),false,(219581/500000)⟩⟩,
    ⟨.polynomial 84,[12],⟨areaIndex (4,5,8),true,(142839/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[278, 46, 45, 218, 217, 216, 215],⟨areaIndex (2,6,9),true,(71839/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(71839/500000)⟩, ⟨areaIndex (4,5,8),true,(142839/500000)⟩, ⟨areaIndex (1,6,9),false,(219581/500000)⟩,
    ⟨areaIndex (1,6,8),true,(29749/62500)⟩, ⟨areaIndex (5,6,8),true,(487021/1000000)⟩, ⟨areaIndex (4,6,8),true,(41713/125000)⟩,
    ⟨areaIndex (4,1,9),true,(166041/500000)⟩, ⟨areaIndex (4,1,8),true,(75011/200000)⟩, ⟨areaIndex (4,5,8),false,(569297/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(77309/250000)⟩, ⟨areaIndex (3,6,9),true,(52873/500000)⟩, ⟨areaIndex (3,5,9),false,(78461/200000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[49, 44, 15, 219, 218, 217, 216],⟨areaIndex (2,7,9),true,(111911/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[44, 10, 5, 220, 219, 218, 217],⟨areaIndex (5,6,9),true,(147277/500000)⟩⟩,
    ⟨.polynomial 46,[272, 48, 5],⟨areaIndex (2,1,8),true,(778007/1000000)⟩⟩, ⟨.polynomial 46,[230, 273, 6],⟨areaIndex (2,6,8),false,(358201/1000000)⟩⟩,
    ⟨.polynomial 93,[274, 4, 29],⟨areaIndex (2,1,9),true,(263331/500000)⟩⟩, ⟨.polynomial 74,[4, 39, 241],⟨areaIndex (2,7,8),true,(229101/500000)⟩⟩,
    ⟨.polynomial 85,[4, 30, 243],⟨areaIndex (5,6,8),true,(490783/1000000)⟩⟩, ⟨.polynomial 86,[287, 41, 285, 2, 234],⟨areaIndex (2,3,9),true,(11921/125000)⟩⟩,
    ⟨.polynomial 5,[28, 278, 283, 280, 237],⟨areaIndex (2,4,6),true,(163423/1000000)⟩⟩, ⟨.polynomial 6,[281, 6, 26, 279, 238],⟨areaIndex (2,6,8),true,(217469/1000000)⟩⟩,
    ⟨.polynomial 52,[290, 22, 288, 48, 233],⟨areaIndex (2,3,5),true,(243747/1000000)⟩⟩, ⟨.polynomial 53,[33, 262, 292, 286, 244],⟨areaIndex (2,4,7),true,(11849/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(11849/100000)⟩, ⟨areaIndex (2,3,5),true,(243747/1000000)⟩, ⟨areaIndex (2,6,8),true,(217469/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(163423/1000000)⟩, ⟨areaIndex (2,3,9),true,(11921/125000)⟩, ⟨areaIndex (5,6,8),true,(490783/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(229101/500000)⟩, ⟨areaIndex (2,1,9),true,(263331/500000)⟩, ⟨areaIndex (2,6,8),false,(358201/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(778007/1000000)⟩, ⟨areaIndex (5,6,9),true,(147277/500000)⟩, ⟨areaIndex (2,7,9),true,(111911/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 55,[1, 5, 284, 24, 240],⟨areaIndex (3,5,6),true,(180527/1000000)⟩⟩, ⟨.polynomial 77,[31, 14, 30, 270, 34],⟨areaIndex (5,1,8),true,(119573/500000)⟩⟩,
    ⟨.polynomial 78,[32, 186, 43, 271, 35],⟨areaIndex (5,1,9),true,(218687/1000000)⟩⟩, ⟨.polynomial 56,[24, 257, 270, 8, 23],⟨areaIndex (5,6,7),true,(13069/100000)⟩⟩,
    ⟨.polynomial 59,[288, 19, 286, 9, 12],⟨areaIndex (5,1,6),true,(125501/500000)⟩⟩, ⟨.polynomial 94,[5, 259, 11, 272, 36],⟨areaIndex (4,7,8),true,(24411/250000)⟩⟩,
    ⟨.polynomial 61,[296, 11, 8, 30, 246],⟨areaIndex (3,6,8),true,(160967/1000000)⟩⟩, ⟨.polynomial 19,[16, 261, 13, 5, 247],⟨areaIndex (1,7,8),true,(10149/50000)⟩⟩,
    ⟨.polynomial 20,[17, 257, 10, 258, 36],⟨areaIndex (2,8,9),true,(18511/125000)⟩⟩, ⟨.polynomial 80,[28, 258, 26, 259, 37],⟨areaIndex (4,8,9),true,(26359/250000)⟩⟩,
    ⟨.polynomial 88,[8, 259, 15, 260, 38],⟨areaIndex (5,8,9),true,(21717/200000)⟩⟩, ⟨.polynomial 63,[15, 29, 18, 287, 233],⟨areaIndex (2,4,9),true,(186077/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(186077/1000000)⟩, ⟨areaIndex (5,8,9),true,(21717/200000)⟩, ⟨areaIndex (4,8,9),true,(26359/250000)⟩,
    ⟨areaIndex (2,8,9),true,(18511/125000)⟩, ⟨areaIndex (1,7,8),true,(10149/50000)⟩, ⟨areaIndex (3,6,8),true,(160967/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(24411/250000)⟩, ⟨areaIndex (5,1,6),true,(125501/500000)⟩, ⟨areaIndex (5,6,7),true,(13069/100000)⟩,
    ⟨areaIndex (5,1,9),true,(218687/1000000)⟩, ⟨areaIndex (5,1,8),true,(119573/500000)⟩, ⟨areaIndex (3,5,6),true,(180527/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 64,[0, 1, 3, 196, 236],⟨areaIndex (2,5,9),true,(88933/200000)⟩⟩, ⟨.polynomial 95,[289, 23, 35, 197, 36],⟨areaIndex (4,6,9),true,(15143/100000)⟩⟩,
    ⟨.polynomial 21,[290, 3, 284, 198, 238],⟨areaIndex (3,5,9),true,(13077/50000)⟩⟩, ⟨.polynomial 22,[291, 265, 285, 33, 239],⟨areaIndex (3,1,9),true,(16893/62500)⟩⟩,
    ⟨.polynomial 26,[200, 265, 2, 5, 240],⟨areaIndex (5,6,9),true,(152459/500000)⟩⟩, ⟨.polynomial 27,[35, 266, 3, 267, 241],⟨areaIndex (1,6,9),true,(3843/12500)⟩⟩,
    ⟨.polynomial 90,[15, 267, 1, 268, 32],⟨areaIndex (5,8,9),true,(55441/500000)⟩⟩, ⟨.polynomial 96,[309, 10, 44],⟨areaIndex (2,3,9),true,(20301/200000)⟩⟩,
    ⟨.polynomial 66,[263, 50, 254],⟨areaIndex (2,4,5),false,(94297/125000)⟩⟩, ⟨.polynomial 29,[305, 303, 16],⟨areaIndex (2,5,1),true,(218501/500000)⟩⟩,
    ⟨.polynomial 67,[9, 13, 3],⟨areaIndex (2,5,8),true,(140727/200000)⟩⟩, ⟨.polynomial 30,[305, 262, 25],⟨areaIndex (1,6,8),false,(154179/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(154179/250000)⟩, ⟨areaIndex (2,5,8),true,(140727/200000)⟩, ⟨areaIndex (2,5,1),true,(218501/500000)⟩,
    ⟨areaIndex (2,4,5),false,(94297/125000)⟩, ⟨areaIndex (2,3,9),true,(20301/200000)⟩, ⟨areaIndex (5,8,9),true,(55441/500000)⟩,
    ⟨areaIndex (1,6,9),true,(3843/12500)⟩, ⟨areaIndex (5,6,9),true,(152459/500000)⟩, ⟨areaIndex (3,1,9),true,(16893/62500)⟩,
    ⟨areaIndex (3,5,9),true,(13077/50000)⟩, ⟨areaIndex (4,6,9),true,(15143/100000)⟩, ⟨areaIndex (2,5,9),true,(88933/200000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 97,[263, 15, 274],⟨areaIndex (2,1,9),false,(686097/1000000)⟩⟩, ⟨.polynomial 82,[301, 295, 15],⟨areaIndex (3,4,8),true,(72859/250000)⟩⟩,
    ⟨.polynomial 82,[263, 302, 16],⟨areaIndex (3,8,9),false,(5353/40000)⟩⟩, ⟨.polynomial 70,[12, 297, 8],⟨areaIndex (3,5,8),true,(232711/500000)⟩⟩,
    ⟨.polynomial 70,[264, 298, 9],⟨areaIndex (3,5,9),false,(96163/250000)⟩⟩, ⟨.polynomial 71,[13, 299, 279],⟨areaIndex (3,1,8),true,(14259/31250)⟩⟩,
    ⟨.polynomial 92,[23, 3, 279],⟨areaIndex (3,6,9),true,(60071/500000)⟩⟩, ⟨.polynomial 73,[298, 291, 27],⟨areaIndex (4,5,6),true,(31669/100000)⟩⟩,
    ⟨.polynomial 33,[295, 26, 24],⟨areaIndex (4,1,8),true,(49203/125000)⟩⟩, ⟨.polynomial 34,[0, 257, 283],⟨areaIndex (4,1,9),true,(340363/1000000)⟩⟩,
    ⟨.polynomial 35,[20, 24, 283],⟨areaIndex (4,6,8),true,(174933/500000)⟩⟩, ⟨.polynomial 36,[18, 16, 284],⟨areaIndex (5,6,8),true,(318/625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(318/625)⟩, ⟨areaIndex (4,6,8),true,(174933/500000)⟩, ⟨areaIndex (4,1,9),true,(340363/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(49203/125000)⟩, ⟨areaIndex (4,5,6),true,(31669/100000)⟩, ⟨areaIndex (3,6,9),true,(60071/500000)⟩,
    ⟨areaIndex (3,1,8),true,(14259/31250)⟩, ⟨areaIndex (3,5,9),false,(96163/250000)⟩, ⟨areaIndex (3,5,8),true,(232711/500000)⟩,
    ⟨areaIndex (3,8,9),false,(5353/40000)⟩, ⟨areaIndex (3,4,8),true,(72859/250000)⟩, ⟨areaIndex (2,1,9),false,(686097/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 37,[18, 286, 285],⟨areaIndex (1,6,8),true,(1542/3125)⟩⟩, ⟨.polynomial 37,[13, 287, 286],⟨areaIndex (1,6,9),false,(107679/250000)⟩⟩,
    ⟨.polynomial 84,[12],⟨areaIndex (4,5,8),true,(72859/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[330, 42, 41, 270, 269, 268, 267],⟨areaIndex (2,6,9),true,(18269/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[39, 8, 4, 271, 270, 269, 268],⟨areaIndex (5,6,9),true,(307191/1000000)⟩⟩, ⟨.polynomial 46,[323, 43, 4],⟨areaIndex (2,1,8),true,(803909/1000000)⟩⟩,
    ⟨.polynomial 46,[281, 324, 5],⟨areaIndex (2,6,8),false,(68149/200000)⟩⟩, ⟨.polynomial 93,[325, 3, 25],⟨areaIndex (2,1,9),true,(17081/31250)⟩⟩,
    ⟨.polynomial 85,[3, 25, 293],⟨areaIndex (5,6,8),true,(511073/1000000)⟩⟩, ⟨.polynomial 6,[329, 3, 22, 327, 286],⟨areaIndex (2,6,8),true,(227599/1000000)⟩⟩,
    ⟨.polynomial 98,[330, 2, 33, 328, 287],⟨areaIndex (2,6,9),true,(74827/500000)⟩⟩, ⟨.polynomial 77,[25, 8, 24, 316, 26],⟨areaIndex (5,1,8),true,(25557/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(25557/100000)⟩, ⟨areaIndex (2,6,9),true,(74827/500000)⟩, ⟨areaIndex (2,6,8),true,(227599/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(511073/1000000)⟩, ⟨areaIndex (2,1,9),true,(17081/31250)⟩, ⟨areaIndex (2,6,8),false,(68149/200000)⟩,
    ⟨areaIndex (2,1,8),true,(803909/1000000)⟩, ⟨areaIndex (5,6,9),true,(307191/1000000)⟩, ⟨areaIndex (2,6,9),true,(18269/125000)⟩,
    ⟨areaIndex (4,5,8),true,(72859/250000)⟩, ⟨areaIndex (1,6,9),false,(107679/250000)⟩, ⟨areaIndex (1,6,8),true,(1542/3125)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 78,[26, 232, 35, 317, 27],⟨areaIndex (5,1,9),true,(14387/62500)⟩⟩, ⟨.polynomial 59,[333, 12, 331, 4, 6],⟨areaIndex (5,1,6),true,(274163/1000000)⟩⟩,
    ⟨.polynomial 61,[340, 5, 4, 22, 290],⟨areaIndex (3,6,8),true,(85607/500000)⟩⟩, ⟨.polynomial 20,[9, 300, 5, 301, 27],⟨areaIndex (2,8,9),true,(3111/20000)⟩⟩,
    ⟨.polynomial 99,[22, 301, 1, 302, 28],⟨areaIndex (3,8,9),true,(47313/500000)⟩⟩, ⟨.polynomial 80,[20, 302, 18, 303, 29],⟨areaIndex (4,8,9),true,(112117/1000000)⟩⟩,
    ⟨.polynomial 88,[6, 303, 9, 304, 30],⟨areaIndex (5,8,9),true,(14451/125000)⟩⟩, ⟨.polynomial 63,[35, 21, 11, 331, 277],⟨areaIndex (2,4,9),true,(39399/200000)⟩⟩,
    ⟨.polynomial 64,[0, 1, 4, 240, 280],⟨areaIndex (2,5,9),true,(19107/40000)⟩⟩, ⟨.polynomial 100,[0, 307, 5, 8, 32],⟨areaIndex (5,8,9),true,(116937/1000000)⟩⟩,
    ⟨.polynomial 95,[334, 17, 27, 242, 29],⟨areaIndex (4,6,9),true,(168829/1000000)⟩⟩, ⟨.polynomial 21,[335, 1, 6, 243, 283],⟨areaIndex (3,5,9),true,(33777/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(33777/125000)⟩, ⟨areaIndex (4,6,9),true,(168829/1000000)⟩, ⟨areaIndex (5,8,9),true,(116937/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(19107/40000)⟩, ⟨areaIndex (2,4,9),true,(39399/200000)⟩, ⟨areaIndex (5,8,9),true,(14451/125000)⟩,
    ⟨areaIndex (4,8,9),true,(112117/1000000)⟩, ⟨areaIndex (3,8,9),true,(47313/500000)⟩, ⟨areaIndex (2,8,9),true,(3111/20000)⟩,
    ⟨areaIndex (3,6,8),true,(85607/500000)⟩, ⟨areaIndex (5,1,6),true,(274163/1000000)⟩, ⟨areaIndex (5,1,9),true,(14387/62500)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 26,[244, 309, 1, 2, 284],⟨areaIndex (5,6,9),true,(81869/250000)⟩⟩, ⟨.polynomial 27,[27, 310, 2, 311, 285],⟨areaIndex (1,6,9),true,(323769/1000000)⟩⟩,
    ⟨.polynomial 90,[13, 311, 1, 312, 24],⟨areaIndex (5,8,9),true,(120411/1000000)⟩⟩, ⟨.polynomial 96,[353, 11, 36],⟨areaIndex (2,3,9),true,(4589/40000)⟩⟩,
    ⟨.polynomial 66,[307, 42, 298],⟨areaIndex (2,4,5),false,(184629/250000)⟩⟩, ⟨.polynomial 101,[9, 13, 11],⟨areaIndex (2,4,8),true,(232331/500000)⟩⟩,
    ⟨.polynomial 29,[350, 348, 16],⟨areaIndex (2,5,1),true,(460163/1000000)⟩⟩, ⟨.polynomial 67,[10, 15, 4],⟨areaIndex (2,5,8),true,(188409/250000)⟩⟩,
    ⟨.polynomial 67,[308, 16, 5],⟨areaIndex (2,5,9),false,(620339/1000000)⟩⟩, ⟨.polynomial 30,[351, 308, 23],⟨areaIndex (1,6,8),false,(303293/500000)⟩⟩,
    ⟨.polynomial 102,[352, 23, 8],⟨areaIndex (2,1,9),true,(566423/1000000)⟩⟩, ⟨.polynomial 97,[310, 19, 321],⟨areaIndex (2,1,9),false,(135727/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,1,9),false,(135727/200000)⟩, ⟨areaIndex (2,1,9),true,(566423/1000000)⟩, ⟨areaIndex (1,6,8),false,(303293/500000)⟩,
    ⟨areaIndex (2,5,9),false,(620339/1000000)⟩, ⟨areaIndex (2,5,8),true,(188409/250000)⟩, ⟨areaIndex (2,5,1),true,(460163/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(232331/500000)⟩, ⟨areaIndex (2,4,5),false,(184629/250000)⟩, ⟨areaIndex (2,3,9),true,(4589/40000)⟩,
    ⟨areaIndex (5,8,9),true,(120411/1000000)⟩, ⟨areaIndex (1,6,9),true,(323769/1000000)⟩, ⟨areaIndex (5,6,9),true,(81869/250000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 82,[348, 19, 18],⟨areaIndex (3,4,8),true,(299743/1000000)⟩⟩, ⟨.polynomial 82,[310, 349, 19],⟨areaIndex (3,8,9),false,(15893/125000)⟩⟩,
    ⟨.polynomial 82,[311, 350, 21],⟨areaIndex (4,8,9),false,(28927/200000)⟩⟩, ⟨.polynomial 70,[15, 22, 12],⟨areaIndex (3,5,8),true,(485253/1000000)⟩⟩,
    ⟨.polynomial 36,[15, 13, 325],⟨areaIndex (5,6,8),true,(540887/1000000)⟩⟩, ⟨.polynomial 37,[15, 327, 326],⟨areaIndex (1,6,8),true,(509769/1000000)⟩⟩,
    ⟨.polynomial 37,[8, 328, 327],⟨areaIndex (1,6,9),false,(210293/500000)⟩⟩, ⟨.polynomial 42,[4],⟨areaIndex (4,5,9),true,(60873/200000)⟩⟩,
    ⟨.polynomial 84,[7],⟨areaIndex (4,5,8),true,(299743/1000000)⟩⟩, ⟨.polynomial 46,[363, 35, 3],⟨areaIndex (2,1,8),true,(25949/31250)⟩⟩,
    ⟨.polynomial 46,[321, 364, 4],⟨areaIndex (2,6,8),false,(5069/15625)⟩⟩, ⟨.polynomial 6,[367, 1, 15, 365, 324],⟨areaIndex (2,6,8),true,(239143/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(239143/1000000)⟩, ⟨areaIndex (2,6,8),false,(5069/15625)⟩, ⟨areaIndex (2,1,8),true,(25949/31250)⟩,
    ⟨areaIndex (4,5,8),true,(299743/1000000)⟩, ⟨areaIndex (4,5,9),true,(60873/200000)⟩, ⟨areaIndex (1,6,9),false,(210293/500000)⟩,
    ⟨areaIndex (1,6,8),true,(509769/1000000)⟩, ⟨areaIndex (5,6,8),true,(540887/1000000)⟩, ⟨areaIndex (3,5,8),true,(485253/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(28927/200000)⟩, ⟨areaIndex (3,8,9),false,(15893/125000)⟩, ⟨areaIndex (3,4,8),true,(299743/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 98,[368, 13, 27, 366, 325],⟨areaIndex (2,6,9),true,(157631/1000000)⟩⟩, ⟨.polynomial 77,[18, 4, 17, 354, 20],⟨areaIndex (5,1,8),true,(281671/1000000)⟩⟩,
    ⟨.polynomial 59,[370, 8, 368, 9, 3],⟨areaIndex (5,1,6),true,(30119/100000)⟩⟩, ⟨.polynomial 61,[377, 10, 3, 11, 327],⟨areaIndex (3,6,8),true,(185593/1000000)⟩⟩,
    ⟨.polynomial 103,[22, 2, 6, 7, 328],⟨areaIndex (4,1,8),true,(211859/500000)⟩⟩, ⟨.polynomial 104,[23, 339, 37, 0, 328],⟨areaIndex (4,8,9),true,(29423/250000)⟩⟩,
    ⟨.polynomial 20,[8, 339, 6, 340, 20],⟨areaIndex (2,8,9),true,(81987/500000)⟩⟩, ⟨.polynomial 105,[18, 340, 3, 1, 17],⟨areaIndex (4,6,8),true,(97761/250000)⟩⟩,
    ⟨.polynomial 80,[3, 341, 0, 342, 22],⟨areaIndex (4,8,9),true,(31229/250000)⟩⟩, ⟨.polynomial 88,[7, 342, 16, 343, 23],⟨areaIndex (5,8,9),true,(3941/31250)⟩⟩,
    ⟨.polynomial 106,[30, 1, 3, 370, 20],⟨areaIndex (2,4,9),true,(116327/500000)⟩⟩, ⟨.polynomial 64,[0, 1, 4, 15, 20],⟨areaIndex (2,5,9),true,(547919/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(547919/1000000)⟩, ⟨areaIndex (2,4,9),true,(116327/500000)⟩, ⟨areaIndex (5,8,9),true,(3941/31250)⟩,
    ⟨areaIndex (4,8,9),true,(31229/250000)⟩, ⟨areaIndex (4,6,8),true,(97761/250000)⟩, ⟨areaIndex (2,8,9),true,(81987/500000)⟩,
    ⟨areaIndex (4,8,9),true,(29423/250000)⟩, ⟨areaIndex (4,1,8),true,(211859/500000)⟩, ⟨areaIndex (3,6,8),true,(185593/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(30119/100000)⟩, ⟨areaIndex (5,1,8),true,(281671/1000000)⟩, ⟨areaIndex (2,6,9),true,(157631/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 64,[1, 2, 5, 16, 27],⟨areaIndex (4,8,9),true,(511/4000)⟩⟩, ⟨.polynomial 64,[28, 22, 2, 3, 17],⟨areaIndex (2,8,9),false,(49597/250000)⟩⟩,
    ⟨.polynomial 107,[3, 347, 13, 1, 0],⟨areaIndex (4,6,9),true,(26321/125000)⟩⟩, ⟨.polynomial 27,[24, 20, 0, 349, 348],⟨areaIndex (4,1,9),false,(221767/500000)⟩⟩,
    ⟨.polynomial 29,[384, 382, 13],⟨areaIndex (2,5,1),true,(48719/100000)⟩⟩, ⟨.polynomial 108,[0, 5, 29],⟨areaIndex (5,1,9),true,(178237/500000)⟩⟩,
    ⟨.polynomial 109,[22, 2, 0],⟨areaIndex (4,5,1),true,(43461/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,1),true,(43461/200000)⟩, ⟨areaIndex (5,1,9),true,(178237/500000)⟩, ⟨areaIndex (2,5,1),true,(48719/100000)⟩,
    ⟨areaIndex (4,1,9),false,(221767/500000)⟩, ⟨areaIndex (4,6,9),true,(26321/125000)⟩, ⟨areaIndex (2,8,9),false,(49597/250000)⟩,
    ⟨areaIndex (4,8,9),true,(511/4000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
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
  exact false_of_endpoints (l := 0) (u := 337)
    (index := areaIndex (4,5,1)) (low := (43461/200000)) (high := (1996715486/10783609375)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpppmpmmmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
