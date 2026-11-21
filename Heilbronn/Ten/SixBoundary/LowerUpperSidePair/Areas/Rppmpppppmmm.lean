module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpppppmmm

/-! Scalar-area row `rppmpppppmmm` of the six-contact BIRR proof. -/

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

namespace rppmpppppmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩,
    ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
    ⟨areaIndex (5,6,8),true,(279/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,4) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (2,3,5) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,5,9) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,4,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (4,5,8) 9)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,2,5,1,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨0,4,6,8,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨5,0,2,3,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨6,0,2,5,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨6,2,5,7,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨6,2,5,7,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.affine (0,3,4,8))

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.affine (0,3,5,6))

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.affine (0,3,8,9))

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.affine (0,4,5,9))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (0,4,8,9))

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.affine (0,5,6,9))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (0,6,7,8))

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.affine (0,6,7,9))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.affine (3,5,7,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (4,7,8,9))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (5,6,7,8))

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.affine (5,6,7,9))

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (0,5,9) 7)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨0,2,4,6,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨0,3,4,6,9⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨5,0,3,1,7⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨5,0,3,8,9⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨5,0,1,6,7⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨6,0,2,5,7⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨6,0,3,5,1⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨6,0,5,7,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨9,0,3,5,7⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.affine (0,3,1,6))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (0,5,6,8))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (3,5,7,9))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (4,5,8,9))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.fan (0,4,9) 6)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.fan (0,5,8) 6)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (0,5,8) 7)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨3,0,5,1,6⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨3,0,5,6,9⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨5,0,3,6,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨6,0,3,4,5⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨6,0,3,4,9⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 55, 28],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[16, 45, 28],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[15, 48, 25],⟨areaIndex (0,5,6),false,(352543/1000000)⟩⟩, ⟨.polynomial 3,[12, 45, 34],⟨areaIndex (2,5,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[11, 43, 25],⟨areaIndex (2,7,9),false,(605573/1000000)⟩⟩, ⟨.polynomial 5,[11, 37, 32],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 6,[10, 33, 26],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 7,[67, 55, 65, 61, 25],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩,
    ⟨.polynomial 8,[65, 56, 0, 58, 20],⟨areaIndex (0,2,5),true,(103161/1000000)⟩⟩, ⟨.polynomial 9,[62, 55, 61, 57, 7],⟨areaIndex (0,5,6),true,(83869/500000)⟩⟩,
    ⟨.polynomial 10,[61, 58, 26, 21, 24],⟨areaIndex (0,4,9),true,(37491/125000)⟩⟩, ⟨.polynomial 11,[63, 55, 62, 57, 9],⟨areaIndex (0,6,8),true,(135673/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(135673/1000000)⟩, ⟨areaIndex (0,4,9),true,(37491/125000)⟩, ⟨areaIndex (0,5,6),true,(83869/500000)⟩,
    ⟨areaIndex (0,2,5),true,(103161/1000000)⟩, ⟨areaIndex (0,2,9),true,(3713/31250)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,7,9),false,(605573/1000000)⟩, ⟨areaIndex (2,5,6),false,(3263/10000)⟩,
    ⟨areaIndex (0,5,6),false,(352543/1000000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[72, 50, 3, 52, 21],⟨areaIndex (0,2,8),true,(18089/125000)⟩⟩, ⟨.polynomial 13,[52, 48, 50, 49, 8],⟨areaIndex (2,5,6),true,(60431/500000)⟩⟩,
    ⟨.polynomial 14,[55, 47, 54, 48, 24],⟨areaIndex (3,7,8),true,(186137/1000000)⟩⟩, ⟨.polynomial 15,[6, 44, 63, 58, 22],⟨areaIndex (0,3,5),true,(280969/1000000)⟩⟩,
    ⟨.polynomial 16,[0, 37, 64, 46, 21],⟨areaIndex (0,5,7),true,(159193/1000000)⟩⟩, ⟨.polynomial 17,[0, 37, 65, 39, 31],⟨areaIndex (5,7,9),true,(19389/200000)⟩⟩,
    ⟨.polynomial 18,[74, 42, 6, 4, 15],⟨areaIndex (2,6,8),true,(7507/62500)⟩⟩, ⟨.polynomial 19,[75, 42, 65, 5, 16],⟨areaIndex (2,6,9),true,(52741/500000)⟩⟩,
    ⟨.polynomial 20,[56, 44, 1, 45, 16],⟨areaIndex (6,7,8),true,(14219/125000)⟩⟩, ⟨.polynomial 21,[57, 44, 1, 46, 17],⟨areaIndex (6,7,9),true,(54791/500000)⟩⟩,
    ⟨.polynomial 22,[9, 55, 73, 62, 30],⟨areaIndex (0,3,8),true,(161351/1000000)⟩⟩, ⟨.polynomial 23,[74, 43, 72, 50, 27],⟨areaIndex (0,8,9),true,(98067/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(98067/500000)⟩, ⟨areaIndex (0,3,8),true,(161351/1000000)⟩, ⟨areaIndex (6,7,9),true,(54791/500000)⟩,
    ⟨areaIndex (6,7,8),true,(14219/125000)⟩, ⟨areaIndex (2,6,9),true,(52741/500000)⟩, ⟨areaIndex (2,6,8),true,(7507/62500)⟩,
    ⟨areaIndex (5,7,9),true,(19389/200000)⟩, ⟨areaIndex (0,5,7),true,(159193/1000000)⟩, ⟨areaIndex (0,3,5),true,(280969/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(186137/1000000)⟩, ⟨areaIndex (2,5,6),true,(60431/500000)⟩, ⟨areaIndex (0,2,8),true,(18089/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[13, 44, 72, 51, 35],⟨areaIndex (4,5,9),true,(296301/1000000)⟩⟩, ⟨.polynomial 25,[14, 44, 70, 52, 36],⟨areaIndex (4,7,9),true,(34517/200000)⟩⟩,
    ⟨.polynomial 26,[3, 77, 32],⟨areaIndex (0,3,4),true,(52309/100000)⟩⟩, ⟨.polynomial 27,[82, 17, 58],⟨areaIndex (0,3,5),true,(176869/500000)⟩⟩,
    ⟨.polynomial 28,[5, 4, 22],⟨areaIndex (0,3,9),true,(26403/125000)⟩⟩, ⟨.polynomial 29,[27, 77, 4],⟨areaIndex (0,4,5),true,(90167/200000)⟩⟩,
    ⟨.polynomial 30,[45, 6, 57],⟨areaIndex (0,4,9),false,(109083/250000)⟩⟩, ⟨.polynomial 31,[21, 44, 77],⟨areaIndex (5,6,9),false,(92761/200000)⟩⟩,
    ⟨.polynomial 32,[79, 20, 11],⟨areaIndex (0,7,8),true,(13697/40000)⟩⟩, ⟨.polynomial 33,[80, 79, 11],⟨areaIndex (0,7,9),true,(147791/500000)⟩⟩,
    ⟨.polynomial 34,[64, 19, 56],⟨areaIndex (3,5,8),true,(372137/1000000)⟩⟩, ⟨.polynomial 35,[9, 62, 54],⟨areaIndex (4,7,8),true,(71717/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(71717/200000)⟩, ⟨areaIndex (3,5,8),true,(372137/1000000)⟩, ⟨areaIndex (0,7,9),true,(147791/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13697/40000)⟩, ⟨areaIndex (5,6,9),false,(92761/200000)⟩, ⟨areaIndex (0,4,9),false,(109083/250000)⟩,
    ⟨areaIndex (0,4,5),true,(90167/200000)⟩, ⟨areaIndex (0,3,9),true,(26403/125000)⟩, ⟨areaIndex (0,3,5),true,(176869/500000)⟩,
    ⟨areaIndex (0,3,4),true,(52309/100000)⟩, ⟨areaIndex (4,7,9),true,(34517/200000)⟩, ⟨areaIndex (4,5,9),true,(296301/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 36,[61, 58, 15],⟨areaIndex (5,6,8),true,(37469/125000)⟩⟩, ⟨.polynomial 37,[62, 19, 15],⟨areaIndex (5,6,9),true,(299527/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[98, 97, 25, 41, 40, 39, 38],⟨areaIndex (0,2,9),true,(15783/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[16, 54, 42, 41, 40, 39],⟨areaIndex (0,8,9),false,(285753/1000000)⟩⟩,
    ⟨.polynomial 2,[53, 86, 2],⟨areaIndex (0,5,6),false,(20751/62500)⟩⟩, ⟨.polynomial 38,[54, 7, 23],⟨areaIndex (0,5,7),false,(20751/62500)⟩⟩,
    ⟨.polynomial 39,[101, 88, 3, 94, 11],⟨areaIndex (0,2,6),true,(46553/500000)⟩⟩, ⟨.polynomial 8,[100, 91, 4, 93, 55],⟨areaIndex (0,2,5),true,(108113/1000000)⟩⟩,
    ⟨.polynomial 40,[17, 90, 15, 96, 13],⟨areaIndex (0,3,6),true,(4891/31250)⟩⟩, ⟨.polynomial 41,[17, 21, 22, 93, 59],⟨areaIndex (0,3,9),true,(110791/500000)⟩⟩,
    ⟨.polynomial 9,[16, 92, 98, 94, 15],⟨areaIndex (0,5,6),true,(24401/100000)⟩⟩, ⟨.polynomial 11,[99, 23, 98, 93, 16],⟨areaIndex (0,6,8),true,(189723/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(189723/1000000)⟩, ⟨areaIndex (0,5,6),true,(24401/100000)⟩, ⟨areaIndex (0,3,9),true,(110791/500000)⟩,
    ⟨areaIndex (0,3,6),true,(4891/31250)⟩, ⟨areaIndex (0,2,5),true,(108113/1000000)⟩, ⟨areaIndex (0,2,6),true,(46553/500000)⟩,
    ⟨areaIndex (0,5,7),false,(20751/62500)⟩, ⟨areaIndex (0,5,6),false,(20751/62500)⟩, ⟨areaIndex (0,8,9),false,(285753/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(15783/100000)⟩, ⟨areaIndex (5,6,9),true,(299527/1000000)⟩, ⟨areaIndex (5,6,8),true,(37469/125000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 12,[108, 86, 4, 88, 57],⟨areaIndex (0,2,8),true,(14561/100000)⟩⟩, ⟨.polynomial 42,[22, 76, 100, 81, 55],⟨areaIndex (0,4,9),true,(42583/125000)⟩⟩,
    ⟨.polynomial 43,[22, 76, 100, 80, 8],⟨areaIndex (3,5,1),true,(62567/500000)⟩⟩, ⟨.polynomial 44,[23, 71, 99, 16, 65],⟨areaIndex (3,5,9),true,(355739/1000000)⟩⟩,
    ⟨.polynomial 45,[102, 77, 5, 78, 10],⟨areaIndex (5,1,6),true,(47199/500000)⟩⟩, ⟨.polynomial 46,[6, 35, 101, 78, 21],⟨areaIndex (0,5,7),true,(2377/12500)⟩⟩,
    ⟨.polynomial 17,[0, 74, 102, 76, 68],⟨areaIndex (5,7,9),true,(6279/62500)⟩⟩, ⟨.polynomial 47,[12, 80, 8, 91, 51],⟨areaIndex (0,6,7),true,(48041/500000)⟩⟩,
    ⟨.polynomial 48,[11, 3, 9, 84, 55],⟨areaIndex (3,5,6),true,(117757/1000000)⟩⟩, ⟨.polynomial 49,[1, 20, 9, 82, 16],⟨areaIndex (6,7,8),true,(139887/1000000)⟩⟩,
    ⟨.polynomial 22,[9, 91, 109, 98, 66],⟨areaIndex (0,3,8),true,(161737/1000000)⟩⟩, ⟨.polynomial 50,[0, 23, 26, 92, 74],⟨areaIndex (3,7,8),true,(211633/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(211633/1000000)⟩, ⟨areaIndex (0,3,8),true,(161737/1000000)⟩, ⟨areaIndex (6,7,8),true,(139887/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(117757/1000000)⟩, ⟨areaIndex (0,6,7),true,(48041/500000)⟩, ⟨areaIndex (5,7,9),true,(6279/62500)⟩,
    ⟨areaIndex (0,5,7),true,(2377/12500)⟩, ⟨areaIndex (5,1,6),true,(47199/500000)⟩, ⟨areaIndex (3,5,9),true,(355739/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(62567/500000)⟩, ⟨areaIndex (0,4,9),true,(42583/125000)⟩, ⟨areaIndex (0,2,8),true,(14561/100000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 51,[14, 5, 26, 8, 73],⟨areaIndex (3,7,9),true,(3517/20000)⟩⟩, ⟨.polynomial 24,[11, 81, 109, 88, 54],⟨areaIndex (0,8,9),true,(203803/1000000)⟩⟩,
    ⟨.polynomial 24,[12, 82, 110, 89, 22],⟨areaIndex (4,5,9),true,(336737/1000000)⟩⟩, ⟨.polynomial 27,[18, 16, 6],⟨areaIndex (0,3,5),true,(518279/1000000)⟩⟩,
    ⟨.polynomial 52,[81, 19, 92],⟨areaIndex (0,1,6),false,(254663/1000000)⟩⟩, ⟨.polynomial 29,[34, 113, 2],⟨areaIndex (0,4,5),true,(118881/200000)⟩⟩,
    ⟨.polynomial 30,[81, 4, 93],⟨areaIndex (0,4,9),false,(428663/1000000)⟩⟩, ⟨.polynomial 53,[20, 81, 19],⟨areaIndex (5,6,8),false,(384733/1000000)⟩⟩,
    ⟨.polynomial 32,[12, 20, 10],⟨areaIndex (0,7,8),true,(106423/250000)⟩⟩, ⟨.polynomial 34,[99, 9, 91],⟨areaIndex (3,5,8),true,(397633/1000000)⟩⟩,
    ⟨.polynomial 54,[100, 9, 15],⟨areaIndex (3,5,9),true,(184657/500000)⟩⟩, ⟨.polynomial 55,[8, 98, 91],⟨areaIndex (4,5,8),true,(522737/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(522737/1000000)⟩, ⟨areaIndex (3,5,9),true,(184657/500000)⟩, ⟨areaIndex (3,5,8),true,(397633/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(106423/250000)⟩, ⟨areaIndex (5,6,8),false,(384733/1000000)⟩, ⟨areaIndex (0,4,9),false,(428663/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(118881/200000)⟩, ⟨areaIndex (0,1,6),false,(254663/1000000)⟩, ⟨areaIndex (0,3,5),true,(518279/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(336737/1000000)⟩, ⟨areaIndex (0,8,9),true,(203803/1000000)⟩, ⟨areaIndex (3,7,9),true,(3517/20000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 36,[97, 94, 14],⟨areaIndex (5,6,8),true,(325887/1000000)⟩⟩, ⟨.polynomial 56,[6, 125, 119],⟨areaIndex (4,6,9),false,(242663/1000000)⟩⟩,
    ⟨.polynomial 57,[27, 26, 1],⟨areaIndex (0,5,8),true,(37981/50000)⟩⟩, ⟨.polynomial 57,[89, 27, 2],⟨areaIndex (0,5,6),false,(37857/125000)⟩⟩,
    ⟨.polynomial 58,[90, 7, 98],⟨areaIndex (0,5,7),false,(149887/500000)⟩⟩, ⟨.polynomial 59,[13, 128, 18, 11, 91],⟨areaIndex (0,3,4),true,(556923/1000000)⟩⟩,
    ⟨.polynomial 40,[0, 124, 32, 130, 11],⟨areaIndex (0,3,6),true,(168899/1000000)⟩⟩, ⟨.polynomial 41,[15, 17, 20, 127, 93],⟨areaIndex (0,3,9),true,(53239/200000)⟩⟩,
    ⟨.polynomial 9,[14, 126, 132, 128, 13],⟨areaIndex (0,5,6),true,(69881/250000)⟩⟩, ⟨.polynomial 60,[17, 109, 2, 30, 98],⟨areaIndex (3,5,6),true,(137521/1000000)⟩⟩,
    ⟨.polynomial 61,[3, 11, 2, 0, 100],⟨areaIndex (3,6,9),true,(10043/62500)⟩⟩, ⟨.polynomial 62,[2, 13, 8, 1, 101],⟨areaIndex (5,6,8),true,(175009/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(175009/500000)⟩, ⟨areaIndex (3,6,9),true,(10043/62500)⟩, ⟨areaIndex (3,5,6),true,(137521/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(69881/250000)⟩, ⟨areaIndex (0,3,9),true,(53239/200000)⟩, ⟨areaIndex (0,3,6),true,(168899/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(556923/1000000)⟩, ⟨areaIndex (0,5,7),false,(149887/500000)⟩, ⟨areaIndex (0,5,6),false,(37857/125000)⟩,
    ⟨areaIndex (0,5,8),true,(37981/50000)⟩, ⟨areaIndex (4,6,9),false,(242663/1000000)⟩, ⟨areaIndex (5,6,8),true,(325887/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 62,[102, 16, 3, 14, 9],⟨areaIndex (3,5,6),false,(20709/125000)⟩⟩, ⟨.polynomial 63,[19, 1, 4, 13, 99],⟨areaIndex (4,5,6),true,(108181/250000)⟩⟩,
    ⟨.polynomial 45,[136, 111, 5, 112, 9],⟨areaIndex (5,1,6),true,(115569/1000000)⟩⟩, ⟨.polynomial 64,[8, 1, 139, 5, 11],⟨areaIndex (3,4,6),true,(141777/500000)⟩⟩,
    ⟨.polynomial 65,[140, 5, 134, 0, 14],⟨areaIndex (0,3,6),true,(85127/500000)⟩⟩, ⟨.polynomial 48,[0, 2, 8, 117, 4],⟨areaIndex (0,1,6),true,(68919/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(68919/250000)⟩, ⟨areaIndex (0,3,6),true,(85127/500000)⟩, ⟨areaIndex (3,4,6),true,(141777/500000)⟩,
    ⟨areaIndex (5,1,6),true,(115569/1000000)⟩, ⟨areaIndex (4,5,6),true,(108181/250000)⟩, ⟨areaIndex (3,5,6),false,(20709/125000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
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
  exact false_of_endpoints (l := 0) (u := 25)
    (index := areaIndex (0,1,6)) (low := (68919/250000)) (high := (254663/1000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
