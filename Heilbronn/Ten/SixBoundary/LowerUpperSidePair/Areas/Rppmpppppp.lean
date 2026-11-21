module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpppppp

/-! Scalar-area row `rppmpppppp` of the six-contact BIRR proof. -/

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

namespace rppmpppppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩,
    ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
    ⟨areaIndex (5,6,8),true,(279/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,5) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,5,9) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,4,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (3,5,8) 7)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.fan (4,5,8) 9)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨0,2,5,1,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨2,0,3,5,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,2,3,5,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,0,2,3,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨5,0,2,6,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨5,0,4,6,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨5,2,3,7,9⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨6,0,2,5,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨6,2,4,5,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨6,2,5,7,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨6,2,5,7,9⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨9,0,2,5,6⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (0,3,5,6))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (0,4,5,6))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (0,4,5,7))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (0,4,5,9))

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.affine (0,4,8,9))

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.affine (0,5,6,8))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (2,3,5,6))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (2,3,8,9))

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.affine (2,5,7,9))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (4,5,6,7))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.affine (4,5,8,9))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (5,6,7,8))

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.affine (5,6,7,9))

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨5,0,2,4,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨5,2,4,6,7⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.affine (2,6,7,9))

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨6,0,2,5,7⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[18, 63, 31],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[18, 60, 56],⟨areaIndex (4,5,6),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[19, 56, 31],⟨areaIndex (0,4,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 3,[15, 52, 38],⟨areaIndex (2,5,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[13, 48, 25],⟨areaIndex (2,7,9),false,(605573/1000000)⟩⟩, ⟨.polynomial 5,[12, 41, 31],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 6,[12, 40, 28],⟨areaIndex (3,7,8),false,(201267/500000)⟩⟩, ⟨.polynomial 7,[11, 33, 27],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 8,[76, 68, 74, 72, 26],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 9,[77, 61, 76, 71, 28],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩,
    ⟨.polynomial 10,[76, 62, 0, 66, 24],⟨areaIndex (0,2,5),true,(103161/1000000)⟩⟩, ⟨.polynomial 11,[28, 10, 70, 67, 71],⟨areaIndex (0,5,6),false,(66919/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(66919/200000)⟩, ⟨areaIndex (0,2,5),true,(103161/1000000)⟩, ⟨areaIndex (0,2,9),true,(3713/31250)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,7,8),false,(201267/500000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,7,9),false,(605573/1000000)⟩, ⟨areaIndex (2,5,6),false,(3263/10000)⟩,
    ⟨areaIndex (0,4,7),false,(570997/1000000)⟩, ⟨areaIndex (4,5,6),false,(570997/1000000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[73, 63, 71, 66, 9],⟨areaIndex (0,5,6),true,(128181/1000000)⟩⟩, ⟨.polynomial 13,[72, 66, 71, 0, 30],⟨areaIndex (0,6,8),true,(132503/1000000)⟩⟩,
    ⟨.polynomial 14,[73, 66, 71, 1, 31],⟨areaIndex (0,6,9),true,(6313/62500)⟩⟩, ⟨.polynomial 15,[83, 58, 4, 62, 27],⟨areaIndex (0,2,8),true,(18089/125000)⟩⟩,
    ⟨.polynomial 16,[84, 58, 5, 62, 28],⟨areaIndex (0,2,9),true,(18089/125000)⟩⟩, ⟨.polynomial 17,[67, 56, 64, 59, 27],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 18,[62, 58, 60, 59, 13],⟨areaIndex (2,5,6),true,(60431/500000)⟩⟩, ⟨.polynomial 19,[67, 56, 66, 57, 12],⟨areaIndex (2,3,4),true,(214863/1000000)⟩⟩,
    ⟨.polynomial 20,[11, 50, 79, 65, 37],⟨areaIndex (2,4,6),true,(34691/250000)⟩⟩, ⟨.polynomial 21,[1, 49, 66, 58, 32],⟨areaIndex (3,4,5),true,(389971/1000000)⟩⟩,
    ⟨.polynomial 22,[0, 48, 58, 50, 29],⟨areaIndex (4,5,9),true,(37449/200000)⟩⟩, ⟨.polynomial 23,[12, 55, 75, 73, 32],⟨areaIndex (0,3,5),true,(280969/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(280969/1000000)⟩, ⟨areaIndex (4,5,9),true,(37449/200000)⟩, ⟨areaIndex (3,4,5),true,(389971/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(34691/250000)⟩, ⟨areaIndex (2,3,4),true,(214863/1000000)⟩, ⟨areaIndex (2,5,6),true,(60431/500000)⟩,
    ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (0,2,9),true,(18089/125000)⟩, ⟨areaIndex (0,2,8),true,(18089/125000)⟩,
    ⟨areaIndex (0,6,9),true,(6313/62500)⟩, ⟨areaIndex (0,6,8),true,(132503/1000000)⟩, ⟨areaIndex (0,5,6),true,(128181/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[13, 47, 76, 5, 33],⟨areaIndex (0,5,6),true,(35581/250000)⟩⟩, ⟨.polynomial 25,[1, 46, 77, 59, 30],⟨areaIndex (0,5,7),true,(159193/1000000)⟩⟩,
    ⟨.polynomial 26,[87, 49, 1, 3, 41],⟨areaIndex (4,5,6),true,(15201/50000)⟩⟩, ⟨.polynomial 27,[88, 49, 1, 55, 43],⟨areaIndex (4,5,7),true,(133123/1000000)⟩⟩,
    ⟨.polynomial 28,[2, 48, 80, 50, 44],⟨areaIndex (5,7,9),true,(19389/200000)⟩⟩, ⟨.polynomial 29,[79, 0, 71, 63, 34],⟨areaIndex (2,5,7),true,(40201/250000)⟩⟩,
    ⟨.polynomial 30,[95, 53, 15, 11, 18],⟨areaIndex (2,6,9),true,(114033/1000000)⟩⟩, ⟨.polynomial 31,[10, 56, 72, 4, 27],⟨areaIndex (4,6,7),true,(126199/1000000)⟩⟩,
    ⟨.polynomial 32,[11, 56, 13, 59, 30],⟨areaIndex (2,6,8),true,(63429/500000)⟩⟩, ⟨.polynomial 33,[74, 57, 0, 58, 29],⟨areaIndex (6,7,8),true,(4627/40000)⟩⟩,
    ⟨.polynomial 34,[75, 57, 3, 59, 30],⟨areaIndex (6,7,9),true,(112019/1000000)⟩⟩, ⟨.polynomial 35,[19, 68, 88, 82, 45],⟨areaIndex (0,3,8),true,(23411/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(23411/200000)⟩, ⟨areaIndex (6,7,9),true,(112019/1000000)⟩, ⟨areaIndex (6,7,8),true,(4627/40000)⟩,
    ⟨areaIndex (2,6,8),true,(63429/500000)⟩, ⟨areaIndex (4,6,7),true,(126199/1000000)⟩, ⟨areaIndex (2,6,9),true,(114033/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(40201/250000)⟩, ⟨areaIndex (5,7,9),true,(19389/200000)⟩, ⟨areaIndex (4,5,7),true,(133123/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(15201/50000)⟩, ⟨areaIndex (0,5,7),true,(159193/1000000)⟩, ⟨areaIndex (0,5,6),true,(35581/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 36,[0, 64, 89, 73, 42],⟨areaIndex (0,4,8),true,(48061/125000)⟩⟩, ⟨.polynomial 37,[0, 57, 90, 63, 41],⟨areaIndex (0,8,9),true,(76199/500000)⟩⟩,
    ⟨.polynomial 37,[1, 58, 91, 64, 51],⟨areaIndex (4,5,8),true,(32151/100000)⟩⟩, ⟨.polynomial 38,[86, 0, 82, 76, 45],⟨areaIndex (2,4,8),true,(189901/500000)⟩⟩,
    ⟨.polynomial 39,[0, 60, 83, 66, 44],⟨areaIndex (2,8,9),true,(18967/125000)⟩⟩, ⟨.polynomial 40,[24, 73, 93, 23, 50],⟨areaIndex (0,3,9),true,(139519/1000000)⟩⟩,
    ⟨.polynomial 41,[25, 65, 27, 84, 57],⟨areaIndex (2,6,9),true,(76237/500000)⟩⟩, ⟨.polynomial 42,[1, 69, 5, 79, 37],⟨areaIndex (0,4,9),true,(37123/200000)⟩⟩,
    ⟨.polynomial 43,[0, 64, 96, 70, 36],⟨areaIndex (0,8,9),true,(86631/500000)⟩⟩, ⟨.polynomial 43,[1, 65, 97, 71, 58],⟨areaIndex (4,5,9),true,(262223/1000000)⟩⟩,
    ⟨.polynomial 44,[28, 72, 5, 82, 40],⟨areaIndex (2,4,9),true,(6427/40000)⟩⟩, ⟨.polynomial 45,[0, 67, 89, 73, 39],⟨areaIndex (2,8,9),true,(3367/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(3367/20000)⟩, ⟨areaIndex (2,4,9),true,(6427/40000)⟩, ⟨areaIndex (4,5,9),true,(262223/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(86631/500000)⟩, ⟨areaIndex (0,4,9),true,(37123/200000)⟩, ⟨areaIndex (2,6,9),true,(76237/500000)⟩,
    ⟨areaIndex (0,3,9),true,(139519/1000000)⟩, ⟨areaIndex (2,8,9),true,(18967/125000)⟩, ⟨areaIndex (2,4,8),true,(189901/500000)⟩,
    ⟨areaIndex (4,5,8),true,(32151/100000)⟩, ⟨areaIndex (0,8,9),true,(76199/500000)⟩, ⟨areaIndex (0,4,8),true,(48061/125000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 46,[111, 23, 83],⟨areaIndex (0,3,5),true,(82081/250000)⟩⟩, ⟨.polynomial 47,[66, 108, 24],⟨areaIndex (4,5,6),false,(521673/1000000)⟩⟩,
    ⟨.polynomial 48,[67, 24, 22],⟨areaIndex (0,4,7),false,(464681/1000000)⟩⟩, ⟨.polynomial 49,[68, 103, 5],⟨areaIndex (0,4,9),true,(99613/500000)⟩⟩,
    ⟨.polynomial 50,[0, 7, 78],⟨areaIndex (0,4,8),true,(29093/62500)⟩⟩, ⟨.polynomial 51,[28, 69, 39],⟨areaIndex (5,6,8),false,(543639/1000000)⟩⟩,
    ⟨.polynomial 52,[66, 103, 35],⟨areaIndex (3,5,6),false,(149219/500000)⟩⟩, ⟨.polynomial 53,[102, 7, 49],⟨areaIndex (2,3,9),true,(115089/1000000)⟩⟩,
    ⟨.polynomial 54,[26, 65, 27],⟨areaIndex (2,7,9),false,(8341/15625)⟩⟩, ⟨.polynomial 55,[29, 25, 82],⟨areaIndex (4,5,6),true,(176161/500000)⟩⟩,
    ⟨.polynomial 56,[12, 84, 78],⟨areaIndex (4,5,8),true,(448223/1000000)⟩⟩, ⟨.polynomial 57,[84, 81, 25],⟨areaIndex (5,6,8),true,(12067/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(12067/40000)⟩, ⟨areaIndex (4,5,8),true,(448223/1000000)⟩, ⟨areaIndex (4,5,6),true,(176161/500000)⟩,
    ⟨areaIndex (2,7,9),false,(8341/15625)⟩, ⟨areaIndex (2,3,9),true,(115089/1000000)⟩, ⟨areaIndex (3,5,6),false,(149219/500000)⟩,
    ⟨areaIndex (5,6,8),false,(543639/1000000)⟩, ⟨areaIndex (0,4,8),true,(29093/62500)⟩, ⟨areaIndex (0,4,9),true,(99613/500000)⟩,
    ⟨areaIndex (0,4,7),false,(464681/1000000)⟩, ⟨areaIndex (4,5,6),false,(521673/1000000)⟩, ⟨areaIndex (0,3,5),true,(82081/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 58,[85, 31, 25],⟨areaIndex (5,6,9),true,(75491/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[69, 67, 64, 63, 62, 61],⟨areaIndex (3,5,9),false,(54939/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, true⟩,[7, 12, 8, 65, 64, 63, 62],⟨areaIndex (5,6,9),false,(58847/125000)⟩⟩, ⟨.polynomial 1,[80, 122, 5],⟨areaIndex (0,5,6),false,(12467/40000)⟩⟩,
    ⟨.polynomial 59,[53, 11, 48, 125, 80],⟨areaIndex (0,2,4),true,(2834/15625)⟩⟩, ⟨.polynomial 10,[131, 117, 48, 121, 79],⟨areaIndex (0,2,5),true,(6653/62500)⟩⟩,
    ⟨.polynomial 12,[127, 117, 125, 40, 15],⟨areaIndex (0,5,6),true,(34151/200000)⟩⟩, ⟨.polynomial 14,[126, 119, 15, 0, 84],⟨areaIndex (0,6,9),true,(130199/1000000)⟩⟩,
    ⟨.polynomial 16,[136, 110, 2, 12, 80],⟨areaIndex (0,2,9),true,(74949/500000)⟩⟩, ⟨.polynomial 18,[39, 26, 111, 110, 12],⟨areaIndex (2,5,6),true,(83417/500000)⟩⟩,
    ⟨.polynomial 20,[5, 12, 129, 115, 87],⟨areaIndex (2,4,6),true,(42419/250000)⟩⟩, ⟨.polynomial 60,[5, 25, 132, 113, 86],⟨areaIndex (2,4,5),true,(70327/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(70327/100000)⟩, ⟨areaIndex (2,4,6),true,(42419/250000)⟩, ⟨areaIndex (2,5,6),true,(83417/500000)⟩,
    ⟨areaIndex (0,2,9),true,(74949/500000)⟩, ⟨areaIndex (0,6,9),true,(130199/1000000)⟩, ⟨areaIndex (0,5,6),true,(34151/200000)⟩,
    ⟨areaIndex (0,2,5),true,(6653/62500)⟩, ⟨areaIndex (0,2,4),true,(2834/15625)⟩, ⟨areaIndex (0,5,6),false,(12467/40000)⟩,
    ⟨areaIndex (5,6,9),false,(58847/125000)⟩, ⟨areaIndex (3,5,9),false,(54939/100000)⟩, ⟨areaIndex (5,6,9),true,(75491/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 24,[6, 11, 124, 2, 81],⟨areaIndex (0,5,6),true,(46719/250000)⟩⟩, ⟨.polynomial 24,[9, 82, 7, 12, 125],⟨areaIndex (2,5,6),false,(309179/1000000)⟩⟩,
    ⟨.polynomial 25,[25, 45, 126, 108, 12],⟨areaIndex (0,5,7),true,(35083/200000)⟩⟩, ⟨.polynomial 61,[136, 15, 2, 16, 91],⟨areaIndex (4,5,6),true,(358139/1000000)⟩⟩,
    ⟨.polynomial 27,[137, 98, 1, 17, 92],⟨areaIndex (4,5,7),true,(174921/1000000)⟩⟩, ⟨.polynomial 62,[4, 48, 129, 102, 14],⟨areaIndex (0,5,7),true,(175579/1000000)⟩⟩,
    ⟨.polynomial 28,[0, 98, 130, 100, 94],⟨areaIndex (5,7,9),true,(98807/1000000)⟩⟩, ⟨.polynomial 63,[7, 104, 9, 2, 29],⟨areaIndex (2,5,7),true,(90657/500000)⟩⟩,
    ⟨.polynomial 30,[145, 19, 12, 10, 16],⟨areaIndex (2,6,9),true,(31959/200000)⟩⟩, ⟨.polynomial 31,[10, 106, 122, 5, 7],⟨areaIndex (4,6,7),true,(39691/250000)⟩⟩,
    ⟨.polynomial 34,[123, 21, 1, 107, 8],⟨areaIndex (6,7,9),true,(27779/200000)⟩⟩, ⟨.polynomial 41,[14, 22, 15, 125, 98],⟨areaIndex (2,6,9),true,(93591/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(93591/500000)⟩, ⟨areaIndex (6,7,9),true,(27779/200000)⟩, ⟨areaIndex (4,6,7),true,(39691/250000)⟩,
    ⟨areaIndex (2,6,9),true,(31959/200000)⟩, ⟨areaIndex (2,5,7),true,(90657/500000)⟩, ⟨areaIndex (5,7,9),true,(98807/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(175579/1000000)⟩, ⟨areaIndex (4,5,7),true,(174921/1000000)⟩, ⟨areaIndex (4,5,6),true,(358139/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(35083/200000)⟩, ⟨areaIndex (2,5,6),false,(309179/1000000)⟩, ⟨areaIndex (0,5,6),true,(46719/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 48,[101, 6, 7],⟨areaIndex (0,4,7),false,(406497/1000000)⟩⟩, ⟨.polynomial 54,[5, 94, 6],⟨areaIndex (2,7,9),false,(127863/250000)⟩⟩,
    ⟨.polynomial 64,[127, 2, 3],⟨areaIndex (2,7,9),true,(419077/1000000)⟩⟩, ⟨.polynomial 55,[10, 5, 112],⟨areaIndex (4,5,6),true,(85337/200000)⟩⟩,
    ⟨.polynomial 58,[113, 9, 5],⟨areaIndex (5,6,9),true,(165351/500000)⟩⟩, ⟨.polynomial 1,[148, 16, 1],⟨areaIndex (0,4,5),true,(706561/1000000)⟩⟩,
    ⟨.polynomial 1,[107, 149, 2],⟨areaIndex (0,5,6),false,(3708/15625)⟩⟩, ⟨.polynomial 4,[11, 4, 12],⟨areaIndex (2,5,9),true,(349599/500000)⟩⟩,
    ⟨.polynomial 10,[158, 144, 23, 148, 106],⟨areaIndex (0,2,5),true,(53553/500000)⟩⟩, ⟨.polynomial 12,[8, 2, 152, 15, 3],⟨areaIndex (0,6,7),false,(5671/50000)⟩⟩,
    ⟨.polynomial 18,[14, 10, 2, 135, 8],⟨areaIndex (2,5,6),true,(24187/125000)⟩⟩, ⟨.polynomial 24,[2, 6, 147, 0, 104],⟨areaIndex (0,5,6),true,(214391/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(214391/1000000)⟩, ⟨areaIndex (2,5,6),true,(24187/125000)⟩, ⟨areaIndex (0,6,7),false,(5671/50000)⟩,
    ⟨areaIndex (0,2,5),true,(53553/500000)⟩, ⟨areaIndex (2,5,9),true,(349599/500000)⟩, ⟨areaIndex (0,5,6),false,(3708/15625)⟩,
    ⟨areaIndex (0,4,5),true,(706561/1000000)⟩, ⟨areaIndex (5,6,9),true,(165351/500000)⟩, ⟨areaIndex (4,5,6),true,(85337/200000)⟩,
    ⟨areaIndex (2,7,9),true,(419077/1000000)⟩, ⟨areaIndex (2,7,9),false,(127863/250000)⟩, ⟨areaIndex (0,4,7),false,(406497/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 24,[5, 105, 3, 7, 148],⟨areaIndex (2,5,6),false,(5491/25000)⟩⟩, ⟨.polynomial 65,[162, 122, 1, 138, 0],⟨areaIndex (0,6,7),true,(26031/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(26031/200000)⟩, ⟨areaIndex (2,5,6),false,(5491/25000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,6,7)) (low := (26031/200000)) (high := (5671/50000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
