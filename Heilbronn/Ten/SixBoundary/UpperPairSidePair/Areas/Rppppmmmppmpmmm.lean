module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmmppmpmmm

/-! Scalar-area row `rppppmmmppmpmmm` of the six-contact IIRR proof. -/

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


namespace rppppmmmppmpmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,5,9),false,(5765977193/8635000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,5,9) false ((5765977193/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC061 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,8) 9)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (0,5,9) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (2,3,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,5,9) 6)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,5,1,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,4,7,8,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨2,0,3,5,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,5,1⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,1,6⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,2,3,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,3,8,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨5,0,6,8,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨5,2,3,6,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,2,4,6,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,2,6,7,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,0,2,5,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨7,0,2,5,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨7,2,5,6,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨8,0,2,5,7⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨9,0,2,5,7⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.fan (0,4,5) 6)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (0,4,9) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (0,6,9) 7)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,6,9) 7)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (4,5,7) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (4,7,8) 9)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (5,7,8) 6)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.fan (5,7,9) 6)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨0,2,4,7,9⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨0,3,4,7,9⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨2,3,6,7,9⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨3,2,4,6,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨4,0,5,8,9⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨5,2,4,6,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨9,0,4,5,7⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨9,0,4,6,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.fan (0,2,4) 7)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.fan (0,3,5) 7)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.fan (0,5,8) 7)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.fan (2,4,6) 7)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (3,4,8) 9)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.fan (3,5,8) 6)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.fan (4,6,8) 9)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨5,0,6,7,8⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨6,4,5,7,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨7,0,2,5,6⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨7,0,3,6,8⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨9,0,3,5,7⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (0,5,8) 6)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨0,5,6,7,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨7,0,2,3,6⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨7,0,2,4,6⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨7,0,3,4,9⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨7,0,3,5,6⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 55, 29],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩, ⟨.polynomial 1,[18, 57, 25],⟨areaIndex (0,5,7),false,(352543/1000000)⟩⟩,
    ⟨.polynomial 1,[19, 62, 58],⟨areaIndex (5,7,9),false,(538543/1000000)⟩⟩, ⟨.polynomial 2,[17, 55, 38],⟨areaIndex (2,5,7),false,(3263/10000)⟩⟩,
    ⟨.polynomial 3,[14, 49, 30],⟨areaIndex (2,6,9),false,(605573/1000000)⟩⟩, ⟨.polynomial 4,[9, 34, 28],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 5,[78, 64, 76, 73, 26],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩, ⟨.polynomial 6,[76, 65, 0, 68, 23],⟨areaIndex (0,2,5),true,(103161/1000000)⟩⟩,
    ⟨.polynomial 7,[74, 64, 72, 66, 7],⟨areaIndex (0,5,7),true,(83869/500000)⟩⟩, ⟨.polynomial 8,[73, 64, 72, 65, 8],⟨areaIndex (0,7,8),true,(135673/1000000)⟩⟩,
    ⟨.polynomial 9,[82, 54, 2, 61, 24],⟨areaIndex (0,2,8),true,(18089/125000)⟩⟩, ⟨.polynomial 10,[83, 54, 3, 61, 25],⟨areaIndex (0,2,9),true,(18089/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(18089/125000)⟩, ⟨areaIndex (0,2,8),true,(18089/125000)⟩, ⟨areaIndex (0,7,8),true,(135673/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(83869/500000)⟩, ⟨areaIndex (0,2,5),true,(103161/1000000)⟩, ⟨areaIndex (0,2,9),true,(3713/31250)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (2,6,9),false,(605573/1000000)⟩, ⟨areaIndex (2,5,7),false,(3263/10000)⟩,
    ⟨areaIndex (5,7,9),false,(538543/1000000)⟩, ⟨areaIndex (0,5,7),false,(352543/1000000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[66, 58, 63, 61, 23],⟨areaIndex (2,3,4),true,(19857/125000)⟩⟩, ⟨.polynomial 12,[67, 53, 64, 56, 24],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 13,[59, 55, 57, 56, 9],⟨areaIndex (2,5,7),true,(60431/500000)⟩⟩, ⟨.polynomial 14,[64, 54, 30, 20, 28],⟨areaIndex (3,4,5),true,(380429/1000000)⟩⟩,
    ⟨.polynomial 15,[3, 46, 64, 55, 29],⟨areaIndex (3,4,6),true,(210429/1000000)⟩⟩, ⟨.polynomial 16,[1, 46, 54, 48, 25],⟨areaIndex (4,5,9),true,(44961/250000)⟩⟩,
    ⟨.polynomial 17,[10, 52, 76, 72, 28],⟨areaIndex (0,3,5),true,(280969/1000000)⟩⟩, ⟨.polynomial 18,[37, 26, 0, 42, 77],⟨areaIndex (3,5,8),false,(749851/1000000)⟩⟩,
    ⟨.polynomial 19,[11, 46, 78, 48, 17],⟨areaIndex (0,5,6),true,(148811/1000000)⟩⟩, ⟨.polynomial 20,[0, 44, 79, 48, 39],⟨areaIndex (5,6,9),true,(47883/500000)⟩⟩,
    ⟨.polynomial 21,[76, 0, 65, 58, 29],⟨areaIndex (2,5,6),true,(13667/100000)⟩⟩, ⟨.polynomial 22,[72, 1, 0, 5, 33],⟨areaIndex (4,5,6),true,(28753/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(28753/250000)⟩, ⟨areaIndex (2,5,6),true,(13667/100000)⟩, ⟨areaIndex (5,6,9),true,(47883/500000)⟩,
    ⟨areaIndex (0,5,6),true,(148811/1000000)⟩, ⟨areaIndex (3,5,8),false,(749851/1000000)⟩, ⟨areaIndex (0,3,5),true,(280969/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(44961/250000)⟩, ⟨areaIndex (3,4,6),true,(210429/1000000)⟩, ⟨areaIndex (3,4,5),true,(380429/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(60431/500000)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (2,3,4),true,(19857/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[9, 2, 67, 52, 21],⟨areaIndex (2,5,6),true,(141337/1000000)⟩⟩, ⟨.polynomial 24,[93, 50, 15, 10, 23],⟨areaIndex (2,7,8),true,(7507/62500)⟩⟩,
    ⟨.polynomial 25,[94, 50, 82, 11, 24],⟨areaIndex (2,7,9),true,(52741/500000)⟩⟩, ⟨.polynomial 26,[91, 51, 83, 59, 25],⟨areaIndex (4,7,9),true,(147199/1000000)⟩⟩,
    ⟨.polynomial 27,[75, 56, 70, 60, 24],⟨areaIndex (4,6,7),true,(4241/40000)⟩⟩, ⟨.polynomial 28,[71, 54, 3, 57, 25],⟨areaIndex (6,7,8),true,(14219/125000)⟩⟩,
    ⟨.polynomial 29,[72, 54, 3, 58, 26],⟨areaIndex (6,7,9),true,(54791/500000)⟩⟩, ⟨.polynomial 30,[20, 69, 94, 82, 43],⟨areaIndex (0,3,8),true,(161351/1000000)⟩⟩,
    ⟨.polynomial 31,[21, 57, 22, 76, 50],⟨areaIndex (2,7,8),true,(16437/100000)⟩⟩, ⟨.polynomial 32,[52, 39, 1, 62, 71],⟨areaIndex (0,8,9),false,(349253/1000000)⟩⟩,
    ⟨.polynomial 33,[97, 57, 93, 63, 38],⟨areaIndex (0,8,9),true,(98067/500000)⟩⟩, ⟨.polynomial 33,[98, 58, 94, 64, 1],⟨areaIndex (4,5,8),true,(231/625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(231/625)⟩, ⟨areaIndex (0,8,9),true,(98067/500000)⟩, ⟨areaIndex (0,8,9),false,(349253/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(16437/100000)⟩, ⟨areaIndex (0,3,8),true,(161351/1000000)⟩, ⟨areaIndex (6,7,9),true,(54791/500000)⟩,
    ⟨areaIndex (6,7,8),true,(14219/125000)⟩, ⟨areaIndex (4,6,7),true,(4241/40000)⟩, ⟨areaIndex (4,7,9),true,(147199/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(52741/500000)⟩, ⟨areaIndex (2,7,8),true,(7507/62500)⟩, ⟨areaIndex (2,5,6),true,(141337/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[87, 0, 80, 74, 16],⟨areaIndex (2,4,8),true,(152029/500000)⟩⟩, ⟨.polynomial 35,[0, 60, 81, 66, 41],⟨areaIndex (2,8,9),true,(17629/125000)⟩⟩,
    ⟨.polynomial 36,[26, 62, 94, 81, 55],⟨areaIndex (2,7,9),true,(144803/1000000)⟩⟩, ⟨.polynomial 37,[101, 62, 97, 68, 5],⟨areaIndex (4,5,9),true,(64773/250000)⟩⟩,
    ⟨.polynomial 38,[26, 69, 2, 77, 46],⟨areaIndex (2,4,9),true,(72597/500000)⟩⟩, ⟨.polynomial 39,[0, 64, 84, 70, 35],⟨areaIndex (2,8,9),true,(1653/10000)⟩⟩,
    ⟨.polynomial 40,[50],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[115, 114, 32, 46, 45, 44, 43],⟨areaIndex (0,2,9),true,(15783/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[1, 12, 47, 46, 45, 44],⟨areaIndex (0,3,9),true,(153913/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[13, 64, 48, 47, 46, 45],⟨areaIndex (0,8,9),false,(285753/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[55, 26, 49, 48, 47, 46],⟨areaIndex (3,5,9),false,(600573/1000000)⟩⟩, ⟨.polynomial 41,[112, 26, 23],⟨areaIndex (0,4,5),true,(356823/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(356823/1000000)⟩, ⟨areaIndex (3,5,9),false,(600573/1000000)⟩, ⟨areaIndex (0,8,9),false,(285753/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(153913/1000000)⟩, ⟨areaIndex (0,2,9),true,(15783/100000)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩,
    ⟨areaIndex (2,8,9),true,(1653/10000)⟩, ⟨areaIndex (2,4,9),true,(72597/500000)⟩, ⟨areaIndex (4,5,9),true,(64773/250000)⟩,
    ⟨areaIndex (2,7,9),true,(144803/1000000)⟩, ⟨areaIndex (2,8,9),true,(17629/125000)⟩, ⟨areaIndex (2,4,8),true,(152029/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 0,[67, 13, 77],⟨areaIndex (0,4,9),false,(109083/250000)⟩⟩, ⟨.polynomial 42,[113, 105, 21],⟨areaIndex (0,4,9),true,(333199/1000000)⟩⟩,
    ⟨.polynomial 42,[1, 114, 106],⟨areaIndex (4,7,9),false,(62583/250000)⟩⟩, ⟨.polynomial 1,[68, 42, 107],⟨areaIndex (5,7,9),false,(92761/200000)⟩⟩,
    ⟨.polynomial 43,[109, 108, 21],⟨areaIndex (0,6,9),true,(147791/500000)⟩⟩, ⟨.polynomial 2,[105, 38, 88],⟨areaIndex (2,3,5),true,(153431/500000)⟩⟩,
    ⟨.polynomial 3,[64, 29, 32],⟨areaIndex (2,6,9),false,(55447/100000)⟩⟩, ⟨.polynomial 44,[97, 16, 24],⟨areaIndex (2,6,9),true,(69477/200000)⟩⟩,
    ⟨.polynomial 45,[32, 27, 84],⟨areaIndex (4,5,7),true,(314037/1000000)⟩⟩, ⟨.polynomial 4,[17, 86, 80],⟨areaIndex (4,5,8),true,(111273/250000)⟩⟩,
    ⟨.polynomial 46,[30, 87, 79],⟨areaIndex (4,7,8),true,(333199/1000000)⟩⟩, ⟨.polynomial 47,[87, 86, 29],⟨areaIndex (5,7,8),true,(37469/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(37469/125000)⟩, ⟨areaIndex (4,7,8),true,(333199/1000000)⟩, ⟨areaIndex (4,5,8),true,(111273/250000)⟩,
    ⟨areaIndex (4,5,7),true,(314037/1000000)⟩, ⟨areaIndex (2,6,9),true,(69477/200000)⟩, ⟨areaIndex (2,6,9),false,(55447/100000)⟩,
    ⟨areaIndex (2,3,5),true,(153431/500000)⟩, ⟨areaIndex (0,6,9),true,(147791/500000)⟩, ⟨areaIndex (5,7,9),false,(92761/200000)⟩,
    ⟨areaIndex (4,7,9),false,(62583/250000)⟩, ⟨areaIndex (0,4,9),true,(333199/1000000)⟩, ⟨areaIndex (0,4,9),false,(109083/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 48,[88, 38, 29],⟨areaIndex (5,7,9),true,(74587/250000)⟩⟩, ⟨.polynomial 49,[132, 117, 17, 125, 12],⟨areaIndex (0,2,7),true,(46553/500000)⟩⟩,
    ⟨.polynomial 6,[131, 120, 18, 123, 78],⟨areaIndex (0,2,5),true,(108113/1000000)⟩⟩, ⟨.polynomial 50,[20, 119, 18, 127, 14],⟨areaIndex (0,3,7),true,(1187/10000)⟩⟩,
    ⟨.polynomial 7,[16, 120, 128, 122, 15],⟨areaIndex (0,5,7),true,(55993/250000)⟩⟩, ⟨.polynomial 51,[128, 123, 16, 83, 19],⟨areaIndex (0,4,5),true,(435737/1000000)⟩⟩,
    ⟨.polynomial 8,[130, 31, 129, 122, 17],⟨areaIndex (0,7,8),true,(189723/1000000)⟩⟩, ⟨.polynomial 9,[139, 111, 4, 118, 81],⟨areaIndex (0,2,8),true,(14561/100000)⟩⟩,
    ⟨.polynomial 12,[14, 26, 119, 111, 79],⟨areaIndex (2,3,9),true,(64301/500000)⟩⟩, ⟨.polynomial 52,[122, 30, 0, 111, 14],⟨areaIndex (2,3,7),true,(2951/31250)⟩⟩,
    ⟨.polynomial 53,[123, 108, 121, 53, 85],⟨areaIndex (3,6,8),true,(5241/25000)⟩⟩, ⟨.polynomial 54,[5, 100, 21, 13, 90],⟨areaIndex (4,5,9),true,(65071/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(65071/250000)⟩, ⟨areaIndex (3,6,8),true,(5241/25000)⟩, ⟨areaIndex (2,3,7),true,(2951/31250)⟩,
    ⟨areaIndex (2,3,9),true,(64301/500000)⟩, ⟨areaIndex (0,2,8),true,(14561/100000)⟩, ⟨areaIndex (0,7,8),true,(189723/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(435737/1000000)⟩, ⟨areaIndex (0,5,7),true,(55993/250000)⟩, ⟨areaIndex (0,3,7),true,(1187/10000)⟩,
    ⟨areaIndex (0,2,5),true,(108113/1000000)⟩, ⟨areaIndex (0,2,7),true,(46553/500000)⟩, ⟨areaIndex (5,7,9),true,(74587/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 19,[7, 50, 130, 100, 20],⟨areaIndex (0,5,6),true,(185403/1000000)⟩⟩, ⟨.polynomial 20,[0, 96, 131, 100, 91],⟨areaIndex (5,6,9),true,(24981/250000)⟩⟩,
    ⟨.polynomial 21,[20, 0, 117, 110, 27],⟨areaIndex (2,5,6),true,(158523/1000000)⟩⟩, ⟨.polynomial 55,[124, 102, 0, 17, 86],⟨areaIndex (4,5,6),true,(15073/100000)⟩⟩,
    ⟨.polynomial 26,[140, 15, 132, 19, 25],⟨areaIndex (0,5,7),true,(45501/200000)⟩⟩, ⟨.polynomial 27,[124, 105, 119, 20, 73],⟨areaIndex (4,6,7),true,(116011/1000000)⟩⟩,
    ⟨.polynomial 28,[120, 18, 45, 106, 74],⟨areaIndex (6,7,8),true,(132281/1000000)⟩⟩, ⟨.polynomial 29,[121, 18, 40, 107, 75],⟨areaIndex (6,7,9),true,(3947/31250)⟩⟩,
    ⟨.polynomial 30,[12, 118, 143, 131, 92],⟨areaIndex (0,3,8),true,(161737/1000000)⟩⟩, ⟨.polynomial 31,[13, 21, 14, 125, 99],⟨areaIndex (2,7,8),true,(214199/1000000)⟩⟩,
    ⟨.polynomial 56,[1, 23, 15, 120, 101],⟨areaIndex (3,7,8),true,(147247/1000000)⟩⟩, ⟨.polynomial 32,[2, 112, 48, 121, 102],⟨areaIndex (3,8,9),true,(48081/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(48081/500000)⟩, ⟨areaIndex (3,7,8),true,(147247/1000000)⟩, ⟨areaIndex (2,7,8),true,(214199/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(161737/1000000)⟩, ⟨areaIndex (6,7,9),true,(3947/31250)⟩, ⟨areaIndex (6,7,8),true,(132281/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(116011/1000000)⟩, ⟨areaIndex (0,5,7),true,(45501/200000)⟩, ⟨areaIndex (4,5,6),true,(15073/100000)⟩,
    ⟨areaIndex (2,5,6),true,(158523/1000000)⟩, ⟨areaIndex (5,6,9),true,(24981/250000)⟩, ⟨areaIndex (0,5,6),true,(185403/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 57,[34, 23, 140, 12, 101],⟨areaIndex (4,7,9),true,(42653/250000)⟩⟩, ⟨.polynomial 37,[35, 108, 143, 114, 79],⟨areaIndex (0,8,9),true,(202333/1000000)⟩⟩,
    ⟨.polynomial 37,[36, 109, 144, 115, 40],⟨areaIndex (4,5,9),true,(334307/1000000)⟩⟩, ⟨.polynomial 58,[37, 109, 34, 116, 41],⟨areaIndex (4,6,9),true,(1279/6250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[160, 159, 20, 91, 90, 89, 88],⟨areaIndex (0,2,9),true,(6323/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 108, 92, 91, 90, 89],⟨areaIndex (0,8,9),false,(17853/62500)⟩⟩,
    ⟨.polynomial 59,[28, 154, 137],⟨areaIndex (0,2,4),true,(139553/500000)⟩⟩, ⟨.polynomial 60,[27, 14, 126],⟨areaIndex (0,3,5),true,(87841/200000)⟩⟩,
    ⟨.polynomial 0,[111, 6, 121],⟨areaIndex (0,4,9),false,(430133/1000000)⟩⟩, ⟨.polynomial 42,[157, 149, 8],⟨areaIndex (0,4,9),true,(89153/250000)⟩⟩,
    ⟨.polynomial 42,[1, 158, 150],⟨areaIndex (4,7,9),false,(244133/1000000)⟩⟩, ⟨.polynomial 61,[18, 28, 35],⟨areaIndex (0,5,8),true,(35849/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(35849/50000)⟩, ⟨areaIndex (4,7,9),false,(244133/1000000)⟩, ⟨areaIndex (0,4,9),true,(89153/250000)⟩,
    ⟨areaIndex (0,4,9),false,(430133/1000000)⟩, ⟨areaIndex (0,3,5),true,(87841/200000)⟩, ⟨areaIndex (0,2,4),true,(139553/500000)⟩,
    ⟨areaIndex (0,8,9),false,(17853/62500)⟩, ⟨areaIndex (0,2,9),true,(6323/40000)⟩, ⟨areaIndex (4,6,9),true,(1279/6250)⟩,
    ⟨areaIndex (4,5,9),true,(334307/1000000)⟩, ⟨areaIndex (0,8,9),true,(202333/1000000)⟩, ⟨areaIndex (4,7,9),true,(42653/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 61,[114, 29, 36],⟨areaIndex (0,5,7),false,(328991/1000000)⟩⟩, ⟨.polynomial 61,[115, 20, 30],⟨areaIndex (5,7,8),false,(200619/500000)⟩⟩,
    ⟨.polynomial 43,[155, 154, 18],⟨areaIndex (0,6,9),true,(19519/62500)⟩⟩, ⟨.polynomial 2,[113, 29, 134],⟨areaIndex (2,5,7),false,(81217/250000)⟩⟩,
    ⟨.polynomial 62,[147, 142, 22],⟨areaIndex (2,4,6),true,(302011/1000000)⟩⟩, ⟨.polynomial 3,[111, 45, 27],⟨areaIndex (2,5,6),false,(43033/125000)⟩⟩,
    ⟨.polynomial 63,[139, 18, 131],⟨areaIndex (3,4,8),true,(141081/500000)⟩⟩, ⟨.polynomial 64,[139, 32, 130],⟨areaIndex (3,5,8),true,(9891/25000)⟩⟩,
    ⟨.polynomial 45,[28, 26, 132],⟨areaIndex (4,5,7),true,(359741/1000000)⟩⟩, ⟨.polynomial 4,[18, 134, 128],⟨areaIndex (4,5,8),true,(520307/1000000)⟩⟩,
    ⟨.polynomial 65,[18, 135, 128],⟨areaIndex (4,6,8),true,(4883/12500)⟩⟩, ⟨.polynomial 47,[135, 134, 28],⟨areaIndex (5,7,8),true,(318281/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(318281/1000000)⟩, ⟨areaIndex (4,6,8),true,(4883/12500)⟩, ⟨areaIndex (4,5,8),true,(520307/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(359741/1000000)⟩, ⟨areaIndex (3,5,8),true,(9891/25000)⟩, ⟨areaIndex (3,4,8),true,(141081/500000)⟩,
    ⟨areaIndex (2,5,6),false,(43033/125000)⟩, ⟨areaIndex (2,4,6),true,(302011/1000000)⟩, ⟨areaIndex (2,5,7),false,(81217/250000)⟩,
    ⟨areaIndex (0,6,9),true,(19519/62500)⟩, ⟨areaIndex (5,7,8),false,(200619/500000)⟩, ⟨areaIndex (0,5,7),false,(328991/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 47,[10, 136, 135],⟨areaIndex (6,7,8),false,(107619/500000)⟩⟩, ⟨.polynomial 48,[137, 35, 29],⟨areaIndex (5,7,9),true,(79807/250000)⟩⟩,
    ⟨.polynomial 49,[19, 166, 21, 174, 17],⟨areaIndex (0,2,7),true,(94523/1000000)⟩⟩, ⟨.polynomial 6,[180, 169, 22, 172, 127],⟨areaIndex (0,2,5),true,(6759/62500)⟩⟩,
    ⟨.polynomial 66,[20, 26, 31, 170, 130],⟨areaIndex (0,3,9),true,(245717/1000000)⟩⟩, ⟨.polynomial 7,[47, 169, 177, 171, 20],⟨areaIndex (0,5,7),true,(122131/500000)⟩⟩,
    ⟨.polynomial 8,[178, 28, 177, 170, 21],⟨areaIndex (0,7,8),true,(96899/500000)⟩⟩, ⟨.polynomial 9,[187, 159, 3, 166, 129],⟨areaIndex (0,2,8),true,(9101/62500)⟩⟩,
    ⟨.polynomial 18,[24, 139, 174, 12, 134],⟨areaIndex (3,5,9),true,(385379/1000000)⟩⟩, ⟨.polynomial 67,[3, 144, 21, 145, 19],⟨areaIndex (0,5,6),true,(222799/1000000)⟩⟩,
    ⟨.polynomial 68,[13, 145, 12, 146, 20],⟨areaIndex (4,5,6),true,(203979/1000000)⟩⟩, ⟨.polynomial 69,[18, 147, 161, 0, 17],⟨areaIndex (4,6,7),true,(8543/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(8543/62500)⟩, ⟨areaIndex (4,5,6),true,(203979/1000000)⟩, ⟨areaIndex (0,5,6),true,(222799/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(385379/1000000)⟩, ⟨areaIndex (0,2,8),true,(9101/62500)⟩, ⟨areaIndex (0,7,8),true,(96899/500000)⟩,
    ⟨areaIndex (0,5,7),true,(122131/500000)⟩, ⟨areaIndex (0,3,9),true,(245717/1000000)⟩, ⟨areaIndex (0,2,5),true,(6759/62500)⟩,
    ⟨areaIndex (0,2,7),true,(94523/1000000)⟩, ⟨areaIndex (5,7,9),true,(79807/250000)⟩, ⟨areaIndex (6,7,8),false,(107619/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 70,[0, 147, 13, 148, 11],⟨areaIndex (4,5,6),true,(227847/1000000)⟩⟩, ⟨.polynomial 71,[10, 149, 7, 163, 21],⟨areaIndex (0,6,7),true,(12123/125000)⟩⟩,
    ⟨.polynomial 72,[0, 39, 7, 155, 13],⟨areaIndex (0,3,7),true,(37521/250000)⟩⟩, ⟨.polynomial 26,[187, 13, 179, 18, 28],⟨areaIndex (0,5,7),true,(129323/500000)⟩⟩,
    ⟨.polynomial 26,[27, 29, 188, 14, 180],⟨areaIndex (4,5,7),false,(272201/500000)⟩⟩, ⟨.polynomial 73,[167, 42, 43, 158, 16],⟨areaIndex (2,3,7),true,(156173/1000000)⟩⟩,
    ⟨.polynomial 28,[168, 18, 44, 154, 17],⟨areaIndex (2,5,7),true,(230073/1000000)⟩⟩, ⟨.polynomial 30,[11, 24, 190, 178, 139],⟨areaIndex (0,3,8),true,(162447/1000000)⟩⟩,
    ⟨.polynomial 74,[0, 20, 13, 24, 146],⟨areaIndex (3,7,8),true,(39213/250000)⟩⟩, ⟨.polynomial 75,[16, 19, 185, 12, 146],⟨areaIndex (3,7,9),true,(157727/1000000)⟩⟩,
    ⟨.polynomial 37,[36, 153, 188, 159, 124],⟨areaIndex (0,8,9),true,(6467/31250)⟩⟩, ⟨.polynomial 58,[37, 153, 32, 160, 41],⟨areaIndex (4,6,9),true,(108891/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(108891/500000)⟩, ⟨areaIndex (0,8,9),true,(6467/31250)⟩, ⟨areaIndex (3,7,9),true,(157727/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(39213/250000)⟩, ⟨areaIndex (0,3,8),true,(162447/1000000)⟩, ⟨areaIndex (2,5,7),true,(230073/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(156173/1000000)⟩, ⟨areaIndex (4,5,7),false,(272201/500000)⟩, ⟨areaIndex (0,5,7),true,(129323/500000)⟩,
    ⟨areaIndex (0,3,7),true,(37521/250000)⟩, ⟨areaIndex (0,6,7),true,(12123/125000)⟩, ⟨areaIndex (4,5,6),true,(227847/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[204, 41, 16, 135, 134, 133, 132],⟨areaIndex (0,2,9),true,(79053/500000)⟩⟩, ⟨.polynomial 59,[22, 197, 180],⟨areaIndex (0,2,4),true,(280523/1000000)⟩⟩,
    ⟨.polynomial 60,[11, 10, 169],⟨areaIndex (0,3,5),true,(50173/100000)⟩⟩, ⟨.polynomial 41,[200, 17, 14],⟨areaIndex (0,4,5),true,(271823/500000)⟩⟩,
    ⟨.polynomial 0,[155, 5, 165],⟨areaIndex (0,4,9),false,(212761/500000)⟩⟩, ⟨.polynomial 42,[0, 201, 193],⟨areaIndex (4,7,9),false,(119761/500000)⟩⟩,
    ⟨.polynomial 76,[156, 20, 165],⟨areaIndex (0,6,8),false,(502667/1000000)⟩⟩, ⟨.polynomial 61,[15, 24, 31],⟨areaIndex (0,5,8),true,(30829/40000)⟩⟩,
    ⟨.polynomial 61,[158, 25, 32],⟨areaIndex (0,5,7),false,(306387/1000000)⟩⟩, ⟨.polynomial 61,[159, 17, 26],⟨areaIndex (5,7,8),false,(183011/500000)⟩⟩,
    ⟨.polynomial 2,[156, 15, 177],⟨areaIndex (2,3,7),false,(189227/1000000)⟩⟩, ⟨.polynomial 2,[157, 17, 178],⟨areaIndex (2,5,7),false,(263127/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(263127/1000000)⟩, ⟨areaIndex (2,3,7),false,(189227/1000000)⟩, ⟨areaIndex (5,7,8),false,(183011/500000)⟩,
    ⟨areaIndex (0,5,7),false,(306387/1000000)⟩, ⟨areaIndex (0,5,8),true,(30829/40000)⟩, ⟨areaIndex (0,6,8),false,(502667/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(119761/500000)⟩, ⟨areaIndex (0,4,9),false,(212761/500000)⟩, ⟨areaIndex (0,4,5),true,(271823/500000)⟩,
    ⟨areaIndex (0,3,5),true,(50173/100000)⟩, ⟨areaIndex (0,2,4),true,(280523/1000000)⟩, ⟨areaIndex (0,2,9),true,(79053/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 45,[23, 24, 172],⟨areaIndex (4,5,7),true,(91507/200000)⟩⟩, ⟨.polynomial 45,[20, 25, 173],⟨areaIndex (4,5,6),false,(157357/500000)⟩⟩,
    ⟨.polynomial 65,[14, 175, 168],⟨areaIndex (4,6,8),true,(201891/500000)⟩⟩, ⟨.polynomial 47,[5, 175, 174],⟨areaIndex (6,7,8),false,(90011/500000)⟩⟩,
    ⟨.polynomial 49,[14, 204, 15, 212, 11],⟨areaIndex (0,2,7),true,(11983/125000)⟩⟩, ⟨.polynomial 77,[14, 212, 21, 13, 167],⟨areaIndex (0,3,4),true,(133333/250000)⟩⟩,
    ⟨.polynomial 50,[0, 206, 37, 214, 13],⟨areaIndex (0,3,7),true,(34053/200000)⟩⟩, ⟨.polynomial 7,[15, 207, 215, 209, 14],⟨areaIndex (0,5,7),true,(270493/1000000)⟩⟩,
    ⟨.polynomial 8,[216, 21, 215, 208, 15],⟨areaIndex (0,7,8),true,(39381/200000)⟩⟩, ⟨.polynomial 78,[12, 14, 35, 0, 13],⟨areaIndex (0,6,7),false,(28581/200000)⟩⟩,
    ⟨.polynomial 70,[8, 6, 7, 182, 181],⟨areaIndex (4,6,7),false,(205417/1000000)⟩⟩, ⟨.polynomial 79,[6, 188, 4, 197, 12],⟨areaIndex (0,6,7),true,(26159/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(26159/200000)⟩, ⟨areaIndex (4,6,7),false,(205417/1000000)⟩, ⟨areaIndex (0,6,7),false,(28581/200000)⟩,
    ⟨areaIndex (0,7,8),true,(39381/200000)⟩, ⟨areaIndex (0,5,7),true,(270493/1000000)⟩, ⟨areaIndex (0,3,7),true,(34053/200000)⟩,
    ⟨areaIndex (0,3,4),true,(133333/250000)⟩, ⟨areaIndex (0,2,7),true,(11983/125000)⟩, ⟨areaIndex (6,7,8),false,(90011/500000)⟩,
    ⟨areaIndex (4,6,8),true,(201891/500000)⟩, ⟨areaIndex (4,5,6),false,(157357/500000)⟩, ⟨areaIndex (4,5,7),true,(91507/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 79,[2, 13, 7, 189, 198],⟨areaIndex (0,3,7),false,(38981/200000)⟩⟩, ⟨.polynomial 80,[221, 199, 1, 204, 2],⟨areaIndex (0,2,7),true,(2533/25000)⟩⟩,
    ⟨.polynomial 71,[0, 186, 6, 200, 14],⟨areaIndex (0,6,7),true,(65707/500000)⟩⟩, ⟨.polynomial 71,[5, 15, 1, 187, 201],⟨areaIndex (0,5,7),false,(60601/200000)⟩⟩,
    ⟨.polynomial 81,[9, 15, 224, 195, 0],⟨areaIndex (3,4,7),true,(142821/500000)⟩⟩, ⟨.polynomial 82,[225, 31, 217, 0, 23],⟨areaIndex (0,3,7),true,(43037/250000)⟩⟩,
    ⟨.polynomial 83,[0, 190, 3, 197, 2],⟨areaIndex (3,6,7),true,(9317/100000)⟩⟩, ⟨.polynomial 72,[4, 34, 10, 0, 15],⟨areaIndex (0,3,7),true,(216407/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(216407/1000000)⟩, ⟨areaIndex (3,6,7),true,(9317/100000)⟩, ⟨areaIndex (0,3,7),true,(43037/250000)⟩,
    ⟨areaIndex (3,4,7),true,(142821/500000)⟩, ⟨areaIndex (0,5,7),false,(60601/200000)⟩, ⟨areaIndex (0,6,7),true,(65707/500000)⟩,
    ⟨areaIndex (0,2,7),true,(2533/25000)⟩, ⟨areaIndex (0,3,7),false,(38981/200000)⟩] ++ state12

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
  exact false_of_endpoints (l := 0) (u := 7)
    (index := areaIndex (0,3,7)) (low := (216407/1000000)) (high := (38981/200000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmmppmpmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
