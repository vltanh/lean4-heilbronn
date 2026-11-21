module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmmppmpp

/-! Scalar-area row `rppppmmmppmpp` of the six-contact IIRR proof. -/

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


namespace rppppmmmppmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,5,9),false,(5765977193/8635000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(279/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(279/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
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
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC061 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (2,3,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,5,9) 6)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,2,5,1,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨2,0,3,5,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨3,2,4,6,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,0,3,1,6⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨4,2,3,5,1⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨5,0,2,3,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨5,0,2,7,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨5,0,3,8,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨5,0,4,6,7⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨5,0,4,7,9⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨5,0,6,8,9⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨5,2,6,7,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨7,0,2,5,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨7,2,5,6,9⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨8,2,3,4,9⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨9,0,2,5,7⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def terms51 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply signed_clause hs terms51 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).2
  change 11*sarea (W 0) (W 9) (W 9) ≤ max (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + max (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + max (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 0) (W 9) (W 8) ≤ 3*sarea (W 0) (W 9) (W 8) := by
    have hd : sarea (W 0) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms52 : SignedPoly := [(3,[(2,8,3)]), (5,[(2,8,4)]), (-11,[(2,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply signed_clause hs terms52 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 8)).2
  change 11*sarea (W 2) (W 8) (W 9) ≤ max (3*sarea (W 2) (W 8) (W 3)) (5*sarea (W 2) (W 8) (W 3)) + max (3*sarea (W 2) (W 8) (W 4)) (5*sarea (W 2) (W 8) (W 4)) + max (3*sarea (W 2) (W 8) (W 8)) (5*sarea (W 2) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 8) (W 3) ≤ 3*sarea (W 2) (W 8) (W 3) := by
    have hd : sarea (W 2) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 8) (W 4) ≤ 5*sarea (W 2) (W 8) (W 4) := by
    have hd : 0 < sarea (W 2) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (2,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel53 : Relation := (.fan (0,3,5) 7)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.fan (0,4,6) 7)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.fan (0,4,8) 9)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (2,4,6) 7)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.fan (2,5,8) 6)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (2,6,9) 7)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.fan (3,4,5) 6)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.fan (3,5,8) 6)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.fan (4,5,7) 6)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.fan (4,6,8) 9)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (5,7,8) 6)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.fan (5,7,9) 6)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨2,3,4,6,8⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨5,0,2,4,9⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨5,2,4,6,7⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨6,2,3,4,7⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨6,4,5,7,8⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.fan (2,6,8) 7)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨5,0,2,6,9⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨6,2,4,5,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨7,0,2,6,8⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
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
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    clause51_holds p hs,
    clause52_holds p hs,
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[20, 64, 35],⟨areaIndex (0,4,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[21, 69, 64],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[19, 61, 27],⟨areaIndex (0,5,7),false,(352543/1000000)⟩⟩, ⟨.polynomial 2,[20, 66, 62],⟨areaIndex (5,7,9),false,(538543/1000000)⟩⟩,
    ⟨.polynomial 3,[18, 60, 44],⟨areaIndex (2,5,7),false,(3263/10000)⟩⟩, ⟨.polynomial 4,[14, 56, 32],⟨areaIndex (2,6,9),false,(605573/1000000)⟩⟩,
    ⟨.polynomial 5,[10, 36, 30],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 6,[85, 77, 83, 81, 28],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 7,[86, 69, 85, 80, 30],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩, ⟨.polynomial 8,[85, 70, 0, 74, 25],⟨areaIndex (0,2,5),true,(103161/1000000)⟩⟩,
    ⟨.polynomial 9,[81, 70, 78, 74, 9],⟨areaIndex (0,5,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 10,[79, 73, 78, 0, 31],⟨areaIndex (0,7,8),true,(132503/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(132503/1000000)⟩, ⟨areaIndex (0,5,7),true,(128181/1000000)⟩, ⟨areaIndex (0,2,5),true,(103161/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(3713/31250)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (2,6,9),false,(605573/1000000)⟩, ⟨areaIndex (2,5,7),false,(3263/10000)⟩, ⟨areaIndex (5,7,9),false,(538543/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(352543/1000000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩, ⟨areaIndex (0,4,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[80, 73, 78, 1, 32],⟨areaIndex (0,7,9),true,(6313/62500)⟩⟩, ⟨.polynomial 12,[91, 63, 3, 68, 27],⟨areaIndex (0,2,8),true,(18089/125000)⟩⟩,
    ⟨.polynomial 13,[92, 63, 4, 68, 28],⟨areaIndex (0,2,9),true,(18089/125000)⟩⟩, ⟨.polynomial 14,[73, 67, 70, 68, 25],⟨areaIndex (2,3,4),true,(19857/125000)⟩⟩,
    ⟨.polynomial 15,[74, 62, 71, 65, 26],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩, ⟨.polynomial 16,[68, 64, 66, 65, 11],⟨areaIndex (2,5,7),true,(60431/500000)⟩⟩,
    ⟨.polynomial 17,[75, 61, 73, 62, 33],⟨areaIndex (3,6,8),true,(186137/1000000)⟩⟩, ⟨.polynomial 18,[11, 64, 89, 3, 31],⟨areaIndex (0,3,4),true,(26631/125000)⟩⟩,
    ⟨.polynomial 19,[12, 54, 88, 73, 40],⟨areaIndex (2,4,7),true,(34691/250000)⟩⟩, ⟨.polynomial 20,[1, 53, 90, 66, 40],⟨areaIndex (3,4,6),true,(260779/1000000)⟩⟩,
    ⟨.polynomial 21,[93, 54, 91, 58, 41],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩, ⟨.polynomial 22,[76, 68, 38, 28, 35],⟨areaIndex (3,4,5),true,(380429/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(380429/1000000)⟩, ⟨areaIndex (4,5,6),true,(110559/1000000)⟩, ⟨areaIndex (3,4,6),true,(260779/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(34691/250000)⟩, ⟨areaIndex (0,3,4),true,(26631/125000)⟩, ⟨areaIndex (3,6,8),true,(186137/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(60431/500000)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (2,3,4),true,(19857/125000)⟩,
    ⟨areaIndex (0,2,9),true,(18089/125000)⟩, ⟨areaIndex (0,2,8),true,(18089/125000)⟩, ⟨areaIndex (0,7,9),true,(6313/62500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[0, 54, 66, 57, 32],⟨areaIndex (4,5,9),true,(44961/250000)⟩⟩, ⟨.polynomial 24,[15, 63, 86, 83, 34],⟨areaIndex (0,3,5),true,(280969/1000000)⟩⟩,
    ⟨.polynomial 25,[16, 51, 87, 8, 35],⟨areaIndex (0,5,7),true,(35581/250000)⟩⟩, ⟨.polynomial 26,[45, 34, 1, 51, 88],⟨areaIndex (3,5,8),false,(749851/1000000)⟩⟩,
    ⟨.polynomial 27,[99, 57, 1, 5, 26],⟨areaIndex (0,5,6),true,(140591/1000000)⟩⟩, ⟨.polynomial 28,[100, 57, 0, 62, 47],⟨areaIndex (4,5,6),true,(63391/500000)⟩⟩,
    ⟨.polynomial 29,[101, 55, 3, 5, 47],⟨areaIndex (4,5,7),true,(151283/500000)⟩⟩, ⟨.polynomial 30,[4, 58, 92, 60, 27],⟨areaIndex (0,5,6),true,(144423/1000000)⟩⟩,
    ⟨.polynomial 31,[0, 56, 93, 60, 50],⟨areaIndex (5,6,9),true,(95267/1000000)⟩⟩, ⟨.polynomial 32,[15, 0, 82, 62, 29],⟨areaIndex (2,5,6),true,(5649/40000)⟩⟩,
    ⟨.polynomial 33,[109, 59, 21, 16, 31],⟨areaIndex (2,7,9),true,(27057/250000)⟩⟩, ⟨.polynomial 34,[14, 64, 83, 4, 30],⟨areaIndex (4,6,7),true,(25157/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(25157/200000)⟩, ⟨areaIndex (2,7,9),true,(27057/250000)⟩, ⟨areaIndex (2,5,6),true,(5649/40000)⟩,
    ⟨areaIndex (5,6,9),true,(95267/1000000)⟩, ⟨areaIndex (0,5,6),true,(144423/1000000)⟩, ⟨areaIndex (4,5,7),true,(151283/500000)⟩,
    ⟨areaIndex (4,5,6),true,(63391/500000)⟩, ⟨areaIndex (0,5,6),true,(140591/1000000)⟩, ⟨areaIndex (3,5,8),false,(749851/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(35581/250000)⟩, ⟨areaIndex (0,3,5),true,(280969/1000000)⟩, ⟨areaIndex (4,5,9),true,(44961/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[15, 62, 18, 67, 34],⟨areaIndex (2,7,8),true,(63429/500000)⟩⟩, ⟨.polynomial 36,[85, 63, 0, 66, 32],⟨areaIndex (6,7,8),true,(4627/40000)⟩⟩,
    ⟨.polynomial 37,[86, 63, 3, 67, 33],⟨areaIndex (6,7,9),true,(22073/200000)⟩⟩, ⟨.polynomial 38,[25, 78, 101, 94, 49],⟨areaIndex (0,3,8),true,(23411/200000)⟩⟩,
    ⟨.polynomial 39,[0, 73, 102, 83, 12],⟨areaIndex (0,4,8),true,(75443/250000)⟩⟩, ⟨.polynomial 40,[0, 65, 103, 71, 45],⟨areaIndex (0,8,9),true,(140709/1000000)⟩⟩,
    ⟨.polynomial 41,[97, 75, 92, 85, 14],⟨areaIndex (2,4,8),true,(146411/500000)⟩⟩, ⟨.polynomial 42,[54, 49, 98, 73, 86],⟨areaIndex (2,8,9),false,(165121/500000)⟩⟩,
    ⟨.polynomial 43,[1, 68, 94, 74, 48],⟨areaIndex (2,8,9),true,(27889/200000)⟩⟩, ⟨.polynomial 44,[88, 68, 26, 75, 51],⟨areaIndex (4,6,8),true,(139541/500000)⟩⟩,
    ⟨.polynomial 45,[31, 84, 107, 29, 55],⟨areaIndex (0,3,9),true,(139519/1000000)⟩⟩, ⟨.polynomial 46,[32, 72, 34, 96, 64],⟨areaIndex (2,7,9),true,(76237/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(76237/500000)⟩, ⟨areaIndex (0,3,9),true,(139519/1000000)⟩, ⟨areaIndex (4,6,8),true,(139541/500000)⟩,
    ⟨areaIndex (2,8,9),true,(27889/200000)⟩, ⟨areaIndex (2,8,9),false,(165121/500000)⟩, ⟨areaIndex (2,4,8),true,(146411/500000)⟩,
    ⟨areaIndex (0,8,9),true,(140709/1000000)⟩, ⟨areaIndex (0,4,8),true,(75443/250000)⟩, ⟨areaIndex (0,3,8),true,(23411/200000)⟩,
    ⟨areaIndex (6,7,9),true,(22073/200000)⟩, ⟨areaIndex (6,7,8),true,(4627/40000)⟩, ⟨areaIndex (2,7,8),true,(63429/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 47,[1, 78, 6, 90, 54],⟨areaIndex (0,4,9),true,(21017/125000)⟩⟩, ⟨.polynomial 48,[0, 73, 110, 79, 42],⟨areaIndex (0,8,9),true,(169819/1000000)⟩⟩,
    ⟨.polynomial 49,[33, 80, 5, 92, 56],⟨areaIndex (2,4,9),true,(144241/1000000)⟩⟩, ⟨.polynomial 50,[0, 75, 100, 81, 44],⟨areaIndex (2,8,9),true,(20639/125000)⟩⟩,
    ⟨.polynomial 50,[1, 76, 101, 82, 8],⟨areaIndex (4,5,9),true,(118029/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[126, 121, 41, 56, 55, 54, 53],⟨areaIndex (0,7,9),true,(103773/1000000)⟩⟩,
    ⟨.polynomial 51,[7, 4],⟨areaIndex (0,4,9),true,(92801/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[110, 66, 58, 57, 56, 55],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩,
    ⟨.polynomial 52,[111, 4],⟨areaIndex (2,4,8),true,(209523/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[35, 11, 60, 59, 58, 57],⟨areaIndex (4,6,9),true,(73617/500000)⟩⟩,
    ⟨.polynomial 53,[131, 31, 98],⟨areaIndex (0,3,5),true,(82081/250000)⟩⟩, ⟨.polynomial 0,[79, 27, 29],⟨areaIndex (0,4,6),false,(15181/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(15181/31250)⟩, ⟨areaIndex (0,3,5),true,(82081/250000)⟩, ⟨areaIndex (4,6,9),true,(73617/500000)⟩,
    ⟨areaIndex (2,4,8),true,(209523/500000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (0,4,9),true,(92801/500000)⟩,
    ⟨areaIndex (0,7,9),true,(103773/1000000)⟩, ⟨areaIndex (4,5,9),true,(118029/500000)⟩, ⟨areaIndex (2,8,9),true,(20639/125000)⟩,
    ⟨areaIndex (2,4,9),true,(144241/1000000)⟩, ⟨areaIndex (0,8,9),true,(169819/1000000)⟩, ⟨areaIndex (0,4,9),true,(21017/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 1,[80, 128, 33],⟨areaIndex (4,5,7),false,(521673/1000000)⟩⟩, ⟨.polynomial 54,[129, 121, 25],⟨areaIndex (0,4,6),true,(62357/200000)⟩⟩,
    ⟨.polynomial 55,[7, 12, 92],⟨areaIndex (0,4,8),true,(448421/1000000)⟩⟩, ⟨.polynomial 2,[80, 36, 9],⟨areaIndex (5,7,9),false,(239223/500000)⟩⟩,
    ⟨.polynomial 3,[120, 46, 104],⟨areaIndex (2,3,5),true,(153431/500000)⟩⟩, ⟨.polynomial 56,[44, 113, 29],⟨areaIndex (2,4,6),true,(357549/1000000)⟩⟩,
    ⟨.polynomial 57,[76, 32, 94],⟨areaIndex (2,6,8),false,(26483/40000)⟩⟩, ⟨.polynomial 4,[76, 33, 34],⟨areaIndex (2,6,9),false,(555081/1000000)⟩⟩,
    ⟨.polynomial 58,[116, 20, 29],⟨areaIndex (2,6,9),true,(355839/1000000)⟩⟩, ⟨.polynomial 59,[47, 110, 39],⟨areaIndex (3,4,5),true,(480561/1000000)⟩⟩,
    ⟨.polynomial 60,[111, 51, 98],⟨areaIndex (3,5,8),true,(372137/1000000)⟩⟩, ⟨.polynomial 61,[41, 35, 100],⟨areaIndex (4,5,7),true,(345567/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(345567/1000000)⟩, ⟨areaIndex (3,5,8),true,(372137/1000000)⟩, ⟨areaIndex (3,4,5),true,(480561/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(355839/1000000)⟩, ⟨areaIndex (2,6,9),false,(555081/1000000)⟩, ⟨areaIndex (2,6,8),false,(26483/40000)⟩,
    ⟨areaIndex (2,4,6),true,(357549/1000000)⟩, ⟨areaIndex (2,3,5),true,(153431/500000)⟩, ⟨areaIndex (5,7,9),false,(239223/500000)⟩,
    ⟨areaIndex (0,4,8),true,(448421/1000000)⟩, ⟨areaIndex (0,4,6),true,(62357/200000)⟩, ⟨areaIndex (4,5,7),false,(521673/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 61,[11, 36, 101],⟨areaIndex (4,5,6),false,(37861/125000)⟩⟩, ⟨.polynomial 5,[20, 103, 97],⟨areaIndex (4,5,8),true,(211029/500000)⟩⟩,
    ⟨.polynomial 62,[16, 104, 97],⟨areaIndex (4,6,8),true,(166617/500000)⟩⟩, ⟨.polynomial 63,[104, 103, 37],⟨areaIndex (5,7,8),true,(12067/40000)⟩⟩,
    ⟨.polynomial 64,[105, 43, 37],⟨areaIndex (5,7,9),true,(37329/125000)⟩⟩, ⟨.polynomial 65,[67, 14, 63, 148, 95],⟨areaIndex (0,2,4),true,(7169/40000)⟩⟩,
    ⟨.polynomial 8,[154, 139, 63, 143, 94],⟨areaIndex (0,2,5),true,(6653/62500)⟩⟩, ⟨.polynomial 9,[150, 139, 147, 47, 19],⟨areaIndex (0,5,7),true,(160507/1000000)⟩⟩,
    ⟨.polynomial 11,[148, 141, 25, 0, 100],⟨areaIndex (0,7,9),true,(62307/500000)⟩⟩, ⟨.polynomial 12,[159, 131, 2, 136, 95],⟨areaIndex (0,2,8),true,(36327/250000)⟩⟩,
    ⟨.polynomial 13,[160, 131, 3, 65, 96],⟨areaIndex (0,2,9),true,(73481/500000)⟩⟩, ⟨.polynomial 66,[140, 26, 138, 17, 16],⟨areaIndex (2,3,4),true,(22681/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(22681/100000)⟩, ⟨areaIndex (0,2,9),true,(73481/500000)⟩, ⟨areaIndex (0,2,8),true,(36327/250000)⟩,
    ⟨areaIndex (0,7,9),true,(62307/500000)⟩, ⟨areaIndex (0,5,7),true,(160507/1000000)⟩, ⟨areaIndex (0,2,5),true,(6653/62500)⟩,
    ⟨areaIndex (0,2,4),true,(7169/40000)⟩, ⟨areaIndex (5,7,9),true,(37329/125000)⟩, ⟨areaIndex (5,7,8),true,(12067/40000)⟩,
    ⟨areaIndex (4,6,8),true,(166617/500000)⟩, ⟨areaIndex (4,5,8),true,(211029/500000)⟩, ⟨areaIndex (4,5,6),false,(37861/125000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 15,[19, 32, 139, 133, 94],⟨areaIndex (2,3,9),true,(128537/1000000)⟩⟩, ⟨.polynomial 16,[51, 37, 134, 133, 17],⟨areaIndex (2,5,7),true,(155067/1000000)⟩⟩,
    ⟨.polynomial 18,[8, 131, 156, 2, 98],⟨areaIndex (0,3,4),true,(71133/250000)⟩⟩, ⟨.polynomial 19,[9, 15, 155, 140, 107],⟨areaIndex (2,4,7),true,(41769/250000)⟩⟩,
    ⟨.polynomial 20,[1, 120, 26, 133, 107],⟨areaIndex (3,4,6),true,(296701/1000000)⟩⟩, ⟨.polynomial 23,[19, 119, 131, 15, 97],⟨areaIndex (4,5,9),true,(30771/125000)⟩⟩,
    ⟨.polynomial 67,[11, 0, 161, 139, 107],⟨areaIndex (2,4,5),true,(700911/1000000)⟩⟩, ⟨.polynomial 25,[12, 14, 152, 5, 100],⟨areaIndex (0,5,7),true,(176111/1000000)⟩⟩,
    ⟨.polynomial 26,[33, 116, 153, 21, 110],⟨areaIndex (3,5,9),true,(352851/1000000)⟩⟩, ⟨.polynomial 27,[164, 122, 1, 63, 32],⟨areaIndex (0,5,6),true,(166521/1000000)⟩⟩,
    ⟨.polynomial 28,[165, 122, 0, 20, 112],⟨areaIndex (4,5,6),true,(164727/1000000)⟩⟩, ⟨.polynomial 68,[166, 19, 3, 21, 113],⟨areaIndex (4,5,7),true,(346613/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(346613/1000000)⟩, ⟨areaIndex (4,5,6),true,(164727/1000000)⟩, ⟨areaIndex (0,5,6),true,(166521/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(352851/1000000)⟩, ⟨areaIndex (0,5,7),true,(176111/1000000)⟩, ⟨areaIndex (2,4,5),true,(700911/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(30771/125000)⟩, ⟨areaIndex (3,4,6),true,(296701/1000000)⟩, ⟨areaIndex (2,4,7),true,(41769/250000)⟩,
    ⟨areaIndex (0,3,4),true,(71133/250000)⟩, ⟨areaIndex (2,5,7),true,(155067/1000000)⟩, ⟨areaIndex (2,3,9),true,(128537/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 30,[4, 63, 157, 125, 32],⟨areaIndex (0,5,6),true,(84983/500000)⟩⟩, ⟨.polynomial 31,[0, 121, 158, 125, 115],⟨areaIndex (5,6,9),true,(9817/100000)⟩⟩,
    ⟨.polynomial 69,[7, 127, 12, 3, 37],⟨areaIndex (2,5,6),true,(86959/500000)⟩⟩, ⟨.polynomial 70,[33, 136, 147, 10, 112],⟨areaIndex (4,6,7),true,(65473/500000)⟩⟩,
    ⟨.polynomial 71,[0, 128, 25, 129, 27],⟨areaIndex (6,7,8),true,(142523/1000000)⟩⟩, ⟨.polynomial 34,[13, 130, 149, 5, 96],⟨areaIndex (4,6,7),true,(18301/125000)⟩⟩,
    ⟨.polynomial 37,[150, 25, 54, 131, 97],⟨areaIndex (6,7,9),true,(128571/1000000)⟩⟩, ⟨.polynomial 45,[20, 10, 164, 18, 112],⟨areaIndex (0,3,9),true,(89101/500000)⟩⟩,
    ⟨.polynomial 46,[21, 27, 23, 153, 121],⟨areaIndex (2,7,9),true,(179933/1000000)⟩⟩, ⟨.polynomial 47,[1, 135, 55, 147, 111],⟨areaIndex (0,4,9),true,(52203/250000)⟩⟩,
    ⟨.polynomial 48,[0, 130, 167, 136, 99],⟨areaIndex (0,8,9),true,(177831/1000000)⟩⟩, ⟨.polynomial 49,[22, 137, 55, 149, 113],⟨areaIndex (2,4,9),true,(176189/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(176189/1000000)⟩, ⟨areaIndex (0,8,9),true,(177831/1000000)⟩, ⟨areaIndex (0,4,9),true,(52203/250000)⟩,
    ⟨areaIndex (2,7,9),true,(179933/1000000)⟩, ⟨areaIndex (0,3,9),true,(89101/500000)⟩, ⟨areaIndex (6,7,9),true,(128571/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(18301/125000)⟩, ⟨areaIndex (6,7,8),true,(142523/1000000)⟩, ⟨areaIndex (4,6,7),true,(65473/500000)⟩,
    ⟨areaIndex (2,5,6),true,(86959/500000)⟩, ⟨areaIndex (5,6,9),true,(9817/100000)⟩, ⟨areaIndex (0,5,6),true,(84983/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 50,[0, 132, 157, 138, 52],⟨areaIndex (4,5,9),true,(37439/125000)⟩⟩, ⟨.polynomial 72,[1, 132, 40, 139, 53],⟨areaIndex (4,6,9),true,(183119/1000000)⟩⟩,
    ⟨.polynomial 51,[6, 3],⟨areaIndex (0,4,9),true,(213619/1000000)⟩⟩, ⟨.polynomial 0,[131, 14, 16],⟨areaIndex (0,4,6),false,(13197/31250)⟩⟩,
    ⟨.polynomial 0,[132, 50, 17],⟨areaIndex (0,5,6),false,(56097/200000)⟩⟩, ⟨.polynomial 1,[133, 181, 21],⟨areaIndex (4,5,7),false,(243943/500000)⟩⟩,
    ⟨.polynomial 54,[182, 174, 12],⟨areaIndex (0,4,6),true,(41551/125000)⟩⟩, ⟨.polynomial 55,[4, 8, 145],⟨areaIndex (0,4,8),true,(9689/20000)⟩⟩,
    ⟨.polynomial 2,[133, 35, 39],⟨areaIndex (0,5,7),false,(301297/1000000)⟩⟩, ⟨.polynomial 56,[29, 165, 15],⟨areaIndex (2,4,6),true,(101621/250000)⟩⟩,
    ⟨.polynomial 57,[128, 19, 146],⟨areaIndex (2,6,8),false,(314691/500000)⟩⟩, ⟨.polynomial 4,[128, 20, 21],⟨areaIndex (2,6,9),false,(103897/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,9),false,(103897/200000)⟩, ⟨areaIndex (2,6,8),false,(314691/500000)⟩, ⟨areaIndex (2,4,6),true,(101621/250000)⟩,
    ⟨areaIndex (0,5,7),false,(301297/1000000)⟩, ⟨areaIndex (0,4,8),true,(9689/20000)⟩, ⟨areaIndex (0,4,6),true,(41551/125000)⟩,
    ⟨areaIndex (4,5,7),false,(243943/500000)⟩, ⟨areaIndex (0,5,6),false,(56097/200000)⟩, ⟨areaIndex (0,4,6),false,(13197/31250)⟩,
    ⟨areaIndex (0,4,9),true,(213619/1000000)⟩, ⟨areaIndex (4,6,9),true,(183119/1000000)⟩, ⟨areaIndex (4,5,9),true,(37439/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 73,[1, 168, 19],⟨areaIndex (2,7,8),false,(393859/1000000)⟩⟩, ⟨.polynomial 61,[26, 19, 150],⟨areaIndex (4,5,7),true,(80827/200000)⟩⟩,
    ⟨.polynomial 61,[8, 20, 151],⟨areaIndex (4,5,6),false,(124239/500000)⟩⟩, ⟨.polynomial 61,[9, 28, 152],⟨areaIndex (4,6,7),false,(230159/1000000)⟩⟩,
    ⟨.polynomial 5,[15, 154, 148],⟨areaIndex (4,5,8),true,(60689/125000)⟩⟩, ⟨.polynomial 62,[15, 155, 148],⟨areaIndex (4,6,8),true,(369119/1000000)⟩⟩,
    ⟨.polynomial 64,[155, 28, 23],⟨areaIndex (5,7,9),true,(319741/1000000)⟩⟩, ⟨.polynomial 65,[48, 11, 45, 198, 145],⟨areaIndex (0,2,4),true,(186217/1000000)⟩⟩,
    ⟨.polynomial 8,[204, 189, 45, 193, 144],⟨areaIndex (0,2,5),true,(53367/500000)⟩⟩, ⟨.polynomial 9,[200, 189, 197, 32, 17],⟨areaIndex (0,5,7),true,(190263/1000000)⟩⟩,
    ⟨.polynomial 10,[198, 192, 14, 0, 150],⟨areaIndex (0,7,8),true,(207021/1000000)⟩⟩, ⟨.polynomial 16,[32, 26, 180, 179, 11],⟨areaIndex (2,5,7),true,(184481/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(184481/1000000)⟩, ⟨areaIndex (0,7,8),true,(207021/1000000)⟩, ⟨areaIndex (0,5,7),true,(190263/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(53367/500000)⟩, ⟨areaIndex (0,2,4),true,(186217/1000000)⟩, ⟨areaIndex (5,7,9),true,(319741/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(369119/1000000)⟩, ⟨areaIndex (4,5,8),true,(60689/125000)⟩, ⟨areaIndex (4,6,7),false,(230159/1000000)⟩,
    ⟨areaIndex (4,5,6),false,(124239/500000)⟩, ⟨areaIndex (4,5,7),true,(80827/200000)⟩, ⟨areaIndex (2,7,8),false,(393859/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 19,[4, 10, 200, 41, 152],⟨areaIndex (2,4,7),true,(46381/250000)⟩⟩, ⟨.polynomial 74,[20, 142, 4, 35, 194],⟨areaIndex (2,5,6),false,(152411/500000)⟩⟩,
    ⟨.polynomial 25,[5, 7, 195, 2, 143],⟨areaIndex (0,5,7),true,(102427/500000)⟩⟩, ⟨.polynomial 25,[18, 144, 6, 8, 196],⟨areaIndex (2,5,7),false,(73621/250000)⟩⟩,
    ⟨.polynomial 27,[207, 165, 1, 41, 22],⟨areaIndex (0,5,6),true,(100727/500000)⟩⟩, ⟨.polynomial 28,[208, 165, 0, 12, 155],⟨areaIndex (4,5,6),true,(198359/1000000)⟩⟩,
    ⟨.polynomial 75,[23, 167, 198, 0, 14],⟨areaIndex (0,5,6),true,(107233/500000)⟩⟩, ⟨.polynomial 76,[21, 168, 187, 1, 15],⟨areaIndex (2,5,6),true,(244397/1000000)⟩⟩,
    ⟨.polynomial 76,[22, 169, 188, 2, 6],⟨areaIndex (4,6,7),true,(36907/200000)⟩⟩, ⟨.polynomial 77,[23, 169, 1, 15, 22],⟨areaIndex (4,5,6),true,(203397/1000000)⟩⟩,
    ⟨.polynomial 71,[1, 170, 16, 171, 19],⟨areaIndex (6,7,8),true,(10361/50000)⟩⟩, ⟨.polynomial 78,[218, 0, 12, 191, 22],⟨areaIndex (0,6,7),true,(24453/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(24453/250000)⟩, ⟨areaIndex (6,7,8),true,(10361/50000)⟩, ⟨areaIndex (4,5,6),true,(203397/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36907/200000)⟩, ⟨areaIndex (2,5,6),true,(244397/1000000)⟩, ⟨areaIndex (0,5,6),true,(107233/500000)⟩,
    ⟨areaIndex (4,5,6),true,(198359/1000000)⟩, ⟨areaIndex (0,5,6),true,(100727/500000)⟩, ⟨areaIndex (2,5,7),false,(73621/250000)⟩,
    ⟨areaIndex (0,5,7),true,(102427/500000)⟩, ⟨areaIndex (2,5,6),false,(152411/500000)⟩, ⟨areaIndex (2,4,7),true,(46381/250000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 34,[11, 173, 192, 22, 8],⟨areaIndex (4,6,7),true,(93109/500000)⟩⟩, ⟨.polynomial 0,[165, 6, 3],⟨areaIndex (0,4,6),false,(169567/500000)⟩⟩,
    ⟨.polynomial 54,[214, 2, 1],⟨areaIndex (0,4,6),true,(37703/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(37703/100000)⟩, ⟨areaIndex (0,4,6),false,(169567/500000)⟩, ⟨areaIndex (4,6,7),true,(93109/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,4,6)) (low := (37703/100000)) (high := (169567/500000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmmppmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
