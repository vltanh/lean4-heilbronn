module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmmppmpmpmm

/-! Scalar-area row `rppppmmmppmpmpmm` of the six-contact IIRR proof. -/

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


namespace rppppmmmppmpmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,5,9),false,(5765977193/8635000000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,9),false,(3165732607/6130850000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,5,9) false ((5765977193/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC062 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,9) true ((3165732607/6130850000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC053 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,9) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,3,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,4,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,5,9) 6)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,4,1) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.fan (4,1,8) 6)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.fan (4,1,8) 9)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨2,4,5,7,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨3,2,4,6,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨4,2,3,1,6⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,2,3,6,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,2,4,6,8⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨6,2,3,1,7⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨7,0,3,5,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨7,2,5,6,9⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.affine (0,3,5,7))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (2,3,5,7))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (2,3,5,8))

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (2,4,5,6))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (2,4,6,7))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (2,5,6,8))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (2,5,6,9))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (3,4,5,6))

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.affine (3,4,1,8))

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.affine (3,5,6,8))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (3,1,6,7))

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.affine (3,1,7,8))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (4,5,6,7))

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.affine (4,1,6,7))

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.affine (4,1,6,8))

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.affine (4,1,8,9))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (4,6,8,9))

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.affine (4,7,8,9))

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.affine (5,1,6,8))

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.affine (5,6,7,9))

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.quad (0,2,3,8) [7] true)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.quad (0,3,8,9) [7] true)

def clause63 : Clause := [(rel63.index facts true).getD []]

def terms64 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply signed_clause hs terms64 _ (by decide +kernel)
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
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms65 : SignedPoly := [(3,[(2,8,3)]), (5,[(2,8,4)]), (-11,[(2,8,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply signed_clause hs terms65 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 8)).2
  change 11*sarea (W 2) (W 8) (W 9) ≤ max (3*sarea (W 2) (W 8) (W 3)) (5*sarea (W 2) (W 8) (W 3)) + max (3*sarea (W 2) (W 8) (W 4)) (5*sarea (W 2) (W 8) (W 4)) + max (3*sarea (W 2) (W 8) (W 8)) (5*sarea (W 2) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 8) (W 3) ≤ 3*sarea (W 2) (W 8) (W 3) := by
    have hd : sarea (W 2) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 8) (W 4) ≤ 5*sarea (W 2) (W 8) (W 4) := by
    have hd : 0 < sarea (W 2) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (2,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms66 : SignedPoly := [(3,[(5,8,3)]), (5,[(5,8,4)]), (-11,[(5,8,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply signed_clause hs terms66 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).2
  change 11*sarea (W 5) (W 8) (W 9) ≤ max (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + max (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + max (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel67 : Relation := (.fan (0,4,8) 9)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.fan (0,5,9) 6)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.fan (3,5,9) 6)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.fan (4,1,9) 6)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.fan (4,6,8) 9)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.fan (4,7,8) 9)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨0,3,5,7,9⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨2,3,4,6,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨6,0,3,5,9⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨7,3,5,1,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨8,3,4,1,6⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨9,0,3,6,8⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨9,0,4,6,8⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.affine (0,2,7,8))

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (0,3,8,9))

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.affine (3,4,8,9))

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.affine (3,5,1,7))

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.affine (3,5,6,9))

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.affine (3,5,8,9))

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (3,1,8,9))

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.affine (4,5,1,8))

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.affine (4,5,1,9))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.affine (4,5,8,9))

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.affine (5,6,7,8))

def clause96 : Clause := [(rel96.index facts true).getD []]

def terms97 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply signed_clause hs terms97 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 9)).2
  change 11*sarea (W 2) (W 9) (W 9) ≤ max (3*sarea (W 2) (W 9) (W 3)) (5*sarea (W 2) (W 9) (W 3)) + max (3*sarea (W 2) (W 9) (W 4)) (5*sarea (W 2) (W 9) (W 4)) + max (3*sarea (W 2) (W 9) (W 8)) (5*sarea (W 2) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 9) (W 3) ≤ 3*sarea (W 2) (W 9) (W 3) := by
    have hd : sarea (W 2) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 9) (W 4) ≤ 5*sarea (W 2) (W 9) (W 4) := by
    have hd : 0 < sarea (W 2) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (2,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 2) (W 9) (W 8) ≤ 3*sarea (W 2) (W 9) (W 8) := by
    have hd : sarea (W 2) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (2,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel98 : Relation := (.fan (2,4,8) 9)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨3,5,1,7,9⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨5,0,3,6,9⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨5,3,1,6,9⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨1,3,5,7,8⟩)

def clause103 : Clause := [(rel103.index facts false).getD []]

def rel104 : Relation := (.plucker ⟨1,3,6,7,8⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨8,4,5,7,9⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.plucker ⟨9,3,1,6,8⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (0,3,7,9))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (2,5,8,9))

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.affine (3,4,5,8))

def clause110 : Clause := [(rel110.index facts true).getD []]

def rel111 : Relation := (.affine (5,1,6,9))

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause112 : Clause := [(rel112.index facts false).getD []]

def rel113 : Relation := (.plucker ⟨1,0,3,4,6⟩)

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.affine (0,4,1,6))

def clause115 : Clause := [(rel115.index facts true).getD []]

def rel116 : Relation := (.affine (0,5,6,8))

def clause116 : Clause := [(rel116.index facts true).getD []]

def rel117 : Relation := (.affine (3,4,5,1))

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.plucker ⟨0,3,5,7,8⟩)

def clause118 : Clause := [(rel118.index facts false).getD []]

def rel119 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.fan (3,1,8) 7)

def clause121 : Clause := [(rel121.index facts false).getD []]

def rel122 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause122 : Clause := [(rel122.index facts true).getD []]

def rel123 : Relation := (.affine (0,3,7,8))

def clause123 : Clause := [(rel123.index facts false).getD []]

def terms124 : SignedPoly := [(3,[(0,8,3)]), (5,[(0,8,4)]), (-11,[(0,8,9)])]

def clause124 : Clause := [(terms124.index facts).getD []]

theorem clause124_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause124).Holds (areaVars W) := by
  apply signed_clause hs terms124 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).2
  change 11*sarea (W 0) (W 8) (W 9) ≤ max (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + max (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + max (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms124,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel125 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause126 : Clause := [(rel126.index facts false).getD []]

def rel127 : Relation := (.affine (0,3,6,7))

def clause127 : Clause := [(rel127.index facts true).getD []]

def rel128 : Relation := (.affine (2,4,8,9))

def clause128 : Clause := [(rel128.index facts false).getD []]

def rel129 : Relation := (.plucker ⟨1,4,5,8,9⟩)

def clause129 : Clause := [(rel129.index facts true).getD []]

def rel130 : Relation := (.plucker ⟨7,0,5,1,8⟩)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.affine (3,4,6,8))

def clause132 : Clause := [(rel132.index facts true).getD []]

def rel133 : Relation := (.affine (3,5,1,9))

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.affine (3,6,8,9))

def clause134 : Clause := [(rel134.index facts true).getD []]

def terms135 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause135 : Clause := [(terms135.index facts).getD []]

theorem clause135_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause135).Holds (areaVars W) := by
  apply signed_clause hs terms135 _ (by decide +kernel)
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
  norm_num [terms135,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel136 : Relation := (.plucker ⟨2,3,4,6,7⟩)

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.plucker ⟨5,3,4,6,8⟩)

def clause138 : Clause := [(rel138.index facts false).getD []]

def rel139 : Relation := (.plucker ⟨1,3,4,6,8⟩)

def clause139 : Clause := [(rel139.index facts false).getD []]

def rel140 : Relation := (.affine (2,3,6,7))

def clause140 : Clause := [(rel140.index facts true).getD []]

def rel141 : Relation := (.affine (2,6,7,8))

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause142 : Clause := [(rel142.index facts false).getD []]

def rel143 : Relation := (.plucker ⟨2,0,5,6,8⟩)

def clause143 : Clause := [(rel143.index facts false).getD []]

def rel144 : Relation := (.plucker ⟨2,0,6,7,8⟩)

def clause144 : Clause := [(rel144.index facts false).getD []]

def rel145 : Relation := (.plucker ⟨3,2,1,6,8⟩)

def clause145 : Clause := [(rel145.index facts true).getD []]

def rel146 : Relation := (.plucker ⟨2,0,5,7,8⟩)

def clause146 : Clause := [(rel146.index facts false).getD []]

def rel147 : Relation := (.plucker ⟨6,3,1,8,9⟩)

def clause147 : Clause := [(rel147.index facts true).getD []]

def rel148 : Relation := (.affine (3,1,6,9))

def clause148 : Clause := [(rel148.index facts true).getD []]

def rel149 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause149 : Clause := [(rel149.index facts true).getD []]

def rel150 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause150 : Clause := [(rel150.index facts false).getD []]

def rel151 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause151 : Clause := [(rel151.index facts false).getD []]

def rel152 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause152 : Clause := [(rel152.index facts true).getD []]

def rel153 : Relation := (.plucker ⟨3,5,1,8,9⟩)

def clause153 : Clause := [(rel153.index facts false).getD []]

def rel154 : Relation := (.plucker ⟨5,3,4,1,8⟩)

def clause154 : Clause := [(rel154.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,2,3,8) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,9) [7] true (by decide +kernel),
    clause64_holds p hs,
    clause65_holds p hs,
    clause66_holds p hs,
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    clause97_holds p hs,
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 false (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 true (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 false (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 true (by decide) (by decide +kernel),
    equation_clause hs rel116 true (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 false (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 false (by decide) (by decide +kernel),
    equation_clause hs rel122 true (by decide) (by decide +kernel),
    equation_clause hs rel123 false (by decide) (by decide +kernel),
    clause124_holds p hs,
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 false (by decide) (by decide +kernel),
    equation_clause hs rel127 true (by decide) (by decide +kernel),
    equation_clause hs rel128 false (by decide) (by decide +kernel),
    equation_clause hs rel129 true (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 true (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 true (by decide) (by decide +kernel),
    clause135_holds p hs,
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 false (by decide) (by decide +kernel),
    equation_clause hs rel139 false (by decide) (by decide +kernel),
    equation_clause hs rel140 true (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 false (by decide) (by decide +kernel),
    equation_clause hs rel143 false (by decide) (by decide +kernel),
    equation_clause hs rel144 false (by decide) (by decide +kernel),
    equation_clause hs rel145 true (by decide) (by decide +kernel),
    equation_clause hs rel146 false (by decide) (by decide +kernel),
    equation_clause hs rel147 true (by decide) (by decide +kernel),
    equation_clause hs rel148 true (by decide) (by decide +kernel),
    equation_clause hs rel149 true (by decide) (by decide +kernel),
    equation_clause hs rel150 false (by decide) (by decide +kernel),
    equation_clause hs rel151 false (by decide) (by decide +kernel),
    equation_clause hs rel152 true (by decide) (by decide +kernel),
    equation_clause hs rel153 false (by decide) (by decide +kernel),
    equation_clause hs rel154 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[23, 84, 74],⟨areaIndex (3,7,9),false,(165181/500000)⟩⟩, ⟨.polynomial 1,[21, 70, 51],⟨areaIndex (2,5,7),false,(3263/10000)⟩⟩,
    ⟨.polynomial 2,[19, 64, 47],⟨areaIndex (2,4,6),false,(7103/10000)⟩⟩, ⟨.polynomial 3,[16, 65, 37],⟨areaIndex (2,6,9),false,(605573/1000000)⟩⟩,
    ⟨.polynomial 4,[15, 53, 47],⟨areaIndex (3,4,6),false,(148351/250000)⟩⟩, ⟨.polynomial 5,[10, 44, 37],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 6,[10, 49, 37],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 7,[11, 46, 36],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 8,[97, 74, 96, 80, 34],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 9,[97, 72, 95, 75, 35],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩,
    ⟨.polynomial 10,[81, 73, 78, 77, 24],⟨areaIndex (2,3,4),true,(19857/125000)⟩⟩, ⟨.polynomial 11,[82, 68, 79, 71, 25],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (2,3,4),true,(19857/125000)⟩, ⟨areaIndex (2,1,8),true,(325223/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,6,8),false,(547371/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,4,6),false,(148351/250000)⟩, ⟨areaIndex (2,6,9),false,(605573/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(7103/10000)⟩, ⟨areaIndex (2,5,7),false,(3263/10000)⟩, ⟨areaIndex (3,7,9),false,(165181/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[79, 71, 76, 74, 9],⟨areaIndex (2,5,7),true,(51521/500000)⟩⟩, ⟨.polynomial 13,[77, 74, 76, 0, 30],⟨areaIndex (2,7,8),true,(26021/250000)⟩⟩,
    ⟨.polynomial 14,[76, 72, 74, 73, 10],⟨areaIndex (2,5,7),true,(60431/500000)⟩⟩, ⟨.polynomial 15,[85, 68, 83, 69, 36],⟨areaIndex (3,6,8),true,(186137/1000000)⟩⟩,
    ⟨.polynomial 16,[72, 64, 71, 66, 25],⟨areaIndex (3,4,7),true,(146897/1000000)⟩⟩, ⟨.polynomial 17,[6, 60, 82, 72, 33],⟨areaIndex (3,4,6),true,(210429/1000000)⟩⟩,
    ⟨.polynomial 18,[7, 60, 84, 71, 29],⟨areaIndex (2,4,8),true,(314761/1000000)⟩⟩, ⟨.polynomial 19,[86, 61, 34, 25, 35],⟨areaIndex (4,5,8),true,(67627/200000)⟩⟩,
    ⟨.polynomial 20,[75, 59, 72, 62, 30],⟨areaIndex (4,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 21,[4, 60, 73, 61, 31],⟨areaIndex (4,7,9),true,(116153/1000000)⟩⟩,
    ⟨.polynomial 22,[93, 56, 82, 73, 30],⟨areaIndex (2,5,6),true,(67757/500000)⟩⟩, ⟨.polynomial 23,[90, 58, 0, 3, 37],⟨areaIndex (4,5,6),true,(30783/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(30783/250000)⟩, ⟨areaIndex (2,5,6),true,(67757/500000)⟩, ⟨areaIndex (4,7,9),true,(116153/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(75709/200000)⟩, ⟨areaIndex (4,5,8),true,(67627/200000)⟩, ⟨areaIndex (2,4,8),true,(314761/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(210429/1000000)⟩, ⟨areaIndex (3,4,7),true,(146897/1000000)⟩, ⟨areaIndex (3,6,8),true,(186137/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(60431/500000)⟩, ⟨areaIndex (2,7,8),true,(26021/250000)⟩, ⟨areaIndex (2,5,7),true,(51521/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[112, 66, 105, 14, 40],⟨areaIndex (0,1,8),true,(156791/1000000)⟩⟩, ⟨.polynomial 25,[16, 68, 91, 74, 36],⟨areaIndex (2,1,6),true,(211007/1000000)⟩⟩,
    ⟨.polynomial 26,[69, 55, 68, 56, 18],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 27,[112, 68, 107, 11, 22],⟨areaIndex (0,6,8),true,(160349/1000000)⟩⟩,
    ⟨.polynomial 28,[2, 75, 87, 77, 47],⟨areaIndex (1,6,7),true,(98073/1000000)⟩⟩, ⟨.polynomial 29,[113, 62, 103, 79, 28],⟨areaIndex (0,5,7),true,(104721/1000000)⟩⟩,
    ⟨.polynomial 30,[94, 66, 89, 74, 28],⟨areaIndex (4,6,7),true,(4241/40000)⟩⟩, ⟨.polynomial 31,[90, 64, 89, 67, 29],⟨areaIndex (6,7,9),true,(4241/40000)⟩⟩,
    ⟨.polynomial 32,[115, 74, 7, 85, 54],⟨areaIndex (3,1,8),true,(327197/1000000)⟩⟩, ⟨.polynomial 33,[8, 73, 108, 75, 55],⟨areaIndex (1,7,8),true,(29853/200000)⟩⟩,
    ⟨.polynomial 34,[15, 66, 95, 73, 39],⟨areaIndex (2,8,9),true,(28509/200000)⟩⟩, ⟨.polynomial 35,[42, 39, 2, 74, 88],⟨areaIndex (1,8,9),false,(298363/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(298363/1000000)⟩, ⟨areaIndex (2,8,9),true,(28509/200000)⟩, ⟨areaIndex (1,7,8),true,(29853/200000)⟩,
    ⟨areaIndex (3,1,8),true,(327197/1000000)⟩, ⟨areaIndex (6,7,9),true,(4241/40000)⟩, ⟨areaIndex (4,6,7),true,(4241/40000)⟩,
    ⟨areaIndex (0,5,7),true,(104721/1000000)⟩, ⟨areaIndex (1,6,7),true,(98073/1000000)⟩, ⟨areaIndex (0,6,8),true,(160349/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(133713/1000000)⟩, ⟨areaIndex (2,1,6),true,(211007/1000000)⟩, ⟨areaIndex (0,1,8),true,(156791/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 36,[78, 64, 75, 9, 29],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 37,[119, 76, 110, 89, 44],⟨areaIndex (0,4,9),true,(279/1250)⟩⟩,
    ⟨.polynomial 38,[0, 70, 115, 77, 32],⟨areaIndex (0,8,9),true,(98921/1000000)⟩⟩, ⟨.polynomial 39,[27, 78, 4, 91, 46],⟨areaIndex (2,4,9),true,(146101/1000000)⟩⟩,
    ⟨.polynomial 40,[0, 72, 100, 79, 34],⟨areaIndex (2,8,9),true,(165479/1000000)⟩⟩, ⟨.polynomial 41,[20, 69, 80, 71, 5],⟨areaIndex (4,6,9),true,(7349/50000)⟩⟩,
    ⟨.polynomial 42,[126, 12, 92],⟨areaIndex (0,3,5),true,(290721/1000000)⟩⟩, ⟨.polynomial 43,[112, 28, 93],⟨areaIndex (2,3,5),true,(153431/500000)⟩⟩,
    ⟨.polynomial 44,[0, 62, 58],⟨areaIndex (3,5,8),false,(364469/500000)⟩⟩, ⟨.polynomial 45,[62, 22, 21],⟨areaIndex (2,4,6),false,(318827/500000)⟩⟩,
    ⟨.polynomial 46,[110, 105, 15],⟨areaIndex (2,4,6),true,(11681/40000)⟩⟩, ⟨.polynomial 47,[24, 61, 82],⟨areaIndex (2,6,8),false,(333893/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(333893/500000)⟩, ⟨areaIndex (2,4,6),true,(11681/40000)⟩, ⟨areaIndex (2,4,6),false,(318827/500000)⟩,
    ⟨areaIndex (3,5,8),false,(364469/500000)⟩, ⟨areaIndex (2,3,5),true,(153431/500000)⟩, ⟨areaIndex (0,3,5),true,(290721/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(7349/50000)⟩, ⟨areaIndex (2,8,9),true,(165479/1000000)⟩, ⟨areaIndex (2,4,9),true,(146101/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(98921/1000000)⟩, ⟨areaIndex (0,4,9),true,(279/1250)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 48,[25, 61, 82],⟨areaIndex (2,6,9),false,(563059/1000000)⟩⟩, ⟨.polynomial 49,[31, 100, 25],⟨areaIndex (3,4,5),true,(426561/1000000)⟩⟩,
    ⟨.polynomial 50,[61, 60, 92],⟨areaIndex (3,1,8),false,(153101/250000)⟩⟩, ⟨.polynomial 51,[102, 35, 86],⟨areaIndex (3,5,8),true,(372137/1000000)⟩⟩,
    ⟨.polynomial 52,[100, 99, 23],⟨areaIndex (3,1,6),true,(284073/1000000)⟩⟩, ⟨.polynomial 53,[101, 99, 19],⟨areaIndex (3,1,8),true,(67053/200000)⟩⟩,
    ⟨.polynomial 54,[30, 23, 90],⟨areaIndex (4,5,7),true,(322157/1000000)⟩⟩, ⟨.polynomial 55,[98, 24, 26],⟨areaIndex (4,1,7),true,(148549/500000)⟩⟩,
    ⟨.polynomial 56,[99, 60, 29],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 57,[61, 96, 20],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 58,[16, 97, 86],⟨areaIndex (4,6,8),true,(16649/50000)⟩⟩, ⟨.polynomial 59,[37, 98, 86],⟨areaIndex (4,7,8),true,(302153/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(302153/1000000)⟩, ⟨areaIndex (4,6,8),true,(16649/50000)⟩, ⟨areaIndex (4,1,9),false,(499741/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(253329/500000)⟩, ⟨areaIndex (4,1,7),true,(148549/500000)⟩, ⟨areaIndex (4,5,7),true,(322157/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(67053/200000)⟩, ⟨areaIndex (3,1,6),true,(284073/1000000)⟩, ⟨areaIndex (3,5,8),true,(372137/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(153101/250000)⟩, ⟨areaIndex (3,4,5),true,(426561/1000000)⟩, ⟨areaIndex (2,6,9),false,(563059/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 60,[98, 95, 33],⟨areaIndex (5,1,8),true,(319713/1000000)⟩⟩, ⟨.polynomial 61,[97, 95, 29],⟨areaIndex (5,7,9),true,(11681/40000)⟩⟩,
    ⟨.polynomial 62,[80],⟨areaIndex (0,2,8),true,(619/2000)⟩⟩, ⟨.polynomial 63,[70],⟨areaIndex (0,3,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[89, 88, 67, 66, 65, 64],⟨areaIndex (0,3,9),false,(31861/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[150, 145, 37, 68, 67, 66, 65],⟨areaIndex (0,6,9),true,(32419/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[149, 88, 69, 68, 67, 66],⟨areaIndex (0,8,9),false,(253667/1000000)⟩⟩, ⟨.polynomial 64,[3, 28],⟨areaIndex (0,4,9),true,(29469/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[137, 132, 54, 71, 70, 69, 68],⟨areaIndex (2,7,9),true,(48011/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[137, 84, 72, 71, 70, 69],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩,
    ⟨.polynomial 65,[138, 29],⟨areaIndex (2,4,8),true,(419853/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[83, 26, 74, 73, 72, 71],⟨areaIndex (3,5,9),false,(594869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(594869/1000000)⟩, ⟨areaIndex (2,4,8),true,(419853/1000000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩,
    ⟨areaIndex (2,7,9),true,(48011/500000)⟩, ⟨areaIndex (0,4,9),true,(29469/125000)⟩, ⟨areaIndex (0,8,9),false,(253667/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(32419/200000)⟩, ⟨areaIndex (0,3,9),false,(31861/62500)⟩, ⟨areaIndex (0,3,9),true,(147/500)⟩,
    ⟨areaIndex (0,2,8),true,(619/2000)⟩, ⟨areaIndex (5,7,9),true,(11681/40000)⟩, ⟨areaIndex (5,1,8),true,(319713/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[83, 21, 75, 74, 73, 72],⟨areaIndex (3,1,9),false,(7573/12500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[55, 14, 76, 75, 74, 73],⟨areaIndex (4,6,9),true,(74101/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[57, 14, 77, 76, 75, 74],⟨areaIndex (4,7,9),true,(30617/250000)⟩⟩, ⟨.polynomial 66,[23, 107],⟨areaIndex (4,5,8),true,(213941/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[22, 80, 79, 78, 77, 76],⟨areaIndex (1,8,9),false,(48383/200000)⟩⟩, ⟨.polynomial 0,[12, 161, 151],⟨areaIndex (3,7,9),false,(5059/15625)⟩⟩,
    ⟨.polynomial 67,[10, 39, 117],⟨areaIndex (0,4,8),true,(427673/1000000)⟩⟩, ⟨.polynomial 68,[157, 13, 113],⟨areaIndex (0,5,9),true,(69619/200000)⟩⟩,
    ⟨.polynomial 4,[91, 27, 123],⟨areaIndex (3,4,6),false,(588331/1000000)⟩⟩, ⟨.polynomial 69,[9, 132, 115],⟨areaIndex (3,6,9),false,(408869/1000000)⟩⟩,
    ⟨.polynomial 70,[24, 125, 112],⟨areaIndex (4,6,9),false,(313741/1000000)⟩⟩, ⟨.polynomial 71,[9, 122, 111],⟨areaIndex (4,6,8),true,(167101/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(167101/500000)⟩, ⟨areaIndex (4,6,9),false,(313741/1000000)⟩, ⟨areaIndex (3,6,9),false,(408869/1000000)⟩,
    ⟨areaIndex (3,4,6),false,(588331/1000000)⟩, ⟨areaIndex (0,5,9),true,(69619/200000)⟩, ⟨areaIndex (0,4,8),true,(427673/1000000)⟩,
    ⟨areaIndex (3,7,9),false,(5059/15625)⟩, ⟨areaIndex (1,8,9),false,(48383/200000)⟩, ⟨areaIndex (4,5,8),true,(213941/500000)⟩,
    ⟨areaIndex (4,7,9),true,(30617/250000)⟩, ⟨areaIndex (4,6,9),true,(74101/500000)⟩, ⟨areaIndex (3,1,9),false,(7573/12500)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 72,[9, 123, 111],⟨areaIndex (4,7,8),true,(77117/250000)⟩⟩, ⟨.polynomial 73,[173, 6, 22, 166, 111],⟨areaIndex (0,1,8),true,(18681/100000)⟩⟩,
    ⟨.polynomial 74,[43, 160, 170, 6, 21],⟨areaIndex (0,5,7),true,(116541/1000000)⟩⟩, ⟨.polynomial 8,[176, 153, 175, 76, 113],⟨areaIndex (2,3,1),true,(117479/1000000)⟩⟩,
    ⟨.polynomial 75,[158, 17, 156, 41, 40],⟨areaIndex (2,3,4),true,(216083/1000000)⟩⟩, ⟨.polynomial 11,[45, 48, 157, 149, 103],⟨areaIndex (2,3,9),true,(128663/1000000)⟩⟩,
    ⟨.polynomial 12,[157, 149, 154, 67, 44],⟨areaIndex (2,5,7),true,(60491/500000)⟩⟩, ⟨.polynomial 13,[155, 152, 20, 0, 108],⟨areaIndex (2,7,8),true,(3217/25000)⟩⟩,
    ⟨.polynomial 14,[69, 23, 152, 151, 43],⟨areaIndex (2,5,7),true,(137737/1000000)⟩⟩, ⟨.polynomial 15,[163, 146, 161, 75, 114],⟨areaIndex (3,6,8),true,(5241/25000)⟩⟩,
    ⟨.polynomial 16,[44, 142, 149, 144, 103],⟨areaIndex (3,4,7),true,(6767/40000)⟩⟩, ⟨.polynomial 76,[145, 41, 43, 143, 104],⟨areaIndex (3,7,8),true,(106799/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(106799/1000000)⟩, ⟨areaIndex (3,4,7),true,(6767/40000)⟩, ⟨areaIndex (3,6,8),true,(5241/25000)⟩,
    ⟨areaIndex (2,5,7),true,(137737/1000000)⟩, ⟨areaIndex (2,7,8),true,(3217/25000)⟩, ⟨areaIndex (2,5,7),true,(60491/500000)⟩,
    ⟨areaIndex (2,3,9),true,(128663/1000000)⟩, ⟨areaIndex (2,3,4),true,(216083/1000000)⟩, ⟨areaIndex (2,3,1),true,(117479/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(116541/1000000)⟩, ⟨areaIndex (0,1,8),true,(18681/100000)⟩, ⟨areaIndex (4,7,8),true,(77117/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 77,[7, 12, 49, 149, 111],⟨areaIndex (3,4,6),true,(236361/1000000)⟩⟩, ⟨.polynomial 21,[2, 136, 149, 12, 107],⟨areaIndex (4,7,9),true,(65133/500000)⟩⟩,
    ⟨.polynomial 22,[54, 132, 158, 149, 26],⟨areaIndex (2,5,6),true,(156471/1000000)⟩⟩, ⟨.polynomial 23,[166, 134, 0, 23, 113],⟨areaIndex (4,5,6),true,(73353/500000)⟩⟩,
    ⟨.polynomial 25,[12, 143, 166, 47, 111],⟨areaIndex (2,1,6),true,(26941/125000)⟩⟩, ⟨.polynomial 26,[144, 64, 143, 131, 43],⟨areaIndex (1,6,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 78,[46, 65, 81, 68, 106],⟨areaIndex (1,7,9),true,(134017/1000000)⟩⟩, ⟨.polynomial 27,[188, 19, 183, 9, 22],⟨areaIndex (0,6,8),true,(23953/125000)⟩⟩,
    ⟨.polynomial 79,[189, 138, 38, 155, 22],⟨areaIndex (0,5,6),true,(10033/100000)⟩⟩, ⟨.polynomial 28,[4, 152, 164, 52, 124],⟨areaIndex (1,6,7),true,(49997/500000)⟩⟩,
    ⟨.polynomial 30,[170, 142, 165, 51, 104],⟨areaIndex (4,6,7),true,(4733/40000)⟩⟩, ⟨.polynomial 80,[157, 4, 155, 45, 29],⟨areaIndex (5,1,7),true,(61187/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(61187/500000)⟩, ⟨areaIndex (4,6,7),true,(4733/40000)⟩, ⟨areaIndex (1,6,7),true,(49997/500000)⟩,
    ⟨areaIndex (0,5,6),true,(10033/100000)⟩, ⟨areaIndex (0,6,8),true,(23953/125000)⟩, ⟨areaIndex (1,7,9),true,(134017/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(155321/1000000)⟩, ⟨areaIndex (2,1,6),true,(26941/125000)⟩, ⟨areaIndex (4,5,6),true,(73353/500000)⟩,
    ⟨areaIndex (2,5,6),true,(156471/1000000)⟩, ⟨areaIndex (4,7,9),true,(65133/500000)⟩, ⟨areaIndex (3,4,6),true,(236361/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 32,[191, 150, 22, 161, 130],⟨areaIndex (3,1,8),true,(169371/500000)⟩⟩, ⟨.polynomial 33,[23, 24, 184, 151, 131],⟨areaIndex (1,7,8),true,(168397/1000000)⟩⟩,
    ⟨.polynomial 81,[31, 138, 6, 149, 53],⟨areaIndex (0,8,9),true,(4547/40000)⟩⟩, ⟨.polynomial 82,[164, 9, 2, 27, 115],⟨areaIndex (3,6,8),true,(13341/62500)⟩⟩,
    ⟨.polynomial 35,[165, 75, 3, 151, 116],⟨areaIndex (3,8,9),true,(96457/1000000)⟩⟩, ⟨.polynomial 83,[29, 3, 28, 11, 117],⟨areaIndex (6,7,8),true,(14207/100000)⟩⟩,
    ⟨.polynomial 36,[156, 142, 153, 12, 57],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 37,[51, 154, 4, 167, 122],⟨areaIndex (0,4,9),true,(48921/200000)⟩⟩,
    ⟨.polynomial 84,[52, 144, 50, 3, 49],⟨areaIndex (3,6,9),true,(169423/1000000)⟩⟩, ⟨.polynomial 85,[1, 145, 51, 156, 34],⟨areaIndex (0,8,9),true,(24111/200000)⟩⟩,
    ⟨.polynomial 39,[28, 157, 77, 170, 125],⟨areaIndex (2,4,9),true,(35297/200000)⟩⟩, ⟨.polynomial 40,[0, 151, 179, 158, 113],⟨areaIndex (2,8,9),true,(21433/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(21433/125000)⟩, ⟨areaIndex (2,4,9),true,(35297/200000)⟩, ⟨areaIndex (0,8,9),true,(24111/200000)⟩,
    ⟨areaIndex (3,6,9),true,(169423/1000000)⟩, ⟨areaIndex (0,4,9),true,(48921/200000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(14207/100000)⟩, ⟨areaIndex (3,8,9),true,(96457/1000000)⟩, ⟨areaIndex (3,6,8),true,(13341/62500)⟩,
    ⟨areaIndex (0,8,9),true,(4547/40000)⟩, ⟨areaIndex (1,7,8),true,(168397/1000000)⟩, ⟨areaIndex (3,1,8),true,(169371/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 40,[1, 152, 180, 159, 50],⟨areaIndex (4,5,9),true,(149807/500000)⟩⟩, ⟨.polynomial 41,[100, 149, 160, 151, 44],⟨areaIndex (4,6,9),true,(181277/1000000)⟩⟩,
    ⟨.polynomial 86,[209, 197, 30],⟨areaIndex (0,2,8),true,(7867/25000)⟩⟩, ⟨.polynomial 42,[207, 36, 173],⟨areaIndex (0,3,5),true,(302541/1000000)⟩⟩,
    ⟨.polynomial 87,[59, 6, 131],⟨areaIndex (0,3,8),false,(544221/1000000)⟩⟩, ⟨.polynomial 43,[194, 32, 175],⟨areaIndex (2,3,5),true,(323737/1000000)⟩⟩,
    ⟨.polynomial 46,[190, 185, 19],⟨areaIndex (2,4,6),true,(12173/40000)⟩⟩, ⟨.polynomial 47,[28, 141, 162],⟨areaIndex (2,6,8),false,(646829/1000000)⟩⟩,
    ⟨.polynomial 48,[29, 141, 162],⟨areaIndex (2,6,9),false,(271051/500000)⟩⟩, ⟨.polynomial 49,[32, 180, 29],⟨areaIndex (3,4,5),true,(476067/1000000)⟩⟩,
    ⟨.polynomial 88,[182, 17, 169],⟨areaIndex (3,4,8),true,(282457/1000000)⟩⟩, ⟨.polynomial 89,[181, 179, 23],⟨areaIndex (3,5,1),true,(154187/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(154187/500000)⟩, ⟨areaIndex (3,4,8),true,(282457/1000000)⟩, ⟨areaIndex (3,4,5),true,(476067/1000000)⟩,
    ⟨areaIndex (2,6,9),false,(271051/500000)⟩, ⟨areaIndex (2,6,8),false,(646829/1000000)⟩, ⟨areaIndex (2,4,6),true,(12173/40000)⟩,
    ⟨areaIndex (2,3,5),true,(323737/1000000)⟩, ⟨areaIndex (0,3,8),false,(544221/1000000)⟩, ⟨areaIndex (0,3,5),true,(302541/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(7867/25000)⟩, ⟨areaIndex (4,6,9),true,(181277/1000000)⟩, ⟨areaIndex (4,5,9),true,(149807/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 51,[183, 20, 167],⟨areaIndex (3,5,8),true,(12483/31250)⟩⟩, ⟨.polynomial 90,[184, 16, 167],⟨areaIndex (3,5,9),true,(355423/1000000)⟩⟩,
    ⟨.polynomial 91,[62, 141, 166],⟨areaIndex (3,5,8),false,(656869/1000000)⟩⟩, ⟨.polynomial 52,[183, 182, 29],⟨areaIndex (3,1,6),true,(142997/500000)⟩⟩,
    ⟨.polynomial 53,[184, 40, 26],⟨areaIndex (3,1,8),true,(92049/250000)⟩⟩, ⟨.polynomial 92,[64, 144, 22],⟨areaIndex (3,1,8),false,(604943/1000000)⟩⟩,
    ⟨.polynomial 92,[1, 145, 23],⟨areaIndex (3,1,9),true,(369093/1000000)⟩⟩, ⟨.polynomial 93,[145, 143, 78],⟨areaIndex (4,5,8),false,(159841/250000)⟩⟩,
    ⟨.polynomial 94,[146, 82, 177],⟨areaIndex (4,5,9),false,(446447/1000000)⟩⟩, ⟨.polynomial 54,[41, 34, 177],⟨areaIndex (4,5,7),true,(358031/1000000)⟩⟩,
    ⟨.polynomial 95,[21, 181, 174],⟨areaIndex (4,5,8),true,(242807/500000)⟩⟩, ⟨.polynomial 56,[186, 147, 41],⟨areaIndex (4,6,8),false,(9701/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(9701/20000)⟩, ⟨areaIndex (4,5,8),true,(242807/500000)⟩, ⟨areaIndex (4,5,7),true,(358031/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(446447/1000000)⟩, ⟨areaIndex (4,5,8),false,(159841/250000)⟩, ⟨areaIndex (3,1,9),true,(369093/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(604943/1000000)⟩, ⟨areaIndex (3,1,8),true,(92049/250000)⟩, ⟨areaIndex (3,1,6),true,(142997/500000)⟩,
    ⟨areaIndex (3,5,8),false,(656869/1000000)⟩, ⟨areaIndex (3,5,9),true,(355423/1000000)⟩, ⟨areaIndex (3,5,8),true,(12483/31250)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 57,[148, 183, 29],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩, ⟨.polynomial 58,[23, 184, 173],⟨areaIndex (4,6,8),true,(367277/1000000)⟩⟩,
    ⟨.polynomial 59,[48, 185, 173],⟨areaIndex (4,7,8),true,(158133/500000)⟩⟩, ⟨.polynomial 60,[185, 182, 45],⟨areaIndex (5,1,8),true,(341321/1000000)⟩⟩,
    ⟨.polynomial 96,[184, 183, 34],⟨areaIndex (5,7,8),true,(32807/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[174, 24, 152, 151, 150, 149],⟨areaIndex (0,3,9),false,(507807/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[235, 230, 46, 153, 152, 151, 150],⟨areaIndex (0,6,9),true,(2666/15625)⟩⟩, ⟨.polynomial 64,[87, 33],⟨areaIndex (0,4,9),true,(248733/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[221, 216, 60, 155, 154, 153, 152],⟨areaIndex (2,7,9),true,(10273/100000)⟩⟩, ⟨.polynomial 97,[63, 33],⟨areaIndex (2,4,9),true,(45019/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[166, 19, 157, 156, 155, 154],⟨areaIndex (3,5,9),false,(287607/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[166, 17, 158, 157, 156, 155],⟨areaIndex (3,1,9),false,(120761/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(120761/200000)⟩, ⟨areaIndex (3,5,9),false,(287607/500000)⟩, ⟨areaIndex (2,4,9),true,(45019/250000)⟩,
    ⟨areaIndex (2,7,9),true,(10273/100000)⟩, ⟨areaIndex (0,4,9),true,(248733/1000000)⟩, ⟨areaIndex (0,6,9),true,(2666/15625)⟩,
    ⟨areaIndex (0,3,9),false,(507807/1000000)⟩, ⟨areaIndex (5,7,8),true,(32807/100000)⟩, ⟨areaIndex (5,1,8),true,(341321/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(158133/500000)⟩, ⟨areaIndex (4,6,8),true,(367277/1000000)⟩, ⟨areaIndex (4,1,9),false,(242237/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[61, 9, 159, 158, 157, 156],⟨areaIndex (4,7,9),true,(132393/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[20, 161, 160, 159, 158, 157],⟨areaIndex (1,8,9),false,(116467/500000)⟩⟩,
    ⟨.polynomial 67,[6, 40, 197],⟨areaIndex (0,4,8),true,(28893/62500)⟩⟩, ⟨.polynomial 68,[54, 8, 193],⟨areaIndex (0,5,9),true,(181977/500000)⟩⟩,
    ⟨.polynomial 98,[6, 40, 199],⟨areaIndex (2,4,8),true,(22227/50000)⟩⟩, ⟨.polynomial 4,[172, 25, 204],⟨areaIndex (3,4,6),false,(58641/100000)⟩⟩,
    ⟨.polynomial 70,[17, 205, 192],⟨areaIndex (4,6,9),false,(149237/500000)⟩⟩, ⟨.polynomial 72,[6, 202, 190],⟨areaIndex (4,7,8),true,(318393/1000000)⟩⟩,
    ⟨.polynomial 73,[252, 5, 41, 245, 190],⟨areaIndex (0,1,8),true,(96859/500000)⟩⟩, ⟨.polynomial 74,[41, 239, 249, 5, 15],⟨areaIndex (0,5,7),true,(61031/500000)⟩⟩,
    ⟨.polynomial 75,[236, 5, 234, 39, 38],⟨areaIndex (2,3,4),true,(235501/1000000)⟩⟩, ⟨.polynomial 11,[41, 47, 235, 227, 181],⟨areaIndex (2,3,9),true,(6697/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(6697/50000)⟩, ⟨areaIndex (2,3,4),true,(235501/1000000)⟩, ⟨areaIndex (0,5,7),true,(61031/500000)⟩,
    ⟨areaIndex (0,1,8),true,(96859/500000)⟩, ⟨areaIndex (4,7,8),true,(318393/1000000)⟩, ⟨areaIndex (4,6,9),false,(149237/500000)⟩,
    ⟨areaIndex (3,4,6),false,(58641/100000)⟩, ⟨areaIndex (2,4,8),true,(22227/50000)⟩, ⟨areaIndex (0,5,9),true,(181977/500000)⟩,
    ⟨areaIndex (0,4,8),true,(28893/62500)⟩, ⟨areaIndex (1,8,9),false,(116467/500000)⟩, ⟨areaIndex (4,7,9),true,(132393/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 13,[232, 229, 7, 75, 185],⟨areaIndex (2,7,8),true,(140323/1000000)⟩⟩, ⟨.polynomial 14,[70, 16, 229, 228, 40],⟨areaIndex (2,5,7),true,(14871/100000)⟩⟩,
    ⟨.polynomial 15,[240, 39, 238, 73, 191],⟨areaIndex (3,6,8),true,(108453/500000)⟩⟩, ⟨.polynomial 16,[41, 219, 226, 221, 180],⟨areaIndex (3,4,7),true,(176649/1000000)⟩⟩,
    ⟨.polynomial 76,[222, 35, 39, 220, 181],⟨areaIndex (3,7,8),true,(23179/200000)⟩⟩, ⟨.polynomial 99,[223, 34, 39, 221, 182],⟨areaIndex (3,7,9),true,(109383/1000000)⟩⟩,
    ⟨.polynomial 100,[7, 213, 13, 226, 184],⟨areaIndex (2,4,9),true,(37093/200000)⟩⟩, ⟨.polynomial 21,[3, 214, 227, 11, 185],⟨areaIndex (4,7,9),true,(135011/1000000)⟩⟩,
    ⟨.polynomial 101,[52, 210, 16, 227, 21],⟨areaIndex (0,5,6),true,(53879/500000)⟩⟩, ⟨.polynomial 22,[51, 211, 237, 228, 22],⟨areaIndex (2,5,6),true,(82273/500000)⟩⟩,
    ⟨.polynomial 23,[245, 213, 0, 35, 192],⟨areaIndex (4,5,6),true,(4029/25000)⟩⟩, ⟨.polynomial 102,[47, 213, 230, 216, 24],⟨areaIndex (5,1,6),true,(47483/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,1,6),true,(47483/500000)⟩, ⟨areaIndex (4,5,6),true,(4029/25000)⟩, ⟨areaIndex (2,5,6),true,(82273/500000)⟩,
    ⟨areaIndex (0,5,6),true,(53879/500000)⟩, ⟨areaIndex (4,7,9),true,(135011/1000000)⟩, ⟨areaIndex (2,4,9),true,(37093/200000)⟩,
    ⟨areaIndex (3,7,9),true,(109383/1000000)⟩, ⟨areaIndex (3,7,8),true,(23179/200000)⟩, ⟨areaIndex (3,4,7),true,(176649/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(108453/500000)⟩, ⟨areaIndex (2,5,7),true,(14871/100000)⟩, ⟨areaIndex (2,7,8),true,(140323/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 103,[48, 70, 228, 32, 42],⟨areaIndex (5,1,7),true,(69157/500000)⟩⟩, ⟨.polynomial 104,[45, 71, 229, 79, 43],⟨areaIndex (1,6,7),true,(103489/1000000)⟩⟩,
    ⟨.polynomial 26,[225, 67, 224, 212, 37],⟨areaIndex (1,6,8),true,(81573/500000)⟩⟩, ⟨.polynomial 27,[268, 37, 263, 12, 21],⟨areaIndex (0,6,8),true,(209141/1000000)⟩⟩,
    ⟨.polynomial 30,[248, 220, 243, 42, 182],⟨areaIndex (4,6,7),true,(2571/20000)⟩⟩, ⟨.polynomial 33,[20, 21, 260, 227, 207],⟨areaIndex (1,7,8),true,(34797/200000)⟩⟩,
    ⟨.polynomial 81,[27, 214, 2, 225, 42],⟨areaIndex (0,8,9),true,(64367/500000)⟩⟩, ⟨.polynomial 82,[56, 4, 50, 41, 191],⟨areaIndex (3,6,8),true,(24723/100000)⟩⟩,
    ⟨.polynomial 35,[57, 73, 51, 227, 192],⟨areaIndex (3,8,9),true,(21347/200000)⟩⟩, ⟨.polynomial 105,[49, 31, 228, 41, 231],⟨areaIndex (5,8,9),false,(84429/500000)⟩⟩,
    ⟨.polynomial 106,[26, 222, 229, 41, 50],⟨areaIndex (7,8,9),true,(5877/62500)⟩⟩, ⟨.polynomial 83,[45, 5, 27, 8, 195],⟨areaIndex (6,7,8),true,(78981/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(78981/500000)⟩, ⟨areaIndex (7,8,9),true,(5877/62500)⟩, ⟨areaIndex (5,8,9),false,(84429/500000)⟩,
    ⟨areaIndex (3,8,9),true,(21347/200000)⟩, ⟨areaIndex (3,6,8),true,(24723/100000)⟩, ⟨areaIndex (0,8,9),true,(64367/500000)⟩,
    ⟨areaIndex (1,7,8),true,(34797/200000)⟩, ⟨areaIndex (4,6,7),true,(2571/20000)⟩, ⟨areaIndex (0,6,8),true,(209141/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(81573/500000)⟩, ⟨areaIndex (1,6,7),true,(103489/1000000)⟩, ⟨areaIndex (5,1,7),true,(69157/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 36,[234, 220, 231, 9, 48],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 37,[129, 232, 6, 245, 200],⟨areaIndex (0,4,9),true,(6341/25000)⟩⟩,
    ⟨.polynomial 85,[0, 222, 43, 233, 31],⟨areaIndex (0,8,9),true,(66097/500000)⟩⟩, ⟨.polynomial 40,[20, 227, 255, 234, 54],⟨areaIndex (2,8,9),true,(91601/500000)⟩⟩,
    ⟨.polynomial 40,[21, 228, 256, 235, 126],⟨areaIndex (4,5,9),true,(18919/62500)⟩⟩, ⟨.polynomial 107,[58, 225, 8, 227, 39],⟨areaIndex (3,6,9),true,(23747/125000)⟩⟩,
    ⟨.polynomial 41,[177, 226, 237, 228, 40],⟨areaIndex (4,6,9),true,(94133/500000)⟩⟩, ⟨.polynomial 86,[286, 274, 30],⟨areaIndex (0,2,8),true,(326323/1000000)⟩⟩,
    ⟨.polynomial 42,[284, 34, 250],⟨areaIndex (0,3,5),true,(154031/500000)⟩⟩, ⟨.polynomial 108,[285, 275, 27],⟨areaIndex (0,3,9),true,(295383/1000000)⟩⟩,
    ⟨.polynomial 87,[52, 7, 209],⟨areaIndex (0,3,8),false,(530613/1000000)⟩⟩, ⟨.polynomial 43,[272, 33, 253],⟨areaIndex (2,3,5),true,(33471/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(33471/100000)⟩, ⟨areaIndex (0,3,8),false,(530613/1000000)⟩, ⟨areaIndex (0,3,9),true,(295383/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(154031/500000)⟩, ⟨areaIndex (0,2,8),true,(326323/1000000)⟩, ⟨areaIndex (4,6,9),true,(94133/500000)⟩,
    ⟨areaIndex (3,6,9),true,(23747/125000)⟩, ⟨areaIndex (4,5,9),true,(18919/62500)⟩, ⟨areaIndex (2,8,9),true,(91601/500000)⟩,
    ⟨areaIndex (0,8,9),true,(66097/500000)⟩, ⟨areaIndex (0,4,9),true,(6341/25000)⟩, ⟨areaIndex (1,8,9),true,(164343/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 46,[268, 263, 19],⟨areaIndex (2,4,6),true,(6291/20000)⟩⟩, ⟨.polynomial 47,[27, 219, 240],⟨areaIndex (2,6,8),false,(319377/500000)⟩⟩,
    ⟨.polynomial 48,[28, 219, 240],⟨areaIndex (2,6,9),false,(534027/1000000)⟩⟩, ⟨.polynomial 109,[267, 11, 17],⟨areaIndex (2,5,8),true,(88543/125000)⟩⟩,
    ⟨.polynomial 110,[218, 75, 65],⟨areaIndex (3,4,5),true,(54407/100000)⟩⟩, ⟨.polynomial 50,[219, 72, 251],⟨areaIndex (3,4,1),true,(180299/250000)⟩⟩,
    ⟨.polynomial 88,[262, 21, 249],⟨areaIndex (3,4,8),true,(58547/200000)⟩⟩, ⟨.polynomial 89,[261, 259, 30],⟨areaIndex (3,5,1),true,(162157/500000)⟩⟩,
    ⟨.polynomial 51,[263, 24, 247],⟨areaIndex (3,5,8),true,(43323/100000)⟩⟩, ⟨.polynomial 90,[264, 15, 247],⟨areaIndex (3,5,9),true,(46997/125000)⟩⟩,
    ⟨.polynomial 91,[59, 221, 246],⟨areaIndex (3,5,8),false,(318607/500000)⟩⟩, ⟨.polynomial 52,[263, 262, 33],⟨areaIndex (3,1,6),true,(289489/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(289489/1000000)⟩, ⟨areaIndex (3,5,8),false,(318607/500000)⟩, ⟨areaIndex (3,5,9),true,(46997/125000)⟩,
    ⟨areaIndex (3,5,8),true,(43323/100000)⟩, ⟨areaIndex (3,5,1),true,(162157/500000)⟩, ⟨areaIndex (3,4,8),true,(58547/200000)⟩,
    ⟨areaIndex (3,4,1),true,(180299/250000)⟩, ⟨areaIndex (3,4,5),true,(54407/100000)⟩, ⟨areaIndex (2,5,8),true,(88543/125000)⟩,
    ⟨areaIndex (2,6,9),false,(534027/1000000)⟩, ⟨areaIndex (2,6,8),false,(319377/500000)⟩, ⟨areaIndex (2,4,6),true,(6291/20000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 53,[264, 43, 30],⟨areaIndex (3,1,8),true,(2393/6250)⟩⟩, ⟨.polynomial 92,[61, 224, 24],⟨areaIndex (3,1,8),false,(297231/500000)⟩⟩,
    ⟨.polynomial 92,[1, 225, 25],⟨areaIndex (3,1,9),true,(392223/1000000)⟩⟩, ⟨.polynomial 93,[225, 223, 71],⟨areaIndex (4,5,8),false,(154439/250000)⟩⟩,
    ⟨.polynomial 93,[226, 77, 224],⟨areaIndex (5,1,8),false,(473463/1000000)⟩⟩, ⟨.polynomial 94,[24, 76, 258],⟨areaIndex (4,5,1),true,(9723/100000)⟩⟩,
    ⟨.polynomial 94,[228, 77, 259],⟨areaIndex (4,5,9),false,(21559/50000)⟩⟩, ⟨.polynomial 54,[44, 38, 259],⟨areaIndex (4,5,7),true,(38271/100000)⟩⟩,
    ⟨.polynomial 95,[27, 263, 256],⟨areaIndex (4,5,8),true,(7636/15625)⟩⟩, ⟨.polynomial 56,[268, 229, 42],⟨areaIndex (4,6,8),false,(19089/40000)⟩⟩,
    ⟨.polynomial 57,[230, 265, 33],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 58,[28, 266, 255],⟨areaIndex (4,6,8),true,(187133/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(187133/500000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩, ⟨areaIndex (4,6,8),false,(19089/40000)⟩,
    ⟨areaIndex (4,5,8),true,(7636/15625)⟩, ⟨areaIndex (4,5,7),true,(38271/100000)⟩, ⟨areaIndex (4,5,9),false,(21559/50000)⟩,
    ⟨areaIndex (4,5,1),true,(9723/100000)⟩, ⟨areaIndex (5,1,8),false,(473463/1000000)⟩, ⟨areaIndex (4,5,8),false,(154439/250000)⟩,
    ⟨areaIndex (3,1,9),true,(392223/1000000)⟩, ⟨areaIndex (3,1,8),false,(297231/500000)⟩, ⟨areaIndex (3,1,8),true,(2393/6250)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 59,[52, 267, 37],⟨areaIndex (4,7,8),true,(322043/1000000)⟩⟩, ⟨.polynomial 60,[49, 264, 46],⟨areaIndex (5,1,8),true,(43889/125000)⟩⟩,
    ⟨.polynomial 111,[50, 264, 260],⟨areaIndex (5,1,9),true,(140483/500000)⟩⟩, ⟨.polynomial 96,[267, 266, 39],⟨areaIndex (5,7,8),true,(171981/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[257, 29, 235, 234, 233, 232],⟨areaIndex (0,3,9),false,(15753/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[318, 313, 49, 236, 235, 234, 233],⟨areaIndex (0,6,9),true,(87701/500000)⟩⟩,
    ⟨.polynomial 64,[32, 39],⟨areaIndex (0,4,9),true,(128273/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[304, 299, 66, 238, 237, 236, 235],⟨areaIndex (2,7,9),true,(52953/500000)⟩⟩,
    ⟨.polynomial 97,[68, 40],⟨areaIndex (2,4,9),true,(38057/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[249, 22, 240, 239, 238, 237],⟨areaIndex (3,5,9),false,(569853/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[249, 20, 241, 240, 239, 238],⟨areaIndex (3,1,9),false,(300473/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[29, 281, 242, 241, 240, 239],⟨areaIndex (4,1,9),true,(192981/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(192981/500000)⟩, ⟨areaIndex (3,1,9),false,(300473/500000)⟩, ⟨areaIndex (3,5,9),false,(569853/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(38057/200000)⟩, ⟨areaIndex (2,7,9),true,(52953/500000)⟩, ⟨areaIndex (0,4,9),true,(128273/500000)⟩,
    ⟨areaIndex (0,6,9),true,(87701/500000)⟩, ⟨areaIndex (0,3,9),false,(15753/31250)⟩, ⟨areaIndex (5,7,8),true,(171981/500000)⟩,
    ⟨areaIndex (5,1,9),true,(140483/500000)⟩, ⟨areaIndex (5,1,8),true,(43889/125000)⟩, ⟨areaIndex (4,7,8),true,(322043/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[68, 11, 243, 242, 241, 240],⟨areaIndex (4,7,9),true,(68003/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[24, 245, 244, 243, 242, 241],⟨areaIndex (1,8,9),false,(228929/1000000)⟩⟩,
    ⟨.polynomial 67,[7, 47, 281],⟨areaIndex (0,4,8),true,(24087/50000)⟩⟩, ⟨.polynomial 68,[66, 9, 277],⟨areaIndex (0,5,9),true,(2351/6250)⟩⟩,
    ⟨.polynomial 98,[7, 48, 283],⟨areaIndex (2,4,8),true,(466487/1000000)⟩⟩, ⟨.polynomial 4,[256, 29, 288],⟨areaIndex (3,4,6),false,(116583/200000)⟩⟩,
    ⟨.polynomial 70,[19, 289, 276],⟨areaIndex (4,6,9),false,(72507/250000)⟩⟩, ⟨.polynomial 72,[6, 286, 56],⟨areaIndex (4,7,8),true,(161519/500000)⟩⟩,
    ⟨.polynomial 73,[336, 5, 48, 329, 274],⟨areaIndex (0,1,8),true,(201209/1000000)⟩⟩, ⟨.polynomial 74,[48, 323, 333, 5, 16],⟨areaIndex (0,5,7),true,(126231/1000000)⟩⟩,
    ⟨.polynomial 8,[339, 316, 338, 83, 276],⟨areaIndex (2,3,1),true,(32009/250000)⟩⟩, ⟨.polynomial 75,[321, 6, 319, 46, 45],⟨areaIndex (2,3,4),true,(249553/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(249553/1000000)⟩, ⟨areaIndex (2,3,1),true,(32009/250000)⟩, ⟨areaIndex (0,5,7),true,(126231/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(201209/1000000)⟩, ⟨areaIndex (4,7,8),true,(161519/500000)⟩, ⟨areaIndex (4,6,9),false,(72507/250000)⟩,
    ⟨areaIndex (3,4,6),false,(116583/200000)⟩, ⟨areaIndex (2,4,8),true,(466487/1000000)⟩, ⟨areaIndex (0,5,9),true,(2351/6250)⟩,
    ⟨areaIndex (0,4,8),true,(24087/50000)⟩, ⟨areaIndex (1,8,9),false,(228929/1000000)⟩, ⟨areaIndex (4,7,9),true,(68003/500000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 11,[48, 56, 320, 312, 266],⟨areaIndex (2,3,9),true,(140423/1000000)⟩⟩, ⟨.polynomial 13,[317, 45, 8, 83, 270],⟨areaIndex (2,7,8),true,(30179/200000)⟩⟩,
    ⟨.polynomial 14,[76, 18, 314, 313, 47],⟨areaIndex (2,5,7),true,(153491/1000000)⟩⟩, ⟨.polynomial 16,[46, 303, 45, 305, 264],⟨areaIndex (3,4,7),true,(95511/500000)⟩⟩,
    ⟨.polynomial 76,[306, 39, 43, 304, 265],⟨areaIndex (3,7,8),true,(123211/1000000)⟩⟩, ⟨.polynomial 99,[307, 38, 43, 305, 266],⟨areaIndex (3,7,9),true,(57989/500000)⟩⟩,
    ⟨.polynomial 100,[6, 297, 13, 310, 268],⟨areaIndex (2,4,9),true,(195283/1000000)⟩⟩, ⟨.polynomial 21,[3, 298, 311, 11, 269],⟨areaIndex (4,7,9),true,(70099/500000)⟩⟩,
    ⟨.polynomial 101,[59, 294, 16, 311, 22],⟨areaIndex (0,5,6),true,(22333/200000)⟩⟩, ⟨.polynomial 22,[57, 295, 321, 312, 23],⟨areaIndex (2,5,6),true,(33577/200000)⟩⟩,
    ⟨.polynomial 102,[50, 296, 313, 31, 24],⟨areaIndex (5,1,6),true,(98781/1000000)⟩⟩, ⟨.polynomial 112,[351, 53, 344, 12, 279],⟨areaIndex (0,3,1),true,(51897/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(51897/500000)⟩, ⟨areaIndex (5,1,6),true,(98781/1000000)⟩, ⟨areaIndex (2,5,6),true,(33577/200000)⟩,
    ⟨areaIndex (0,5,6),true,(22333/200000)⟩, ⟨areaIndex (4,7,9),true,(70099/500000)⟩, ⟨areaIndex (2,4,9),true,(195283/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(57989/500000)⟩, ⟨areaIndex (3,7,8),true,(123211/1000000)⟩, ⟨areaIndex (3,4,7),true,(95511/500000)⟩,
    ⟨areaIndex (2,5,7),true,(153491/1000000)⟩, ⟨areaIndex (2,7,8),true,(30179/200000)⟩, ⟨areaIndex (2,3,9),true,(140423/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 113,[0, 307, 345, 48, 275],⟨areaIndex (0,1,6),true,(4683/50000)⟩⟩, ⟨.polynomial 114,[276, 44, 48, 43, 307],⟨areaIndex (3,5,1),false,(30249/50000)⟩⟩,
    ⟨.polynomial 103,[54, 80, 314, 36, 48],⟨areaIndex (5,1,7),true,(18731/125000)⟩⟩, ⟨.polynomial 104,[51, 81, 315, 84, 49],⟨areaIndex (1,6,7),true,(110249/1000000)⟩⟩,
    ⟨.polynomial 26,[311, 75, 310, 298, 41],⟨areaIndex (1,6,8),true,(167691/1000000)⟩⟩, ⟨.polynomial 27,[354, 41, 349, 81, 23],⟨areaIndex (0,6,8),true,(109289/500000)⟩⟩,
    ⟨.polynomial 30,[334, 306, 329, 46, 268],⟨areaIndex (4,6,7),true,(135583/1000000)⟩⟩, ⟨.polynomial 33,[22, 23, 346, 313, 293],⟨areaIndex (1,7,8),true,(178561/1000000)⟩⟩,
    ⟨.polynomial 81,[29, 300, 2, 311, 46],⟨areaIndex (0,8,9),true,(5459/40000)⟩⟩, ⟨.polynomial 82,[62, 4, 56, 45, 277],⟨areaIndex (3,6,8),true,(262333/1000000)⟩⟩,
    ⟨.polynomial 35,[63, 81, 57, 313, 278],⟨areaIndex (3,8,9),true,(114153/1000000)⟩⟩, ⟨.polynomial 105,[55, 33, 314, 45, 317],⟨areaIndex (5,8,9),false,(19591/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(19591/125000)⟩, ⟨areaIndex (3,8,9),true,(114153/1000000)⟩, ⟨areaIndex (3,6,8),true,(262333/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(5459/40000)⟩, ⟨areaIndex (1,7,8),true,(178561/1000000)⟩, ⟨areaIndex (4,6,7),true,(135583/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(109289/500000)⟩, ⟨areaIndex (1,6,8),true,(167691/1000000)⟩, ⟨areaIndex (1,6,7),true,(110249/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(18731/125000)⟩, ⟨areaIndex (3,5,1),false,(30249/50000)⟩, ⟨areaIndex (0,1,6),true,(4683/50000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 106,[28, 308, 315, 44, 56],⟨areaIndex (7,8,9),true,(100413/1000000)⟩⟩, ⟨.polynomial 83,[49, 5, 29, 8, 281],⟨areaIndex (6,7,8),true,(164991/1000000)⟩⟩,
    ⟨.polynomial 36,[320, 306, 317, 9, 52],⟨areaIndex (1,8,9),true,(167923/1000000)⟩⟩, ⟨.polynomial 37,[77, 318, 6, 331, 286],⟨areaIndex (0,4,9),true,(129557/500000)⟩⟩,
    ⟨.polynomial 85,[0, 308, 46, 319, 33],⟨areaIndex (0,8,9),true,(139331/1000000)⟩⟩, ⟨.polynomial 40,[22, 313, 341, 320, 58],⟨areaIndex (2,8,9),true,(95903/500000)⟩⟩,
    ⟨.polynomial 40,[23, 314, 342, 321, 212],⟨areaIndex (4,5,9),true,(76521/250000)⟩⟩, ⟨.polynomial 107,[64, 311, 8, 313, 41],⟨areaIndex (3,6,9),true,(205709/1000000)⟩⟩,
    ⟨.polynomial 41,[44, 312, 323, 314, 42],⟨areaIndex (4,6,9),true,(194573/1000000)⟩⟩, ⟨.polynomial 86,[372, 360, 31],⟨areaIndex (0,2,8),true,(67379/200000)⟩⟩,
    ⟨.polynomial 42,[370, 36, 336],⟨areaIndex (0,3,5),true,(312231/1000000)⟩⟩, ⟨.polynomial 108,[371, 361, 29],⟨areaIndex (0,3,9),true,(150989/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(150989/500000)⟩, ⟨areaIndex (0,3,5),true,(312231/1000000)⟩, ⟨areaIndex (0,2,8),true,(67379/200000)⟩,
    ⟨areaIndex (4,6,9),true,(194573/1000000)⟩, ⟨areaIndex (3,6,9),true,(205709/1000000)⟩, ⟨areaIndex (4,5,9),true,(76521/250000)⟩,
    ⟨areaIndex (2,8,9),true,(95903/500000)⟩, ⟨areaIndex (0,8,9),true,(139331/1000000)⟩, ⟨areaIndex (0,4,9),true,(129557/500000)⟩,
    ⟨areaIndex (1,8,9),true,(167923/1000000)⟩, ⟨areaIndex (6,7,8),true,(164991/1000000)⟩, ⟨areaIndex (7,8,9),true,(100413/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 87,[55, 7, 295],⟨areaIndex (0,3,8),false,(103953/200000)⟩⟩, ⟨.polynomial 115,[369, 24, 332],⟨areaIndex (0,4,1),true,(13983/50000)⟩⟩,
    ⟨.polynomial 116,[29, 20, 325],⟨areaIndex (0,5,8),true,(423243/1000000)⟩⟩, ⟨.polynomial 43,[360, 36, 341],⟨areaIndex (2,3,5),true,(339491/1000000)⟩⟩,
    ⟨.polynomial 46,[356, 351, 21],⟨areaIndex (2,4,6),true,(321583/1000000)⟩⟩, ⟨.polynomial 47,[31, 307, 328],⟨areaIndex (2,6,8),false,(127083/200000)⟩⟩,
    ⟨.polynomial 48,[32, 307, 328],⟨areaIndex (2,6,9),false,(8292/15625)⟩⟩, ⟨.polynomial 109,[355, 13, 19],⟨areaIndex (2,5,8),true,(364539/500000)⟩⟩,
    ⟨.polynomial 117,[307, 84, 302],⟨areaIndex (3,4,5),false,(216699/250000)⟩⟩, ⟨.polynomial 110,[307, 84, 72],⟨areaIndex (3,4,5),true,(290467/500000)⟩⟩,
    ⟨.polynomial 50,[308, 81, 340],⟨areaIndex (3,4,1),true,(18397/25000)⟩⟩, ⟨.polynomial 88,[351, 24, 338],⟨areaIndex (3,4,8),true,(300153/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(300153/1000000)⟩, ⟨areaIndex (3,4,1),true,(18397/25000)⟩, ⟨areaIndex (3,4,5),true,(290467/500000)⟩,
    ⟨areaIndex (3,4,5),false,(216699/250000)⟩, ⟨areaIndex (2,5,8),true,(364539/500000)⟩, ⟨areaIndex (2,6,9),false,(8292/15625)⟩,
    ⟨areaIndex (2,6,8),false,(127083/200000)⟩, ⟨areaIndex (2,4,6),true,(321583/1000000)⟩, ⟨areaIndex (2,3,5),true,(339491/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(423243/1000000)⟩, ⟨areaIndex (0,4,1),true,(13983/50000)⟩, ⟨areaIndex (0,3,8),false,(103953/200000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 89,[350, 348, 33],⟨areaIndex (3,5,1),true,(41981/125000)⟩⟩, ⟨.polynomial 51,[352, 27, 336],⟨areaIndex (3,5,8),true,(448333/1000000)⟩⟩,
    ⟨.polynomial 90,[353, 18, 336],⟨areaIndex (3,5,9),true,(391709/1000000)⟩⟩, ⟨.polynomial 91,[65, 310, 335],⟨areaIndex (3,5,8),false,(631853/1000000)⟩⟩,
    ⟨.polynomial 52,[352, 351, 36],⟨areaIndex (3,1,6),true,(296249/1000000)⟩⟩, ⟨.polynomial 53,[353, 48, 33],⟨areaIndex (3,1,8),true,(98693/250000)⟩⟩,
    ⟨.polynomial 92,[67, 313, 27],⟨areaIndex (3,1,8),false,(588023/1000000)⟩⟩, ⟨.polynomial 92,[1, 314, 28],⟨areaIndex (3,1,9),true,(81539/200000)⟩⟩,
    ⟨.polynomial 93,[314, 312, 78],⟨areaIndex (4,5,8),false,(121593/200000)⟩⟩, ⟨.polynomial 93,[315, 84, 313],⟨areaIndex (5,1,8),false,(470373/1000000)⟩⟩,
    ⟨.polynomial 94,[27, 83, 79],⟨areaIndex (4,5,1),true,(55511/500000)⟩⟩, ⟨.polynomial 94,[317, 84, 80],⟨areaIndex (4,5,9),false,(13149/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(13149/31250)⟩, ⟨areaIndex (4,5,1),true,(55511/500000)⟩, ⟨areaIndex (5,1,8),false,(470373/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(121593/200000)⟩, ⟨areaIndex (3,1,9),true,(81539/200000)⟩, ⟨areaIndex (3,1,8),false,(588023/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(98693/250000)⟩, ⟨areaIndex (3,1,6),true,(296249/1000000)⟩, ⟨areaIndex (3,5,8),false,(631853/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(391709/1000000)⟩, ⟨areaIndex (3,5,8),true,(448333/1000000)⟩, ⟨areaIndex (3,5,1),true,(41981/125000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 95,[29, 351, 344],⟨areaIndex (4,5,8),true,(123021/250000)⟩⟩, ⟨.polynomial 56,[356, 317, 44],⟨areaIndex (4,6,8),false,(11817/25000)⟩⟩,
    ⟨.polynomial 57,[318, 353, 35],⟨areaIndex (4,1,9),false,(7382/15625)⟩⟩, ⟨.polynomial 58,[30, 354, 343],⟨areaIndex (4,6,8),true,(380573/1000000)⟩⟩,
    ⟨.polynomial 59,[56, 355, 39],⟨areaIndex (4,7,8),true,(333611/1000000)⟩⟩, ⟨.polynomial 60,[54, 352, 48],⟨areaIndex (5,1,8),true,(22467/62500)⟩⟩,
    ⟨.polynomial 111,[55, 352, 348],⟨areaIndex (5,1,9),true,(284781/1000000)⟩⟩, ⟨.polynomial 96,[355, 354, 41],⟨areaIndex (5,7,8),true,(350991/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[345, 31, 323, 322, 321, 320],⟨areaIndex (0,3,9),false,(250569/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[406, 401, 51, 324, 323, 322, 321],⟨areaIndex (0,6,9),true,(7119/40000)⟩⟩,
    ⟨.polynomial 64,[34, 41],⟨areaIndex (0,4,9),true,(52957/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[392, 387, 69, 326, 325, 324, 323],⟨areaIndex (2,7,9),true,(108789/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(108789/1000000)⟩, ⟨areaIndex (0,4,9),true,(52957/200000)⟩, ⟨areaIndex (0,6,9),true,(7119/40000)⟩,
    ⟨areaIndex (0,3,9),false,(250569/500000)⟩, ⟨areaIndex (5,7,8),true,(350991/1000000)⟩, ⟨areaIndex (5,1,9),true,(284781/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(22467/62500)⟩, ⟨areaIndex (4,7,8),true,(333611/1000000)⟩, ⟨areaIndex (4,6,8),true,(380573/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(7382/15625)⟩, ⟨areaIndex (4,6,8),false,(11817/25000)⟩, ⟨areaIndex (4,5,8),true,(123021/250000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 97,[71, 42],⟨areaIndex (2,4,9),true,(199337/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[28, 21, 328, 327, 326, 325],⟨areaIndex (3,5,9),false,(283161/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[337, 19, 329, 328, 327, 326],⟨areaIndex (3,1,9),false,(59919/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[28, 369, 330, 329, 328, 327],⟨areaIndex (4,1,9),true,(389967/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[72, 11, 331, 330, 329, 328],⟨areaIndex (4,7,9),true,(143081/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[23, 333, 332, 331, 330, 329],⟨areaIndex (1,8,9),false,(112843/500000)⟩⟩,
    ⟨.polynomial 67,[7, 49, 369],⟨areaIndex (0,4,8),true,(124279/250000)⟩⟩, ⟨.polynomial 68,[70, 9, 365],⟨areaIndex (0,5,9),true,(4783/12500)⟩⟩,
    ⟨.polynomial 98,[7, 50, 371],⟨areaIndex (2,4,8),true,(484143/1000000)⟩⟩, ⟨.polynomial 4,[344, 28, 376],⟨areaIndex (3,4,6),false,(115231/200000)⟩⟩,
    ⟨.polynomial 70,[19, 377, 364],⟨areaIndex (4,6,9),false,(17903/62500)⟩⟩, ⟨.polynomial 72,[6, 374, 58],⟨areaIndex (4,7,8),true,(168247/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(168247/500000)⟩, ⟨areaIndex (4,6,9),false,(17903/62500)⟩, ⟨areaIndex (3,4,6),false,(115231/200000)⟩,
    ⟨areaIndex (2,4,8),true,(484143/1000000)⟩, ⟨areaIndex (0,5,9),true,(4783/12500)⟩, ⟨areaIndex (0,4,8),true,(124279/250000)⟩,
    ⟨areaIndex (1,8,9),false,(112843/500000)⟩, ⟨areaIndex (4,7,9),true,(143081/1000000)⟩, ⟨areaIndex (4,1,9),true,(389967/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(59919/100000)⟩, ⟨areaIndex (3,5,9),false,(283161/500000)⟩, ⟨areaIndex (2,4,9),true,(199337/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 73,[424, 5, 50, 46, 362],⟨areaIndex (0,1,8),true,(8321/40000)⟩⟩, ⟨.polynomial 118,[50, 412, 421, 46, 48],⟨areaIndex (0,5,7),true,(32899/250000)⟩⟩,
    ⟨.polynomial 8,[427, 404, 426, 86, 364],⟨areaIndex (2,3,1),true,(32493/250000)⟩⟩, ⟨.polynomial 75,[409, 6, 407, 46, 45],⟨areaIndex (2,3,4),true,(129823/500000)⟩⟩,
    ⟨.polynomial 11,[48, 58, 408, 400, 354],⟨areaIndex (2,3,9),true,(144659/1000000)⟩⟩, ⟨.polynomial 13,[405, 45, 8, 86, 358],⟨areaIndex (2,7,8),true,(79279/500000)⟩⟩,
    ⟨.polynomial 14,[80, 18, 402, 401, 47],⟨areaIndex (2,5,7),true,(31207/200000)⟩⟩, ⟨.polynomial 16,[45, 391, 44, 393, 77],⟨areaIndex (3,4,7),true,(101213/500000)⟩⟩,
    ⟨.polynomial 76,[394, 38, 42, 392, 78],⟨areaIndex (3,7,8),true,(25921/200000)⟩⟩, ⟨.polynomial 99,[395, 37, 42, 393, 79],⟨areaIndex (3,7,9),true,(122887/1000000)⟩⟩,
    ⟨.polynomial 100,[6, 385, 13, 398, 356],⟨areaIndex (2,4,9),true,(202851/1000000)⟩⟩, ⟨.polynomial 21,[3, 386, 399, 11, 357],⟨areaIndex (4,7,9),true,(73489/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(73489/500000)⟩, ⟨areaIndex (2,4,9),true,(202851/1000000)⟩, ⟨areaIndex (3,7,9),true,(122887/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(25921/200000)⟩, ⟨areaIndex (3,4,7),true,(101213/500000)⟩, ⟨areaIndex (2,5,7),true,(31207/200000)⟩,
    ⟨areaIndex (2,7,8),true,(79279/500000)⟩, ⟨areaIndex (2,3,9),true,(144659/1000000)⟩, ⟨areaIndex (2,3,4),true,(129823/500000)⟩,
    ⟨areaIndex (2,3,1),true,(32493/250000)⟩, ⟨areaIndex (0,5,7),true,(32899/250000)⟩, ⟨areaIndex (0,1,8),true,(8321/40000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 101,[61, 382, 16, 399, 22],⟨areaIndex (0,5,6),true,(114109/1000000)⟩⟩, ⟨.polynomial 22,[57, 383, 409, 400, 23],⟨areaIndex (2,5,6),true,(169717/1000000)⟩⟩,
    ⟨.polynomial 119,[49, 385, 401, 32, 46],⟨areaIndex (5,1,6),true,(102341/1000000)⟩⟩, ⟨.polynomial 112,[439, 52, 61, 12, 367],⟨areaIndex (0,3,1),true,(21161/200000)⟩⟩,
    ⟨.polynomial 113,[0, 395, 62, 47, 363],⟨areaIndex (0,1,6),true,(9601/100000)⟩⟩, ⟨.polynomial 114,[364, 43, 47, 42, 395],⟨areaIndex (3,5,1),false,(59117/100000)⟩⟩,
    ⟨.polynomial 103,[53, 82, 402, 36, 47],⟨areaIndex (5,1,7),true,(158837/1000000)⟩⟩, ⟨.polynomial 104,[50, 83, 403, 86, 48],⟨areaIndex (1,6,7),true,(116481/1000000)⟩⟩,
    ⟨.polynomial 26,[399, 77, 398, 386, 41],⟨areaIndex (1,6,8),true,(169667/1000000)⟩⟩, ⟨.polynomial 27,[442, 41, 437, 83, 23],⟨areaIndex (0,6,8),true,(113317/500000)⟩⟩,
    ⟨.polynomial 120,[65, 80, 417, 42, 64],⟨areaIndex (4,6,7),true,(69601/500000)⟩⟩, ⟨.polynomial 33,[22, 23, 434, 401, 381],⟨areaIndex (1,7,8),true,(92727/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(92727/500000)⟩, ⟨areaIndex (4,6,7),true,(69601/500000)⟩, ⟨areaIndex (0,6,8),true,(113317/500000)⟩,
    ⟨areaIndex (1,6,8),true,(169667/1000000)⟩, ⟨areaIndex (1,6,7),true,(116481/1000000)⟩, ⟨areaIndex (5,1,7),true,(158837/1000000)⟩,
    ⟨areaIndex (3,5,1),false,(59117/100000)⟩, ⟨areaIndex (0,1,6),true,(9601/100000)⟩, ⟨areaIndex (0,3,1),true,(21161/200000)⟩,
    ⟨areaIndex (5,1,6),true,(102341/1000000)⟩, ⟨areaIndex (2,5,6),true,(169717/1000000)⟩, ⟨areaIndex (0,5,6),true,(114109/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 81,[29, 388, 2, 399, 46],⟨areaIndex (0,8,9),true,(71199/500000)⟩⟩, ⟨.polynomial 82,[61, 4, 55, 45, 365],⟨areaIndex (3,6,8),true,(137151/500000)⟩⟩,
    ⟨.polynomial 35,[62, 83, 56, 401, 366],⟨areaIndex (3,8,9),true,(118789/1000000)⟩⟩, ⟨.polynomial 105,[54, 33, 402, 45, 405],⟨areaIndex (5,8,9),false,(149537/1000000)⟩⟩,
    ⟨.polynomial 106,[28, 396, 403, 44, 55],⟨areaIndex (7,8,9),true,(26291/250000)⟩⟩, ⟨.polynomial 83,[49, 5, 29, 8, 369],⟨areaIndex (6,7,8),true,(174087/1000000)⟩⟩,
    ⟨.polynomial 36,[408, 394, 405, 9, 52],⟨areaIndex (1,8,9),true,(84963/500000)⟩⟩, ⟨.polynomial 37,[79, 406, 6, 419, 374],⟨areaIndex (0,4,9),true,(2133/8000)⟩⟩,
    ⟨.polynomial 85,[0, 396, 46, 407, 33],⟨areaIndex (0,8,9),true,(72173/500000)⟩⟩, ⟨.polynomial 40,[22, 401, 429, 408, 57],⟨areaIndex (2,8,9),true,(7929/40000)⟩⟩,
    ⟨.polynomial 40,[23, 402, 430, 409, 300],⟨areaIndex (4,5,9),true,(19293/62500)⟩⟩, ⟨.polynomial 41,[43, 399, 410, 401, 41],⟨areaIndex (4,6,9),true,(199019/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(199019/1000000)⟩, ⟨areaIndex (4,5,9),true,(19293/62500)⟩, ⟨areaIndex (2,8,9),true,(7929/40000)⟩,
    ⟨areaIndex (0,8,9),true,(72173/500000)⟩, ⟨areaIndex (0,4,9),true,(2133/8000)⟩, ⟨areaIndex (1,8,9),true,(84963/500000)⟩,
    ⟨areaIndex (6,7,8),true,(174087/1000000)⟩, ⟨areaIndex (7,8,9),true,(26291/250000)⟩, ⟨areaIndex (5,8,9),false,(149537/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118789/1000000)⟩, ⟨areaIndex (3,6,8),true,(137151/500000)⟩, ⟨areaIndex (0,8,9),true,(71199/500000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 86,[459, 447, 30],⟨areaIndex (0,2,8),true,(172279/500000)⟩⟩, ⟨.polynomial 42,[457, 35, 423],⟨areaIndex (0,3,5),true,(79399/250000)⟩⟩,
    ⟨.polynomial 108,[458, 448, 28],⟨areaIndex (0,3,9),true,(308887/1000000)⟩⟩, ⟨.polynomial 87,[54, 6, 382],⟨areaIndex (0,3,8),false,(31987/62500)⟩⟩,
    ⟨.polynomial 115,[456, 23, 419],⟨areaIndex (0,4,1),true,(28201/100000)⟩⟩, ⟨.polynomial 43,[446, 34, 427],⟨areaIndex (2,3,5),true,(68407/200000)⟩⟩,
    ⟨.polynomial 46,[442, 437, 19],⟨areaIndex (2,4,6),true,(162601/500000)⟩⟩, ⟨.polynomial 47,[29, 393, 414],⟨areaIndex (2,6,8),false,(633583/1000000)⟩⟩,
    ⟨.polynomial 48,[30, 393, 414],⟨areaIndex (2,6,9),false,(66107/125000)⟩⟩, ⟨.polynomial 109,[441, 11, 17],⟨areaIndex (2,5,8),true,(23209/31250)⟩⟩,
    ⟨.polynomial 117,[393, 81, 388],⟨areaIndex (3,4,5),false,(427631/500000)⟩⟩, ⟨.polynomial 110,[393, 81, 70],⟨areaIndex (3,4,5),true,(599417/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(599417/1000000)⟩, ⟨areaIndex (3,4,5),false,(427631/500000)⟩, ⟨areaIndex (2,5,8),true,(23209/31250)⟩,
    ⟨areaIndex (2,6,9),false,(66107/125000)⟩, ⟨areaIndex (2,6,8),false,(633583/1000000)⟩, ⟨areaIndex (2,4,6),true,(162601/500000)⟩,
    ⟨areaIndex (2,3,5),true,(68407/200000)⟩, ⟨areaIndex (0,4,1),true,(28201/100000)⟩, ⟨areaIndex (0,3,8),false,(31987/62500)⟩,
    ⟨areaIndex (0,3,9),true,(308887/1000000)⟩, ⟨areaIndex (0,3,5),true,(79399/250000)⟩, ⟨areaIndex (0,2,8),true,(172279/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 50,[394, 78, 426],⟨areaIndex (3,4,1),true,(186943/250000)⟩⟩, ⟨.polynomial 88,[437, 22, 424],⟨areaIndex (3,4,8),true,(304789/1000000)⟩⟩,
    ⟨.polynomial 89,[436, 434, 31],⟨areaIndex (3,5,1),true,(344837/1000000)⟩⟩, ⟨.polynomial 51,[438, 25, 422],⟨areaIndex (3,5,8),true,(230151/500000)⟩⟩,
    ⟨.polynomial 91,[62, 395, 420],⟨areaIndex (3,5,8),false,(314161/500000)⟩⟩, ⟨.polynomial 52,[437, 436, 33],⟨areaIndex (3,1,6),true,(302481/1000000)⟩⟩,
    ⟨.polynomial 53,[438, 45, 30],⟨areaIndex (3,1,8),true,(408059/1000000)⟩⟩, ⟨.polynomial 92,[64, 398, 24],⟨areaIndex (3,1,8),false,(73033/125000)⟩⟩,
    ⟨.polynomial 93,[398, 396, 74],⟨areaIndex (4,5,8),false,(119921/200000)⟩⟩, ⟨.polynomial 93,[399, 80, 397],⟨areaIndex (5,1,8),false,(466993/1000000)⟩⟩,
    ⟨.polynomial 94,[23, 79, 75],⟨areaIndex (4,5,1),true,(121021/1000000)⟩⟩, ⟨.polynomial 94,[401, 80, 76],⟨areaIndex (4,5,9),false,(413373/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(413373/1000000)⟩, ⟨areaIndex (4,5,1),true,(121021/1000000)⟩, ⟨areaIndex (5,1,8),false,(466993/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(119921/200000)⟩, ⟨areaIndex (3,1,8),false,(73033/125000)⟩, ⟨areaIndex (3,1,8),true,(408059/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(302481/1000000)⟩, ⟨areaIndex (3,5,8),false,(314161/500000)⟩, ⟨areaIndex (3,5,8),true,(230151/500000)⟩,
    ⟨areaIndex (3,5,1),true,(344837/1000000)⟩, ⟨areaIndex (3,4,8),true,(304789/1000000)⟩, ⟨areaIndex (3,4,1),true,(186943/250000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 95,[25, 435, 428],⟨areaIndex (4,5,8),true,(15459/31250)⟩⟩, ⟨.polynomial 56,[440, 401, 40],⟨areaIndex (4,6,8),false,(29419/62500)⟩⟩,
    ⟨.polynomial 57,[402, 437, 31],⟨areaIndex (4,1,9),false,(94089/200000)⟩⟩, ⟨.polynomial 58,[27, 438, 427],⟨areaIndex (4,6,8),true,(385019/1000000)⟩⟩,
    ⟨.polynomial 59,[52, 439, 35],⟨areaIndex (4,7,8),true,(172571/500000)⟩⟩, ⟨.polynomial 60,[50, 436, 44],⟨areaIndex (5,1,8),true,(22813/62500)⟩⟩,
    ⟨.polynomial 111,[51, 436, 432],⟨areaIndex (5,1,9),true,(288341/1000000)⟩⟩, ⟨.polynomial 96,[439, 438, 37],⟨areaIndex (5,7,8),true,(360087/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[429, 28, 407, 406, 405, 404],⟨areaIndex (0,3,9),false,(498963/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[490, 485, 47, 408, 407, 406, 405],⟨areaIndex (0,6,9),true,(45043/250000)⟩⟩,
    ⟨.polynomial 64,[31, 37],⟨areaIndex (0,4,9),true,(271939/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[476, 471, 65, 410, 409, 408, 407],⟨areaIndex (2,7,9),true,(110879/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(110879/1000000)⟩, ⟨areaIndex (0,4,9),true,(271939/1000000)⟩, ⟨areaIndex (0,6,9),true,(45043/250000)⟩,
    ⟨areaIndex (0,3,9),false,(498963/1000000)⟩, ⟨areaIndex (5,7,8),true,(360087/1000000)⟩, ⟨areaIndex (5,1,9),true,(288341/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(22813/62500)⟩, ⟨areaIndex (4,7,8),true,(172571/500000)⟩, ⟨areaIndex (4,6,8),true,(385019/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(94089/200000)⟩, ⟨areaIndex (4,6,8),false,(29419/62500)⟩, ⟨areaIndex (4,5,8),true,(15459/31250)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 97,[67, 38],⟨areaIndex (2,4,9),true,(20573/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[26, 20, 412, 411, 410, 409],⟨areaIndex (3,5,9),false,(140029/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[421, 18, 413, 412, 411, 410],⟨areaIndex (3,1,9),false,(119633/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[26, 453, 414, 413, 412, 411],⟨areaIndex (4,1,9),true,(39321/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[68, 11, 415, 414, 413, 412],⟨areaIndex (4,7,9),true,(18667/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[22, 417, 416, 415, 414, 413],⟨areaIndex (1,8,9),false,(111031/500000)⟩⟩,
    ⟨.polynomial 67,[7, 45, 453],⟨areaIndex (0,4,8),true,(101857/200000)⟩⟩, ⟨.polynomial 68,[66, 9, 449],⟨areaIndex (0,5,9),true,(387281/1000000)⟩⟩,
    ⟨.polynomial 98,[7, 46, 455],⟨areaIndex (2,4,8),true,(99391/200000)⟩⟩, ⟨.polynomial 4,[428, 27, 460],⟨areaIndex (3,4,6),false,(569923/1000000)⟩⟩,
    ⟨.polynomial 121,[26, 466, 58],⟨areaIndex (3,7,8),false,(30581/100000)⟩⟩, ⟨.polynomial 72,[6, 458, 54],⟨areaIndex (4,7,8),true,(139/400)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(139/400)⟩, ⟨areaIndex (3,7,8),false,(30581/100000)⟩, ⟨areaIndex (3,4,6),false,(569923/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(99391/200000)⟩, ⟨areaIndex (0,5,9),true,(387281/1000000)⟩, ⟨areaIndex (0,4,8),true,(101857/200000)⟩,
    ⟨areaIndex (1,8,9),false,(111031/500000)⟩, ⟨areaIndex (4,7,9),true,(18667/125000)⟩, ⟨areaIndex (4,1,9),true,(39321/100000)⟩,
    ⟨areaIndex (3,1,9),false,(119633/200000)⟩, ⟨areaIndex (3,5,9),false,(140029/250000)⟩, ⟨areaIndex (2,4,9),true,(20573/100000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 73,[508, 5, 47, 43, 446],⟨areaIndex (0,1,8),true,(8563/40000)⟩⟩, ⟨.polynomial 8,[510, 487, 509, 81, 447],⟨areaIndex (2,3,1),true,(65681/500000)⟩⟩,
    ⟨.polynomial 75,[492, 5, 490, 43, 42],⟨areaIndex (2,3,4),true,(26657/100000)⟩⟩, ⟨.polynomial 11,[45, 53, 491, 483, 437],⟨areaIndex (2,3,9),true,(147653/1000000)⟩⟩,
    ⟨.polynomial 13,[488, 42, 7, 81, 441],⟨areaIndex (2,7,8),true,(6543/40000)⟩⟩, ⟨.polynomial 14,[75, 17, 485, 484, 44],⟨areaIndex (2,5,7),true,(157623/1000000)⟩⟩,
    ⟨.polynomial 16,[42, 474, 41, 476, 72],⟨areaIndex (3,4,7),true,(211933/1000000)⟩⟩, ⟨.polynomial 76,[477, 36, 39, 475, 73],⟨areaIndex (3,7,8),true,(68303/500000)⟩⟩,
    ⟨.polynomial 100,[5, 467, 11, 480, 438],⟨areaIndex (2,4,9),true,(104117/500000)⟩⟩, ⟨.polynomial 21,[2, 468, 481, 9, 439],⟨areaIndex (4,7,9),true,(38143/250000)⟩⟩,
    ⟨.polynomial 101,[56, 464, 14, 481, 20],⟨areaIndex (0,5,6),true,(23407/200000)⟩⟩, ⟨.polynomial 22,[53, 465, 491, 482, 21],⟨areaIndex (2,5,6),true,(8601/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(8601/50000)⟩, ⟨areaIndex (0,5,6),true,(23407/200000)⟩, ⟨areaIndex (4,7,9),true,(38143/250000)⟩,
    ⟨areaIndex (2,4,9),true,(104117/500000)⟩, ⟨areaIndex (3,7,8),true,(68303/500000)⟩, ⟨areaIndex (3,4,7),true,(211933/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(157623/1000000)⟩, ⟨areaIndex (2,7,8),true,(6543/40000)⟩, ⟨areaIndex (2,3,9),true,(147653/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(26657/100000)⟩, ⟨areaIndex (2,3,1),true,(65681/500000)⟩, ⟨areaIndex (0,1,8),true,(8563/40000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 102,[45, 466, 483, 29, 22],⟨areaIndex (5,1,6),true,(10513/100000)⟩⟩, ⟨.polynomial 112,[521, 48, 56, 11, 449],⟨areaIndex (0,3,1),true,(53813/500000)⟩⟩,
    ⟨.polynomial 113,[0, 477, 57, 44, 445],⟨areaIndex (0,1,6),true,(98727/1000000)⟩⟩, ⟨.polynomial 114,[446, 41, 44, 40, 477],⟨areaIndex (3,5,1),false,(578463/1000000)⟩⟩,
    ⟨.polynomial 103,[49, 76, 484, 34, 44],⟨areaIndex (5,1,7),true,(41889/250000)⟩⟩, ⟨.polynomial 104,[47, 77, 485, 80, 45],⟨areaIndex (1,6,7),true,(61509/500000)⟩⟩,
    ⟨.polynomial 26,[481, 71, 480, 468, 39],⟨areaIndex (1,6,8),true,(34157/200000)⟩⟩, ⟨.polynomial 27,[524, 39, 519, 77, 21],⟨areaIndex (0,6,8),true,(116621/500000)⟩⟩,
    ⟨.polynomial 120,[61, 74, 499, 40, 60],⟨areaIndex (4,6,7),true,(145869/1000000)⟩⟩, ⟨.polynomial 122,[525, 37, 516, 491, 22],⟨areaIndex (0,5,7),true,(34447/250000)⟩⟩,
    ⟨.polynomial 33,[21, 22, 517, 484, 464],⟨areaIndex (1,7,8),true,(47877/250000)⟩⟩, ⟨.polynomial 81,[28, 471, 3, 482, 45],⟨areaIndex (0,8,9),true,(29341/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(29341/200000)⟩, ⟨areaIndex (1,7,8),true,(47877/250000)⟩, ⟨areaIndex (0,5,7),true,(34447/250000)⟩,
    ⟨areaIndex (4,6,7),true,(145869/1000000)⟩, ⟨areaIndex (0,6,8),true,(116621/500000)⟩, ⟨areaIndex (1,6,8),true,(34157/200000)⟩,
    ⟨areaIndex (1,6,7),true,(61509/500000)⟩, ⟨areaIndex (5,1,7),true,(41889/250000)⟩, ⟨areaIndex (3,5,1),false,(578463/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(98727/1000000)⟩, ⟨areaIndex (0,3,1),true,(53813/500000)⟩, ⟨areaIndex (5,1,6),true,(10513/100000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 82,[58, 5, 53, 44, 448],⟨areaIndex (3,6,8),true,(35651/125000)⟩⟩, ⟨.polynomial 35,[59, 78, 54, 484, 449],⟨areaIndex (3,8,9),true,(122367/1000000)⟩⟩,
    ⟨.polynomial 105,[53, 32, 485, 44, 488],⟨areaIndex (5,8,9),false,(28589/200000)⟩⟩, ⟨.polynomial 106,[27, 479, 486, 43, 54],⟨areaIndex (7,8,9),true,(27437/250000)⟩⟩,
    ⟨.polynomial 83,[48, 5, 28, 9, 452],⟨areaIndex (6,7,8),true,(90733/500000)⟩⟩, ⟨.polynomial 36,[491, 477, 488, 10, 51],⟨areaIndex (1,8,9),true,(170861/1000000)⟩⟩,
    ⟨.polynomial 37,[75, 489, 6, 502, 457],⟨areaIndex (0,4,9),true,(54671/200000)⟩⟩, ⟨.polynomial 38,[0, 483, 35, 490, 55],⟨areaIndex (0,8,9),true,(37157/250000)⟩⟩,
    ⟨.polynomial 40,[23, 484, 512, 491, 56],⟨areaIndex (2,8,9),true,(202983/1000000)⟩⟩, ⟨.polynomial 40,[24, 485, 513, 492, 383],⟨areaIndex (4,5,9),true,(310541/1000000)⟩⟩,
    ⟨.polynomial 41,[42, 482, 493, 484, 40],⟨areaIndex (4,6,9),true,(1629/8000)⟩⟩, ⟨.polynomial 86,[542, 530, 30],⟨areaIndex (0,2,8),true,(13983/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(13983/40000)⟩, ⟨areaIndex (4,6,9),true,(1629/8000)⟩, ⟨areaIndex (4,5,9),true,(310541/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(202983/1000000)⟩, ⟨areaIndex (0,8,9),true,(37157/250000)⟩, ⟨areaIndex (0,4,9),true,(54671/200000)⟩,
    ⟨areaIndex (1,8,9),true,(170861/1000000)⟩, ⟨areaIndex (6,7,8),true,(90733/500000)⟩, ⟨areaIndex (7,8,9),true,(27437/250000)⟩,
    ⟨areaIndex (5,8,9),false,(28589/200000)⟩, ⟨areaIndex (3,8,9),true,(122367/1000000)⟩, ⟨areaIndex (3,6,8),true,(35651/125000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 42,[540, 14, 506],⟨areaIndex (0,3,5),true,(80947/250000)⟩⟩, ⟨.polynomial 123,[541, 532, 29],⟨areaIndex (0,3,8),true,(161303/500000)⟩⟩,
    ⟨.polynomial 87,[53, 6, 465],⟨areaIndex (0,3,8),false,(101067/200000)⟩⟩, ⟨.polynomial 87,[1, 7, 466],⟨areaIndex (0,3,9),true,(158117/500000)⟩⟩,
    ⟨.polynomial 115,[540, 25, 503],⟨areaIndex (0,4,1),true,(284727/1000000)⟩⟩, ⟨.polynomial 116,[30, 21, 496],⟨areaIndex (0,5,8),true,(443277/1000000)⟩⟩,
    ⟨.polynomial 43,[531, 36, 512],⟨areaIndex (2,3,5),true,(343623/1000000)⟩⟩, ⟨.polynomial 46,[527, 522, 22],⟨areaIndex (2,4,6),true,(331869/1000000)⟩⟩,
    ⟨.polynomial 47,[32, 478, 499],⟨areaIndex (2,6,8),false,(7891/12500)⟩⟩, ⟨.polynomial 48,[33, 478, 499],⟨areaIndex (2,6,9),false,(526553/1000000)⟩⟩,
    ⟨.polynomial 109,[526, 13, 19],⟨areaIndex (2,5,8),true,(377019/500000)⟩⟩, ⟨.polynomial 117,[478, 80, 473],⟨areaIndex (3,4,5),false,(846273/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(846273/1000000)⟩, ⟨areaIndex (2,5,8),true,(377019/500000)⟩, ⟨areaIndex (2,6,9),false,(526553/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(7891/12500)⟩, ⟨areaIndex (2,4,6),true,(331869/1000000)⟩, ⟨areaIndex (2,3,5),true,(343623/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(443277/1000000)⟩, ⟨areaIndex (0,4,1),true,(284727/1000000)⟩, ⟨areaIndex (0,3,9),true,(158117/500000)⟩,
    ⟨areaIndex (0,3,8),false,(101067/200000)⟩, ⟨areaIndex (0,3,8),true,(161303/500000)⟩, ⟨areaIndex (0,3,5),true,(80947/250000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 110,[478, 80, 71],⟨areaIndex (3,4,5),true,(61399/100000)⟩⟩, ⟨.polynomial 50,[479, 78, 511],⟨areaIndex (3,4,1),true,(761059/1000000)⟩⟩,
    ⟨.polynomial 88,[522, 24, 509],⟨areaIndex (3,4,8),true,(308367/1000000)⟩⟩, ⟨.polynomial 89,[521, 519, 34],⟨areaIndex (3,5,1),true,(88389/250000)⟩⟩,
    ⟨.polynomial 51,[523, 27, 507],⟨areaIndex (3,5,8),true,(58901/125000)⟩⟩, ⟨.polynomial 91,[63, 480, 505],⟨areaIndex (3,5,8),false,(155529/250000)⟩⟩,
    ⟨.polynomial 52,[522, 521, 36],⟨areaIndex (3,1,6),true,(154509/500000)⟩⟩, ⟨.polynomial 53,[523, 47, 32],⟨areaIndex (3,1,8),true,(210557/500000)⟩⟩,
    ⟨.polynomial 92,[65, 483, 26],⟨areaIndex (3,1,8),false,(18197/31250)⟩⟩, ⟨.polynomial 92,[1, 484, 27],⟨areaIndex (3,1,9),true,(17479/40000)⟩⟩,
    ⟨.polynomial 93,[484, 482, 76],⟨areaIndex (4,5,8),false,(594069/1000000)⟩⟩, ⟨.polynomial 93,[485, 82, 483],⟨areaIndex (5,1,8),false,(464389/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(464389/1000000)⟩, ⟨areaIndex (4,5,8),false,(594069/1000000)⟩, ⟨areaIndex (3,1,9),true,(17479/40000)⟩,
    ⟨areaIndex (3,1,8),false,(18197/31250)⟩, ⟨areaIndex (3,1,8),true,(210557/500000)⟩, ⟨areaIndex (3,1,6),true,(154509/500000)⟩,
    ⟨areaIndex (3,5,8),false,(155529/250000)⟩, ⟨areaIndex (3,5,8),true,(58901/125000)⟩, ⟨areaIndex (3,5,1),true,(88389/250000)⟩,
    ⟨areaIndex (3,4,8),true,(308367/1000000)⟩, ⟨areaIndex (3,4,1),true,(761059/1000000)⟩, ⟨areaIndex (3,4,5),true,(61399/100000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 94,[26, 81, 77],⟨areaIndex (4,5,1),true,(128437/1000000)⟩⟩, ⟨.polynomial 94,[487, 82, 78],⟨areaIndex (4,5,9),false,(40781/100000)⟩⟩,
    ⟨.polynomial 95,[28, 521, 514],⟨areaIndex (4,5,8),true,(496541/1000000)⟩⟩, ⟨.polynomial 56,[526, 487, 44],⟨areaIndex (4,6,8),false,(234793/500000)⟩⟩,
    ⟨.polynomial 57,[488, 523, 34],⟨areaIndex (4,1,9),false,(46951/100000)⟩⟩, ⟨.polynomial 58,[30, 524, 513],⟨areaIndex (4,6,8),true,(3117/8000)⟩⟩,
    ⟨.polynomial 59,[56, 525, 38],⟨areaIndex (4,7,8),true,(8883/25000)⟩⟩, ⟨.polynomial 60,[54, 522, 48],⟨areaIndex (5,1,8),true,(73783/200000)⟩⟩,
    ⟨.polynomial 111,[55, 522, 518],⟨areaIndex (5,1,9),true,(29113/100000)⟩⟩, ⟨.polynomial 96,[525, 524, 40],⟨areaIndex (5,7,8),true,(183733/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[515, 31, 493, 492, 491, 490],⟨areaIndex (0,3,9),false,(248601/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[576, 571, 51, 494, 493, 492, 491],⟨areaIndex (0,6,9),true,(7279/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(7279/40000)⟩, ⟨areaIndex (0,3,9),false,(248601/500000)⟩, ⟨areaIndex (5,7,8),true,(183733/500000)⟩,
    ⟨areaIndex (5,1,9),true,(29113/100000)⟩, ⟨areaIndex (5,1,8),true,(73783/200000)⟩, ⟨areaIndex (4,7,8),true,(8883/25000)⟩,
    ⟨areaIndex (4,6,8),true,(3117/8000)⟩, ⟨areaIndex (4,1,9),false,(46951/100000)⟩, ⟨areaIndex (4,6,8),false,(234793/500000)⟩,
    ⟨areaIndex (4,5,8),true,(496541/1000000)⟩, ⟨areaIndex (4,5,9),false,(40781/100000)⟩, ⟨areaIndex (4,5,1),true,(128437/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 124,[34, 40],⟨areaIndex (0,4,8),true,(104109/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[562, 557, 68, 496, 495, 494, 493],⟨areaIndex (2,7,9),true,(112247/1000000)⟩⟩,
    ⟨.polynomial 97,[70, 41],⟨areaIndex (2,4,9),true,(210381/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[27, 21, 498, 497, 496, 495],⟨areaIndex (3,5,9),false,(277169/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[507, 19, 499, 498, 497, 496],⟨areaIndex (3,1,9),false,(597631/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[27, 539, 500, 499, 498, 497],⟨areaIndex (4,1,9),true,(198417/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[71, 11, 501, 500, 499, 498],⟨areaIndex (4,7,9),true,(30941/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[23, 503, 502, 501, 500, 499],⟨areaIndex (1,8,9),false,(109251/500000)⟩⟩,
    ⟨.polynomial 68,[69, 8, 534],⟨areaIndex (0,5,9),true,(39201/100000)⟩⟩, ⟨.polynomial 98,[6, 48, 540],⟨areaIndex (2,4,8),true,(126591/250000)⟩⟩,
    ⟨.polynomial 4,[513, 27, 545],⟨areaIndex (3,4,6),false,(281693/500000)⟩⟩, ⟨.polynomial 121,[26, 551, 60],⟨areaIndex (3,7,8),false,(74449/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(74449/250000)⟩, ⟨areaIndex (3,4,6),false,(281693/500000)⟩, ⟨areaIndex (2,4,8),true,(126591/250000)⟩,
    ⟨areaIndex (0,5,9),true,(39201/100000)⟩, ⟨areaIndex (1,8,9),false,(109251/500000)⟩, ⟨areaIndex (4,7,9),true,(30941/200000)⟩,
    ⟨areaIndex (4,1,9),true,(198417/500000)⟩, ⟨areaIndex (3,1,9),false,(597631/1000000)⟩, ⟨areaIndex (3,5,9),false,(277169/500000)⟩,
    ⟨areaIndex (2,4,9),true,(210381/1000000)⟩, ⟨areaIndex (2,7,9),true,(112247/1000000)⟩, ⟨areaIndex (0,4,8),true,(104109/200000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 72,[5, 543, 56],⟨areaIndex (4,7,8),true,(357453/1000000)⟩⟩, ⟨.polynomial 73,[593, 12, 49, 44, 531],⟨areaIndex (0,1,8),true,(219129/1000000)⟩⟩,
    ⟨.polynomial 125,[591, 581, 590, 66, 47],⟨areaIndex (0,6,7),true,(94271/1000000)⟩⟩, ⟨.polynomial 8,[596, 573, 595, 84, 533],⟨areaIndex (2,3,1),true,(33079/250000)⟩⟩,
    ⟨.polynomial 75,[578, 6, 576, 44, 43],⟨areaIndex (2,3,4),true,(272683/1000000)⟩⟩, ⟨.polynomial 13,[573, 42, 7, 83, 526],⟨areaIndex (2,7,8),true,(167287/1000000)⟩⟩,
    ⟨.polynomial 14,[78, 16, 570, 569, 44],⟨areaIndex (2,5,7),true,(39811/250000)⟩⟩, ⟨.polynomial 16,[42, 559, 41, 561, 75],⟨areaIndex (3,4,7),true,(221067/1000000)⟩⟩,
    ⟨.polynomial 76,[562, 36, 39, 560, 76],⟨areaIndex (3,7,8),true,(143459/1000000)⟩⟩, ⟨.polynomial 100,[4, 552, 11, 565, 523],⟨areaIndex (2,4,9),true,(212467/1000000)⟩⟩,
    ⟨.polynomial 21,[2, 553, 566, 9, 524],⟨areaIndex (4,7,9),true,(78889/500000)⟩⟩, ⟨.polynomial 101,[58, 549, 14, 566, 19],⟨areaIndex (0,5,6),true,(120087/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(120087/1000000)⟩, ⟨areaIndex (4,7,9),true,(78889/500000)⟩, ⟨areaIndex (2,4,9),true,(212467/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(143459/1000000)⟩, ⟨areaIndex (3,4,7),true,(221067/1000000)⟩, ⟨areaIndex (2,5,7),true,(39811/250000)⟩,
    ⟨areaIndex (2,7,8),true,(167287/1000000)⟩, ⟨areaIndex (2,3,4),true,(272683/1000000)⟩, ⟨areaIndex (2,3,1),true,(33079/250000)⟩,
    ⟨areaIndex (0,6,7),true,(94271/1000000)⟩, ⟨areaIndex (0,1,8),true,(219129/1000000)⟩, ⟨areaIndex (4,7,8),true,(357453/1000000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 22,[53, 550, 576, 567, 20],⟨areaIndex (2,5,6),true,(174079/1000000)⟩⟩, ⟨.polynomial 102,[45, 551, 568, 28, 21],⟨areaIndex (5,1,6),true,(108157/1000000)⟩⟩,
    ⟨.polynomial 112,[606, 48, 57, 10, 534],⟨areaIndex (0,3,1),true,(27377/250000)⟩⟩, ⟨.polynomial 113,[0, 562, 58, 44, 530],⟨areaIndex (0,1,6),true,(12711/125000)⟩⟩,
    ⟨.polynomial 114,[531, 40, 44, 39, 562],⟨areaIndex (3,5,1),false,(8876/15625)⟩⟩, ⟨.polynomial 103,[49, 78, 569, 33, 44],⟨areaIndex (5,1,7),true,(43799/250000)⟩⟩,
    ⟨.polynomial 104,[47, 79, 570, 83, 45],⟨areaIndex (1,6,7),true,(25781/200000)⟩⟩, ⟨.polynomial 26,[566, 73, 565, 553, 38],⟨areaIndex (1,6,8),true,(17131/100000)⟩⟩,
    ⟨.polynomial 27,[609, 38, 604, 79, 21],⟨areaIndex (0,6,8),true,(24003/100000)⟩⟩, ⟨.polynomial 120,[61, 76, 584, 39, 60],⟨areaIndex (4,6,7),true,(152797/1000000)⟩⟩,
    ⟨.polynomial 122,[610, 36, 601, 576, 22],⟨areaIndex (0,5,7),true,(719/5000)⟩⟩, ⟨.polynomial 126,[34, 559, 65, 566, 48],⟨areaIndex (0,8,9),true,(150883/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(150883/1000000)⟩, ⟨areaIndex (0,5,7),true,(719/5000)⟩, ⟨areaIndex (4,6,7),true,(152797/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(24003/100000)⟩, ⟨areaIndex (1,6,8),true,(17131/100000)⟩, ⟨areaIndex (1,6,7),true,(25781/200000)⟩,
    ⟨areaIndex (5,1,7),true,(43799/250000)⟩, ⟨areaIndex (3,5,1),false,(8876/15625)⟩, ⟨areaIndex (0,1,6),true,(12711/125000)⟩,
    ⟨areaIndex (0,3,1),true,(27377/250000)⟩, ⟨areaIndex (5,1,6),true,(108157/1000000)⟩, ⟨areaIndex (2,5,6),true,(174079/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 33,[22, 23, 603, 570, 550],⟨areaIndex (1,7,8),true,(39387/200000)⟩⟩, ⟨.polynomial 82,[58, 5, 53, 43, 533],⟨areaIndex (3,6,8),true,(295761/1000000)⟩⟩,
    ⟨.polynomial 35,[59, 80, 54, 569, 534],⟨areaIndex (3,8,9),true,(25049/200000)⟩⟩, ⟨.polynomial 105,[52, 31, 570, 43, 573],⟨areaIndex (5,8,9),false,(137603/1000000)⟩⟩,
    ⟨.polynomial 106,[27, 564, 571, 42, 53],⟨areaIndex (7,8,9),true,(28371/250000)⟩⟩, ⟨.polynomial 83,[47, 4, 28, 9, 537],⟨areaIndex (6,7,8),true,(301/1600)⟩⟩,
    ⟨.polynomial 36,[576, 562, 573, 10, 50],⟨areaIndex (1,8,9),true,(171371/1000000)⟩⟩, ⟨.polynomial 37,[75, 574, 7, 587, 542],⟨areaIndex (0,4,9),true,(28027/100000)⟩⟩,
    ⟨.polynomial 38,[0, 568, 35, 575, 54],⟨areaIndex (0,8,9),true,(153311/1000000)⟩⟩, ⟨.polynomial 40,[23, 569, 597, 576, 55],⟨areaIndex (2,8,9),true,(206717/1000000)⟩⟩,
    ⟨.polynomial 40,[24, 570, 598, 577, 468],⟨areaIndex (4,5,9),true,(155999/500000)⟩⟩, ⟨.polynomial 107,[61, 567, 8, 569, 39],⟨areaIndex (3,6,9),true,(47859/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(47859/200000)⟩, ⟨areaIndex (4,5,9),true,(155999/500000)⟩, ⟨areaIndex (2,8,9),true,(206717/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(153311/1000000)⟩, ⟨areaIndex (0,4,9),true,(28027/100000)⟩, ⟨areaIndex (1,8,9),true,(171371/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(301/1600)⟩, ⟨areaIndex (7,8,9),true,(28371/250000)⟩, ⟨areaIndex (5,8,9),false,(137603/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(25049/200000)⟩, ⟨areaIndex (3,6,8),true,(295761/1000000)⟩, ⟨areaIndex (1,7,8),true,(39387/200000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 41,[42, 568, 579, 570, 40],⟨areaIndex (4,6,9),true,(41697/200000)⟩⟩, ⟨.polynomial 86,[628, 616, 31],⟨areaIndex (0,2,8),true,(353287/1000000)⟩⟩,
    ⟨.polynomial 42,[626, 15, 592],⟨areaIndex (0,3,5),true,(1649/5000)⟩⟩, ⟨.polynomial 127,[627, 36, 590],⟨areaIndex (0,3,6),true,(280271/1000000)⟩⟩,
    ⟨.polynomial 123,[628, 619, 31],⟨areaIndex (0,3,8),true,(329459/1000000)⟩⟩, ⟨.polynomial 87,[54, 8, 552],⟨areaIndex (0,3,8),false,(498891/1000000)⟩⟩,
    ⟨.polynomial 87,[1, 9, 553],⟨areaIndex (0,3,9),true,(32777/100000)⟩⟩, ⟨.polynomial 115,[627, 27, 590],⟨areaIndex (0,4,1),true,(35961/125000)⟩⟩,
    ⟨.polynomial 116,[32, 23, 583],⟨areaIndex (0,5,8),true,(453117/1000000)⟩⟩, ⟨.polynomial 43,[618, 38, 599],⟨areaIndex (2,3,5),true,(86311/250000)⟩⟩,
    ⟨.polynomial 46,[614, 609, 24],⟨areaIndex (2,4,6),true,(338797/1000000)⟩⟩, ⟨.polynomial 128,[37, 13, 590],⟨areaIndex (2,4,8),true,(64023/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(64023/125000)⟩, ⟨areaIndex (2,4,6),true,(338797/1000000)⟩, ⟨areaIndex (2,3,5),true,(86311/250000)⟩,
    ⟨areaIndex (0,5,8),true,(453117/1000000)⟩, ⟨areaIndex (0,4,1),true,(35961/125000)⟩, ⟨areaIndex (0,3,9),true,(32777/100000)⟩,
    ⟨areaIndex (0,3,8),false,(498891/1000000)⟩, ⟨areaIndex (0,3,8),true,(329459/1000000)⟩, ⟨areaIndex (0,3,6),true,(280271/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(1649/5000)⟩, ⟨areaIndex (0,2,8),true,(353287/1000000)⟩, ⟨areaIndex (4,6,9),true,(41697/200000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 47,[35, 566, 587],⟨areaIndex (2,6,8),false,(629221/1000000)⟩⟩, ⟨.polynomial 48,[36, 566, 587],⟨areaIndex (2,6,9),false,(262247/500000)⟩⟩,
    ⟨.polynomial 109,[614, 16, 22],⟨areaIndex (2,5,8),true,(381557/500000)⟩⟩, ⟨.polynomial 117,[566, 83, 561],⟨areaIndex (3,4,5),false,(418777/500000)⟩⟩,
    ⟨.polynomial 110,[566, 83, 73],⟨areaIndex (3,4,5),true,(626749/1000000)⟩⟩, ⟨.polynomial 50,[567, 81, 599],⟨areaIndex (3,4,1),true,(387057/500000)⟩⟩,
    ⟨.polynomial 88,[610, 27, 597],⟨areaIndex (3,4,8),true,(62249/200000)⟩⟩, ⟨.polynomial 89,[609, 607, 37],⟨areaIndex (3,5,1),true,(90299/250000)⟩⟩,
    ⟨.polynomial 51,[611, 30, 595],⟨areaIndex (3,5,8),true,(481761/1000000)⟩⟩, ⟨.polynomial 90,[612, 21, 595],⟨areaIndex (3,5,9),true,(85059/200000)⟩⟩,
    ⟨.polynomial 91,[66, 569, 594],⟨areaIndex (3,5,8),false,(308169/500000)⟩⟩, ⟨.polynomial 52,[611, 610, 40],⟨areaIndex (3,1,6),true,(62981/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(62981/200000)⟩, ⟨areaIndex (3,5,8),false,(308169/500000)⟩, ⟨areaIndex (3,5,9),true,(85059/200000)⟩,
    ⟨areaIndex (3,5,8),true,(481761/1000000)⟩, ⟨areaIndex (3,5,1),true,(90299/250000)⟩, ⟨areaIndex (3,4,8),true,(62249/200000)⟩,
    ⟨areaIndex (3,4,1),true,(387057/500000)⟩, ⟨areaIndex (3,4,5),true,(626749/1000000)⟩, ⟨areaIndex (3,4,5),false,(418777/500000)⟩,
    ⟨areaIndex (2,5,8),true,(381557/500000)⟩, ⟨areaIndex (2,6,9),false,(262247/500000)⟩, ⟨areaIndex (2,6,8),false,(629221/1000000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 53,[612, 51, 35],⟨areaIndex (3,1,8),true,(216697/500000)⟩⟩, ⟨.polynomial 92,[68, 572, 30],⟨areaIndex (3,1,8),false,(29063/50000)⟩⟩,
    ⟨.polynomial 92,[1, 573, 31],⟨areaIndex (3,1,9),true,(89953/200000)⟩⟩, ⟨.polynomial 93,[573, 571, 79],⟨areaIndex (4,5,8),false,(295081/500000)⟩⟩,
    ⟨.polynomial 93,[574, 85, 572],⟨areaIndex (5,1,8),false,(57817/125000)⟩⟩, ⟨.polynomial 94,[575, 84, 80],⟨areaIndex (4,5,9),false,(202043/500000)⟩⟩,
    ⟨.polynomial 95,[31, 609, 602],⟨areaIndex (4,5,8),true,(248999/500000)⟩⟩, ⟨.polynomial 56,[614, 575, 47],⟨areaIndex (4,6,8),false,(469061/1000000)⟩⟩,
    ⟨.polynomial 57,[576, 611, 37],⟨areaIndex (4,1,9),false,(469/1000)⟩⟩, ⟨.polynomial 58,[32, 612, 601],⟨areaIndex (4,6,8),true,(78897/200000)⟩⟩,
    ⟨.polynomial 59,[59, 613, 41],⟨areaIndex (4,7,8),true,(182131/500000)⟩⟩, ⟨.polynomial 60,[57, 610, 51],⟨areaIndex (5,1,8),true,(372467/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(372467/1000000)⟩, ⟨areaIndex (4,7,8),true,(182131/500000)⟩, ⟨areaIndex (4,6,8),true,(78897/200000)⟩,
    ⟨areaIndex (4,1,9),false,(469/1000)⟩, ⟨areaIndex (4,6,8),false,(469061/1000000)⟩, ⟨areaIndex (4,5,8),true,(248999/500000)⟩,
    ⟨areaIndex (4,5,9),false,(202043/500000)⟩, ⟨areaIndex (5,1,8),false,(57817/125000)⟩, ⟨areaIndex (4,5,8),false,(295081/500000)⟩,
    ⟨areaIndex (3,1,9),true,(89953/200000)⟩, ⟨areaIndex (3,1,8),false,(29063/50000)⟩, ⟨areaIndex (3,1,8),true,(216697/500000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 111,[58, 610, 606],⟨areaIndex (5,1,9),true,(294157/1000000)⟩⟩, ⟨.polynomial 96,[613, 612, 43],⟨areaIndex (5,7,8),true,(2993/8000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[603, 32, 581, 580, 579, 578],⟨areaIndex (0,3,9),false,(99089/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[35, 659, 54, 582, 581, 580, 579],⟨areaIndex (0,6,9),true,(184173/1000000)⟩⟩,
    ⟨.polynomial 124,[35, 43],⟨areaIndex (0,4,8),true,(534959/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[72, 29, 584, 583, 582, 581],⟨areaIndex (2,4,9),true,(107027/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[651, 646, 72, 585, 584, 583, 582],⟨areaIndex (2,7,9),true,(5663/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[27, 20, 586, 585, 584, 583],⟨areaIndex (3,5,9),false,(548799/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[595, 18, 587, 586, 585, 584],⟨areaIndex (3,1,9),false,(298673/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[27, 627, 588, 587, 586, 585],⟨areaIndex (4,1,9),true,(200197/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[74, 11, 589, 588, 587, 586],⟨areaIndex (4,7,9),true,(31927/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[22, 591, 590, 589, 588, 587],⟨areaIndex (1,8,9),false,(13447/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(13447/62500)⟩, ⟨areaIndex (4,7,9),true,(31927/200000)⟩, ⟨areaIndex (4,1,9),true,(200197/500000)⟩,
    ⟨areaIndex (3,1,9),false,(298673/500000)⟩, ⟨areaIndex (3,5,9),false,(548799/1000000)⟩, ⟨areaIndex (2,7,9),true,(5663/50000)⟩,
    ⟨areaIndex (2,4,9),true,(107027/500000)⟩, ⟨areaIndex (0,4,8),true,(534959/1000000)⟩, ⟨areaIndex (0,6,9),true,(184173/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(99089/200000)⟩, ⟨areaIndex (5,7,8),true,(2993/8000)⟩, ⟨areaIndex (5,1,9),true,(294157/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 68,[72, 8, 622],⟨areaIndex (0,5,9),true,(19863/50000)⟩⟩, ⟨.polynomial 98,[7, 51, 628],⟨areaIndex (2,4,8),true,(513771/1000000)⟩⟩,
    ⟨.polynomial 4,[601, 26, 633],⟨areaIndex (3,4,6),false,(557499/1000000)⟩⟩, ⟨.polynomial 69,[7, 642, 625],⟨areaIndex (3,6,9),false,(362799/1000000)⟩⟩,
    ⟨.polynomial 121,[26, 640, 63],⟨areaIndex (3,7,8),false,(11653/40000)⟩⟩, ⟨.polynomial 121,[27, 641, 80],⟨areaIndex (1,7,8),false,(344801/1000000)⟩⟩,
    ⟨.polynomial 72,[7, 633, 61],⟨areaIndex (4,7,8),true,(366119/1000000)⟩⟩, ⟨.polynomial 73,[683, 14, 53, 47, 621],⟨areaIndex (0,1,8),true,(224229/1000000)⟩⟩,
    ⟨.polynomial 125,[52, 671, 680, 71, 50],⟨areaIndex (0,6,7),true,(96991/1000000)⟩⟩, ⟨.polynomial 8,[686, 663, 685, 88, 623],⟨areaIndex (2,3,1),true,(66579/500000)⟩⟩,
    ⟨.polynomial 75,[668, 8, 666, 47, 45],⟨areaIndex (2,3,4),true,(277883/1000000)⟩⟩, ⟨.polynomial 13,[663, 44, 9, 88, 616],⟨areaIndex (2,7,8),true,(170461/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(170461/1000000)⟩, ⟨areaIndex (2,3,4),true,(277883/1000000)⟩, ⟨areaIndex (2,3,1),true,(66579/500000)⟩,
    ⟨areaIndex (0,6,7),true,(96991/1000000)⟩, ⟨areaIndex (0,1,8),true,(224229/1000000)⟩, ⟨areaIndex (4,7,8),true,(366119/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(344801/1000000)⟩, ⟨areaIndex (3,7,8),false,(11653/40000)⟩, ⟨areaIndex (3,6,9),false,(362799/1000000)⟩,
    ⟨areaIndex (3,4,6),false,(557499/1000000)⟩, ⟨areaIndex (2,4,8),true,(513771/1000000)⟩, ⟨areaIndex (0,5,9),true,(19863/50000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 14,[83, 17, 660, 659, 46],⟨areaIndex (2,5,7),true,(80323/500000)⟩⟩, ⟨.polynomial 16,[44, 649, 43, 651, 80],⟨areaIndex (3,4,7),true,(11467/50000)⟩⟩,
    ⟨.polynomial 76,[652, 37, 41, 650, 81],⟨areaIndex (3,7,8),true,(149823/1000000)⟩⟩, ⟨.polynomial 100,[4, 642, 13, 655, 613],⟨areaIndex (2,4,9),true,(43181/200000)⟩⟩,
    ⟨.polynomial 21,[2, 643, 656, 9, 614],⟨areaIndex (4,7,9),true,(162397/1000000)⟩⟩, ⟨.polynomial 101,[62, 639, 16, 656, 21],⟨areaIndex (0,5,6),true,(15401/125000)⟩⟩,
    ⟨.polynomial 22,[56, 640, 666, 657, 22],⟨areaIndex (2,5,6),true,(176111/1000000)⟩⟩, ⟨.polynomial 23,[674, 642, 0, 36, 621],⟨areaIndex (4,5,6),true,(169859/1000000)⟩⟩,
    ⟨.polynomial 102,[48, 642, 659, 31, 24],⟨areaIndex (5,1,6),true,(6941/62500)⟩⟩, ⟨.polynomial 112,[697, 51, 61, 11, 625],⟨areaIndex (0,3,1),true,(55687/500000)⟩⟩,
    ⟨.polynomial 113,[0, 653, 62, 46, 621],⟨areaIndex (0,1,6),true,(104569/1000000)⟩⟩, ⟨.polynomial 103,[51, 82, 659, 35, 45],⟨areaIndex (5,1,7),true,(181969/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(181969/1000000)⟩, ⟨areaIndex (0,1,6),true,(104569/1000000)⟩, ⟨areaIndex (0,3,1),true,(55687/500000)⟩,
    ⟨areaIndex (5,1,6),true,(6941/62500)⟩, ⟨areaIndex (4,5,6),true,(169859/1000000)⟩, ⟨areaIndex (2,5,6),true,(176111/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(15401/125000)⟩, ⟨areaIndex (4,7,9),true,(162397/1000000)⟩, ⟨areaIndex (2,4,9),true,(43181/200000)⟩,
    ⟨areaIndex (3,7,8),true,(149823/1000000)⟩, ⟨areaIndex (3,4,7),true,(11467/50000)⟩, ⟨areaIndex (2,5,7),true,(80323/500000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 104,[48, 83, 660, 88, 46],⟨areaIndex (1,6,7),true,(134101/1000000)⟩⟩, ⟨.polynomial 129,[619, 25, 40, 44, 655],⟨areaIndex (5,1,9),false,(47819/125000)⟩⟩,
    ⟨.polynomial 26,[657, 79, 656, 644, 41],⟨areaIndex (1,6,8),true,(85799/500000)⟩⟩, ⟨.polynomial 27,[71, 41, 695, 85, 24],⟨areaIndex (0,6,8),true,(30957/125000)⟩⟩,
    ⟨.polynomial 130,[692, 38, 691, 4, 22],⟨areaIndex (0,5,7),true,(14999/100000)⟩⟩, ⟨.polynomial 131,[667, 88, 665, 39, 24],⟨areaIndex (5,1,7),true,(1823/10000)⟩⟩,
    ⟨.polynomial 126,[37, 650, 69, 657, 50],⟨areaIndex (0,8,9),true,(19463/125000)⟩⟩, ⟨.polynomial 33,[23, 24, 694, 661, 641],⟨areaIndex (1,7,8),true,(202127/1000000)⟩⟩,
    ⟨.polynomial 82,[61, 5, 55, 46, 624],⟨areaIndex (3,6,8),true,(9561/31250)⟩⟩, ⟨.polynomial 35,[62, 86, 56, 660, 625],⟨areaIndex (3,8,9),true,(127689/1000000)⟩⟩,
    ⟨.polynomial 105,[54, 34, 661, 46, 664],⟨areaIndex (5,8,9),false,(16631/125000)⟩⟩, ⟨.polynomial 106,[28, 655, 662, 45, 55],⟨areaIndex (7,8,9),true,(2333/20000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(2333/20000)⟩, ⟨areaIndex (5,8,9),false,(16631/125000)⟩, ⟨areaIndex (3,8,9),true,(127689/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9561/31250)⟩, ⟨areaIndex (1,7,8),true,(202127/1000000)⟩, ⟨areaIndex (0,8,9),true,(19463/125000)⟩,
    ⟨areaIndex (5,1,7),true,(1823/10000)⟩, ⟨areaIndex (0,5,7),true,(14999/100000)⟩, ⟨areaIndex (0,6,8),true,(30957/125000)⟩,
    ⟨areaIndex (1,6,8),true,(85799/500000)⟩, ⟨areaIndex (5,1,9),false,(47819/125000)⟩, ⟨areaIndex (1,6,7),true,(134101/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 83,[50, 4, 29, 9, 628],⟨areaIndex (6,7,8),true,(194391/1000000)⟩⟩, ⟨.polynomial 36,[667, 653, 664, 10, 53],⟨areaIndex (1,8,9),true,(8581/50000)⟩⟩,
    ⟨.polynomial 37,[79, 665, 7, 678, 633],⟨areaIndex (0,4,9),true,(72521/250000)⟩⟩, ⟨.polynomial 38,[0, 659, 38, 666, 57],⟨areaIndex (0,8,9),true,(158191/1000000)⟩⟩,
    ⟨.polynomial 40,[24, 660, 688, 667, 58],⟨areaIndex (2,8,9),true,(209413/1000000)⟩⟩, ⟨.polynomial 107,[62, 657, 7, 659, 41],⟨areaIndex (3,6,9),true,(49921/200000)⟩⟩,
    ⟨.polynomial 41,[44, 658, 669, 660, 42],⟨areaIndex (4,6,9),true,(21327/100000)⟩⟩, ⟨.polynomial 86,[718, 706, 31],⟨areaIndex (0,2,8),true,(356461/1000000)⟩⟩,
    ⟨.polynomial 42,[716, 15, 682],⟨areaIndex (0,3,5),true,(33599/100000)⟩⟩, ⟨.polynomial 127,[717, 36, 680],⟨areaIndex (0,3,6),true,(282991/1000000)⟩⟩,
    ⟨.polynomial 123,[718, 709, 31],⟨areaIndex (0,3,8),true,(335823/1000000)⟩⟩, ⟨.polynomial 87,[56, 7, 642],⟨areaIndex (0,3,8),false,(246127/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(246127/500000)⟩, ⟨areaIndex (0,3,8),true,(335823/1000000)⟩, ⟨areaIndex (0,3,6),true,(282991/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(33599/100000)⟩, ⟨areaIndex (0,2,8),true,(356461/1000000)⟩, ⟨areaIndex (4,6,9),true,(21327/100000)⟩,
    ⟨areaIndex (3,6,9),true,(49921/200000)⟩, ⟨areaIndex (2,8,9),true,(209413/1000000)⟩, ⟨areaIndex (0,8,9),true,(158191/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(72521/250000)⟩, ⟨areaIndex (1,8,9),true,(8581/50000)⟩, ⟨areaIndex (6,7,8),true,(194391/1000000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 87,[1, 8, 643],⟨areaIndex (0,3,9),true,(169507/500000)⟩⟩, ⟨.polynomial 115,[717, 26, 680],⟨areaIndex (0,4,1),true,(290569/1000000)⟩⟩,
    ⟨.polynomial 116,[32, 22, 673],⟨areaIndex (0,5,8),true,(57983/125000)⟩⟩, ⟨.polynomial 43,[708, 38, 689],⟨areaIndex (2,3,5),true,(173323/500000)⟩⟩,
    ⟨.polynomial 45,[657, 33, 32],⟨areaIndex (2,4,6),false,(55033/100000)⟩⟩, ⟨.polynomial 128,[37, 12, 680],⟨areaIndex (2,4,8),true,(259159/500000)⟩⟩,
    ⟨.polynomial 47,[35, 656, 677],⟨areaIndex (2,6,8),false,(627189/1000000)⟩⟩, ⟨.polynomial 109,[703, 14, 20],⟨areaIndex (2,5,8),true,(154073/200000)⟩⟩,
    ⟨.polynomial 117,[655, 84, 650],⟨areaIndex (3,4,5),false,(414957/500000)⟩⟩, ⟨.polynomial 110,[655, 84, 74],⟨areaIndex (3,4,5),true,(638759/1000000)⟩⟩,
    ⟨.polynomial 50,[656, 81, 688],⟨areaIndex (3,4,1),true,(393197/500000)⟩⟩, ⟨.polynomial 132,[657, 26, 73],⟨areaIndex (3,4,6),true,(359437/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(359437/1000000)⟩, ⟨areaIndex (3,4,1),true,(393197/500000)⟩, ⟨areaIndex (3,4,5),true,(638759/1000000)⟩,
    ⟨areaIndex (3,4,5),false,(414957/500000)⟩, ⟨areaIndex (2,5,8),true,(154073/200000)⟩, ⟨areaIndex (2,6,8),false,(627189/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(259159/500000)⟩, ⟨areaIndex (2,4,6),false,(55033/100000)⟩, ⟨areaIndex (2,3,5),true,(173323/500000)⟩,
    ⟨areaIndex (0,5,8),true,(57983/125000)⟩, ⟨areaIndex (0,4,1),true,(290569/1000000)⟩, ⟨areaIndex (0,3,9),true,(169507/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 88,[700, 26, 687],⟨areaIndex (3,4,8),true,(313689/1000000)⟩⟩, ⟨.polynomial 89,[699, 697, 31],⟨areaIndex (3,5,1),true,(3683/10000)⟩⟩,
    ⟨.polynomial 133,[88, 65, 36],⟨areaIndex (3,5,1),false,(554603/1000000)⟩⟩, ⟨.polynomial 51,[702, 30, 686],⟨areaIndex (3,5,8),true,(30747/62500)⟩⟩,
    ⟨.polynomial 90,[703, 22, 686],⟨areaIndex (3,5,9),true,(87121/200000)⟩⟩, ⟨.polynomial 91,[69, 660, 685],⟨areaIndex (3,5,8),false,(610799/1000000)⟩⟩,
    ⟨.polynomial 52,[702, 701, 41],⟨areaIndex (3,1,6),true,(320101/1000000)⟩⟩, ⟨.polynomial 53,[703, 52, 35],⟨areaIndex (3,1,8),true,(8899/20000)⟩⟩,
    ⟨.polynomial 92,[71, 663, 30],⟨areaIndex (3,1,8),false,(290363/500000)⟩⟩, ⟨.polynomial 92,[1, 664, 31],⟨areaIndex (3,1,9),true,(46157/100000)⟩⟩,
    ⟨.polynomial 134,[66, 665, 686],⟨areaIndex (3,6,8),false,(424799/1000000)⟩⟩, ⟨.polynomial 93,[665, 663, 83],⟨areaIndex (4,5,8),false,(58661/100000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(58661/100000)⟩, ⟨areaIndex (3,6,8),false,(424799/1000000)⟩, ⟨areaIndex (3,1,9),true,(46157/100000)⟩,
    ⟨areaIndex (3,1,8),false,(290363/500000)⟩, ⟨areaIndex (3,1,8),true,(8899/20000)⟩, ⟨areaIndex (3,1,6),true,(320101/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(610799/1000000)⟩, ⟨areaIndex (3,5,9),true,(87121/200000)⟩, ⟨areaIndex (3,5,8),true,(30747/62500)⟩,
    ⟨areaIndex (3,5,1),false,(554603/1000000)⟩, ⟨areaIndex (3,5,1),true,(3683/10000)⟩, ⟨areaIndex (3,4,8),true,(313689/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 93,[666, 89, 664],⟨areaIndex (5,1,8),false,(461079/1000000)⟩⟩, ⟨.polynomial 94,[667, 88, 84],⟨areaIndex (4,5,9),false,(400549/1000000)⟩⟩,
    ⟨.polynomial 56,[705, 666, 47],⟨areaIndex (4,6,8),false,(468773/1000000)⟩⟩, ⟨.polynomial 57,[667, 702, 37],⟨areaIndex (4,1,9),false,(468751/1000000)⟩⟩,
    ⟨.polynomial 58,[33, 703, 692],⟨areaIndex (4,6,8),true,(39927/100000)⟩⟩, ⟨.polynomial 59,[60, 704, 41],⟨areaIndex (4,7,8),true,(372047/1000000)⟩⟩,
    ⟨.polynomial 60,[57, 701, 51],⟨areaIndex (5,1,8),true,(187827/500000)⟩⟩, ⟨.polynomial 111,[58, 701, 697],⟨areaIndex (5,1,9),true,(9283/31250)⟩⟩,
    ⟨.polynomial 96,[704, 703, 43],⟨areaIndex (5,7,8),true,(380391/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[694, 33, 672, 671, 670, 669],⟨areaIndex (0,3,9),false,(98727/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[36, 750, 54, 673, 672, 671, 670],⟨areaIndex (0,6,9),true,(93497/500000)⟩⟩, ⟨.polynomial 124,[36, 43],⟨areaIndex (0,4,8),true,(274757/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(274757/500000)⟩, ⟨areaIndex (0,6,9),true,(93497/500000)⟩, ⟨areaIndex (0,3,9),false,(98727/200000)⟩,
    ⟨areaIndex (5,7,8),true,(380391/1000000)⟩, ⟨areaIndex (5,1,9),true,(9283/31250)⟩, ⟨areaIndex (5,1,8),true,(187827/500000)⟩,
    ⟨areaIndex (4,7,8),true,(372047/1000000)⟩, ⟨areaIndex (4,6,8),true,(39927/100000)⟩, ⟨areaIndex (4,1,9),false,(468751/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(468773/1000000)⟩, ⟨areaIndex (4,5,9),false,(400549/1000000)⟩, ⟨areaIndex (5,1,8),false,(461079/1000000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[73, 30, 675, 674, 673, 672],⟨areaIndex (2,4,9),true,(43429/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[28, 19, 676, 675, 674, 673],⟨areaIndex (3,5,9),false,(67977/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[685, 17, 677, 676, 675, 674],⟨areaIndex (3,1,9),false,(1493/2500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[28, 717, 678, 677, 676, 675],⟨areaIndex (4,1,9),true,(403743/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[74, 10, 679, 678, 677, 676],⟨areaIndex (4,7,9),true,(82007/500000)⟩⟩, ⟨.polynomial 135,[24, 709],⟨areaIndex (4,5,9),true,(317163/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[22, 682, 681, 680, 679, 678],⟨areaIndex (1,8,9),false,(212001/1000000)⟩⟩, ⟨.polynomial 68,[73, 8, 713],⟨areaIndex (0,5,9),true,(201601/500000)⟩⟩,
    ⟨.polynomial 98,[7, 51, 719],⟨areaIndex (2,4,8),true,(259779/500000)⟩⟩, ⟨.polynomial 4,[692, 26, 724],⟨areaIndex (3,4,6),false,(552303/1000000)⟩⟩,
    ⟨.polynomial 69,[8, 733, 716],⟨areaIndex (3,6,9),false,(44727/125000)⟩⟩, ⟨.polynomial 121,[26, 731, 63],⟨areaIndex (3,7,8),false,(285599/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(285599/1000000)⟩, ⟨areaIndex (3,6,9),false,(44727/125000)⟩, ⟨areaIndex (3,4,6),false,(552303/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(259779/500000)⟩, ⟨areaIndex (0,5,9),true,(201601/500000)⟩, ⟨areaIndex (1,8,9),false,(212001/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(317163/1000000)⟩, ⟨areaIndex (4,7,9),true,(82007/500000)⟩, ⟨areaIndex (4,1,9),true,(403743/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(1493/2500)⟩, ⟨areaIndex (3,5,9),false,(67977/125000)⟩, ⟨areaIndex (2,4,9),true,(43429/200000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 121,[27, 732, 81],⟨areaIndex (1,7,8),false,(337903/1000000)⟩⟩, ⟨.polynomial 5,[7, 724, 717],⟨areaIndex (4,5,8),true,(503163/1000000)⟩⟩,
    ⟨.polynomial 6,[690, 729, 21],⟨areaIndex (1,6,8),false,(241101/1000000)⟩⟩, ⟨.polynomial 70,[23, 56, 717],⟨areaIndex (4,1,6),false,(162481/1000000)⟩⟩,
    ⟨.polynomial 72,[11, 727, 64],⟨areaIndex (4,7,8),true,(11677/31250)⟩⟩, ⟨.polynomial 73,[777, 17, 57, 51, 715],⟨areaIndex (0,1,8),true,(57277/250000)⟩⟩,
    ⟨.polynomial 125,[56, 765, 774, 74, 54],⟨areaIndex (0,6,7),true,(100253/1000000)⟩⟩, ⟨.polynomial 8,[780, 757, 779, 92, 717],⟨areaIndex (2,3,1),true,(66937/500000)⟩⟩,
    ⟨.polynomial 136,[93, 751, 762, 756, 51],⟨areaIndex (2,3,7),true,(94107/1000000)⟩⟩, ⟨.polynomial 13,[757, 49, 12, 92, 710],⟨areaIndex (2,7,8),true,(86527/500000)⟩⟩,
    ⟨.polynomial 137,[87, 0, 50, 753, 51],⟨areaIndex (2,5,7),true,(81411/500000)⟩⟩, ⟨.polynomial 15,[765, 46, 763, 47, 36],⟨areaIndex (2,3,4),true,(56943/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(56943/200000)⟩, ⟨areaIndex (2,5,7),true,(81411/500000)⟩, ⟨areaIndex (2,7,8),true,(86527/500000)⟩,
    ⟨areaIndex (2,3,7),true,(94107/1000000)⟩, ⟨areaIndex (2,3,1),true,(66937/500000)⟩, ⟨areaIndex (0,6,7),true,(100253/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(57277/250000)⟩, ⟨areaIndex (4,7,8),true,(11677/31250)⟩, ⟨areaIndex (4,1,6),false,(162481/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(241101/1000000)⟩, ⟨areaIndex (4,5,8),true,(503163/1000000)⟩, ⟨areaIndex (1,7,8),false,(337903/1000000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 16,[50, 744, 49, 746, 45],⟨areaIndex (3,4,7),true,(11949/50000)⟩⟩, ⟨.polynomial 76,[747, 41, 45, 745, 46],⟨areaIndex (3,7,8),true,(78553/500000)⟩⟩,
    ⟨.polynomial 100,[2, 737, 17, 750, 708],⟨areaIndex (2,4,9),true,(219347/1000000)⟩⟩, ⟨.polynomial 21,[2, 738, 751, 10, 709],⟨areaIndex (4,7,9),true,(41771/250000)⟩⟩,
    ⟨.polynomial 101,[67, 734, 20, 751, 26],⟨areaIndex (0,5,6),true,(126411/1000000)⟩⟩, ⟨.polynomial 22,[61, 735, 761, 752, 27],⟨areaIndex (2,5,6),true,(44491/250000)⟩⟩,
    ⟨.polynomial 138,[56, 737, 753, 16, 48],⟨areaIndex (4,5,6),true,(43467/250000)⟩⟩, ⟨.polynomial 102,[53, 737, 754, 35, 29],⟨areaIndex (5,1,6),true,(22757/200000)⟩⟩,
    ⟨.polynomial 112,[792, 57, 66, 12, 720],⟨areaIndex (0,3,1),true,(181/1600)⟩⟩, ⟨.polynomial 113,[0, 748, 67, 50, 716],⟨areaIndex (0,1,6),true,(53621/500000)⟩⟩,
    ⟨.polynomial 139,[717, 19, 49, 18, 748],⟨areaIndex (3,1,6),false,(9427/20000)⟩⟩, ⟨.polynomial 103,[57, 87, 755, 40, 50],⟨areaIndex (5,1,7),true,(188349/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(188349/1000000)⟩, ⟨areaIndex (3,1,6),false,(9427/20000)⟩, ⟨areaIndex (0,1,6),true,(53621/500000)⟩,
    ⟨areaIndex (0,3,1),true,(181/1600)⟩, ⟨areaIndex (5,1,6),true,(22757/200000)⟩, ⟨areaIndex (4,5,6),true,(43467/250000)⟩,
    ⟨areaIndex (2,5,6),true,(44491/250000)⟩, ⟨areaIndex (0,5,6),true,(126411/1000000)⟩, ⟨areaIndex (4,7,9),true,(41771/250000)⟩,
    ⟨areaIndex (2,4,9),true,(219347/1000000)⟩, ⟨areaIndex (3,7,8),true,(78553/500000)⟩, ⟨areaIndex (3,4,7),true,(11949/50000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 104,[53, 88, 756, 93, 51],⟨areaIndex (1,6,7),true,(69447/500000)⟩⟩, ⟨.polynomial 129,[715, 30, 45, 48, 751],⟨areaIndex (5,1,9),false,(380377/1000000)⟩⟩,
    ⟨.polynomial 26,[753, 84, 752, 740, 46],⟨areaIndex (1,6,8),true,(85869/500000)⟩⟩, ⟨.polynomial 27,[77, 46, 791, 90, 29],⟨areaIndex (0,6,8),true,(256097/1000000)⟩⟩,
    ⟨.polynomial 130,[788, 43, 787, 4, 27],⟨areaIndex (0,5,7),true,(39133/250000)⟩⟩, ⟨.polynomial 131,[763, 93, 761, 44, 29],⟨areaIndex (5,1,7),true,(94843/500000)⟩⟩,
    ⟨.polynomial 126,[42, 746, 75, 753, 54],⟨areaIndex (0,8,9),true,(80329/500000)⟩⟩, ⟨.polynomial 33,[25, 26, 790, 757, 737],⟨areaIndex (1,7,8),true,(51743/250000)⟩⟩,
    ⟨.polynomial 33,[738, 31, 791, 758, 27],⟨areaIndex (0,1,8),false,(483309/1000000)⟩⟩, ⟨.polynomial 82,[68, 6, 61, 52, 721],⟨areaIndex (3,6,8),true,(315703/1000000)⟩⟩,
    ⟨.polynomial 35,[69, 92, 62, 757, 722],⟨areaIndex (3,8,9),true,(16229/125000)⟩⟩, ⟨.polynomial 105,[59, 40, 758, 52, 761],⟨areaIndex (5,8,9),false,(128857/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(128857/1000000)⟩, ⟨areaIndex (3,8,9),true,(16229/125000)⟩, ⟨areaIndex (3,6,8),true,(315703/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(483309/1000000)⟩, ⟨areaIndex (1,7,8),true,(51743/250000)⟩, ⟨areaIndex (0,8,9),true,(80329/500000)⟩,
    ⟨areaIndex (5,1,7),true,(94843/500000)⟩, ⟨areaIndex (0,5,7),true,(39133/250000)⟩, ⟨areaIndex (0,6,8),true,(256097/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(85869/500000)⟩, ⟨areaIndex (5,1,9),false,(380377/1000000)⟩, ⟨areaIndex (1,6,7),true,(69447/500000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 106,[31, 752, 759, 51, 60],⟨areaIndex (7,8,9),true,(59773/500000)⟩⟩, ⟨.polynomial 83,[56, 5, 32, 10, 725],⟨areaIndex (6,7,8),true,(40037/200000)⟩⟩,
    ⟨.polynomial 36,[764, 750, 761, 11, 59],⟨areaIndex (1,8,9),true,(171753/1000000)⟩⟩, ⟨.polynomial 37,[86, 762, 8, 775, 730],⟨areaIndex (0,4,9),true,(299803/1000000)⟩⟩,
    ⟨.polynomial 38,[0, 756, 44, 763, 62],⟨areaIndex (0,8,9),true,(20403/125000)⟩⟩, ⟨.polynomial 40,[26, 757, 785, 764, 63],⟨areaIndex (2,8,9),true,(106031/500000)⟩⟩,
    ⟨.polynomial 107,[68, 754, 7, 756, 47],⟨areaIndex (3,6,9),true,(129717/500000)⟩⟩, ⟨.polynomial 41,[51, 755, 766, 757, 48],⟨areaIndex (4,6,9),true,(217909/1000000)⟩⟩,
    ⟨.polynomial 86,[815, 803, 34],⟨areaIndex (0,2,8),true,(179527/500000)⟩⟩, ⟨.polynomial 42,[813, 16, 779],⟨areaIndex (0,3,5),true,(85633/250000)⟩⟩,
    ⟨.polynomial 127,[814, 39, 777],⟨areaIndex (0,3,6),true,(286253/1000000)⟩⟩, ⟨.polynomial 123,[815, 806, 33],⟨areaIndex (0,3,8),true,(171553/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(171553/500000)⟩, ⟨areaIndex (0,3,6),true,(286253/1000000)⟩, ⟨areaIndex (0,3,5),true,(85633/250000)⟩,
    ⟨areaIndex (0,2,8),true,(179527/500000)⟩, ⟨areaIndex (4,6,9),true,(217909/1000000)⟩, ⟨areaIndex (3,6,9),true,(129717/500000)⟩,
    ⟨areaIndex (2,8,9),true,(106031/500000)⟩, ⟨areaIndex (0,8,9),true,(20403/125000)⟩, ⟨areaIndex (0,4,9),true,(299803/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(171753/1000000)⟩, ⟨areaIndex (6,7,8),true,(40037/200000)⟩, ⟨areaIndex (7,8,9),true,(59773/500000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 87,[62, 7, 739],⟨areaIndex (0,3,8),false,(485411/1000000)⟩⟩, ⟨.polynomial 87,[1, 8, 740],⟨areaIndex (0,3,9),true,(35133/100000)⟩⟩,
    ⟨.polynomial 115,[814, 28, 777],⟨areaIndex (0,4,1),true,(146621/500000)⟩⟩, ⟨.polynomial 116,[34, 23, 770],⟨areaIndex (0,5,8),true,(118877/250000)⟩⟩,
    ⟨.polynomial 43,[43, 41, 786],⟨areaIndex (2,3,5),true,(349929/1000000)⟩⟩, ⟨.polynomial 140,[44, 796, 784],⟨areaIndex (2,3,6),true,(280107/1000000)⟩⟩,
    ⟨.polynomial 45,[755, 36, 35],⟨areaIndex (2,4,6),false,(136117/250000)⟩⟩, ⟨.polynomial 128,[40, 13, 778],⟨areaIndex (2,4,8),true,(524409/1000000)⟩⟩,
    ⟨.polynomial 47,[38, 754, 775],⟨areaIndex (2,6,8),false,(78167/125000)⟩⟩, ⟨.polynomial 109,[801, 15, 21],⟨areaIndex (2,5,8),true,(155441/200000)⟩⟩,
    ⟨.polynomial 141,[801, 48, 20],⟨areaIndex (2,6,8),true,(466239/1000000)⟩⟩, ⟨.polynomial 117,[754, 93, 749],⟨areaIndex (3,4,5),false,(82281/100000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(82281/100000)⟩, ⟨areaIndex (2,6,8),true,(466239/1000000)⟩, ⟨areaIndex (2,5,8),true,(155441/200000)⟩,
    ⟨areaIndex (2,6,8),false,(78167/125000)⟩, ⟨areaIndex (2,4,8),true,(524409/1000000)⟩, ⟨areaIndex (2,4,6),false,(136117/250000)⟩,
    ⟨areaIndex (2,3,6),true,(280107/1000000)⟩, ⟨areaIndex (2,3,5),true,(349929/1000000)⟩, ⟨areaIndex (0,5,8),true,(118877/250000)⟩,
    ⟨areaIndex (0,4,1),true,(146621/500000)⟩, ⟨areaIndex (0,3,9),true,(35133/100000)⟩, ⟨areaIndex (0,3,8),false,(485411/1000000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
  decide +kernel

def areaSteps62 : List Step :=
  [⟨.polynomial 110,[754, 92, 58],⟨areaIndex (3,4,5),true,(130823/200000)⟩⟩, ⟨.polynomial 50,[755, 89, 787],⟨areaIndex (3,4,1),true,(15959/20000)⟩⟩,
    ⟨.polynomial 132,[756, 28, 81],⟨areaIndex (3,4,6),true,(373973/1000000)⟩⟩, ⟨.polynomial 88,[799, 28, 786],⟨areaIndex (3,4,8),true,(39479/125000)⟩⟩,
    ⟨.polynomial 89,[798, 796, 34],⟨areaIndex (3,5,1),true,(187843/500000)⟩⟩, ⟨.polynomial 133,[96, 74, 39],⟨areaIndex (3,5,1),false,(135493/250000)⟩⟩,
    ⟨.polynomial 51,[801, 32, 785],⟨areaIndex (3,5,8),true,(501703/1000000)⟩⟩, ⟨.polynomial 90,[802, 24, 785],⟨areaIndex (3,5,9),true,(222717/500000)⟩⟩,
    ⟨.polynomial 91,[78, 759, 784],⟨areaIndex (3,5,8),false,(75727/125000)⟩⟩, ⟨.polynomial 52,[801, 800, 44],⟨areaIndex (3,1,6),true,(162447/500000)⟩⟩,
    ⟨.polynomial 53,[802, 56, 38],⟨areaIndex (3,1,8),true,(228539/500000)⟩⟩, ⟨.polynomial 92,[80, 762, 32],⟨areaIndex (3,1,8),false,(580447/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (3,1,8),false,(580447/1000000)⟩, ⟨areaIndex (3,1,8),true,(228539/500000)⟩, ⟨areaIndex (3,1,6),true,(162447/500000)⟩,
    ⟨areaIndex (3,5,8),false,(75727/125000)⟩, ⟨areaIndex (3,5,9),true,(222717/500000)⟩, ⟨areaIndex (3,5,8),true,(501703/1000000)⟩,
    ⟨areaIndex (3,5,1),false,(135493/250000)⟩, ⟨areaIndex (3,5,1),true,(187843/500000)⟩, ⟨areaIndex (3,4,8),true,(39479/125000)⟩,
    ⟨areaIndex (3,4,6),true,(373973/1000000)⟩, ⟨areaIndex (3,4,1),true,(15959/20000)⟩, ⟨areaIndex (3,4,5),true,(130823/200000)⟩] ++ state61

theorem areaSteps62_checked : replay facts clauses state61 areaSteps62 = some state62 := by
  decide +kernel

def areaSteps63 : List Step :=
  [⟨.polynomial 92,[1, 763, 33],⟨areaIndex (3,1,9),true,(473831/1000000)⟩⟩, ⟨.polynomial 134,[74, 764, 785],⟨areaIndex (3,6,8),false,(52477/125000)⟩⟩,
    ⟨.polynomial 93,[764, 762, 91],⟨areaIndex (4,5,8),false,(583423/1000000)⟩⟩, ⟨.polynomial 93,[765, 73, 763],⟨areaIndex (5,1,8),false,(227957/500000)⟩⟩,
    ⟨.polynomial 94,[766, 96, 92],⟨areaIndex (4,5,9),false,(397401/1000000)⟩⟩, ⟨.polynomial 56,[804, 765, 50],⟨areaIndex (4,6,8),false,(468633/1000000)⟩⟩,
    ⟨.polynomial 57,[766, 801, 39],⟨areaIndex (4,1,9),false,(234309/500000)⟩⟩, ⟨.polynomial 58,[35, 802, 791],⟨areaIndex (4,6,8),true,(403909/1000000)⟩⟩,
    ⟨.polynomial 59,[64, 803, 43],⟨areaIndex (4,7,8),true,(37963/100000)⟩⟩, ⟨.polynomial 60,[61, 800, 54],⟨areaIndex (5,1,8),true,(378523/1000000)⟩⟩,
    ⟨.polynomial 111,[62, 800, 796],⟨areaIndex (5,1,9),true,(59957/200000)⟩⟩, ⟨.polynomial 96,[803, 802, 45],⟨areaIndex (5,7,8),true,(77237/200000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(77237/200000)⟩, ⟨areaIndex (5,1,9),true,(59957/200000)⟩, ⟨areaIndex (5,1,8),true,(378523/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(37963/100000)⟩, ⟨areaIndex (4,6,8),true,(403909/1000000)⟩, ⟨areaIndex (4,1,9),false,(234309/500000)⟩,
    ⟨areaIndex (4,6,8),false,(468633/1000000)⟩, ⟨areaIndex (4,5,9),false,(397401/1000000)⟩, ⟨areaIndex (5,1,8),false,(227957/500000)⟩,
    ⟨areaIndex (4,5,8),false,(583423/1000000)⟩, ⟨areaIndex (3,6,8),false,(52477/125000)⟩, ⟨areaIndex (3,1,9),true,(473831/1000000)⟩] ++ state62

theorem areaSteps63_checked : replay facts clauses state62 areaSteps63 = some state63 := by
  decide +kernel

def areaSteps64 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[37, 848, 56, 771, 770, 769, 768],⟨areaIndex (0,6,9),true,(95093/500000)⟩⟩, ⟨.polynomial 124,[37, 44],⟨areaIndex (0,4,8),true,(141239/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[74, 30, 773, 772, 771, 770],⟨areaIndex (2,4,9),true,(22067/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[27, 18, 774, 773, 772, 771],⟨areaIndex (3,5,9),false,(134807/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[783, 16, 775, 774, 773, 772],⟨areaIndex (3,1,9),false,(149281/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, false⟩,[27, 815, 776, 775, 774, 773],⟨areaIndex (4,1,9),true,(81379/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[77, 9, 777, 776, 775, 774],⟨areaIndex (4,7,9),true,(168711/1000000)⟩⟩, ⟨.polynomial 135,[23, 807],⟨areaIndex (4,5,9),true,(16153/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[21, 780, 779, 778, 777, 776],⟨areaIndex (1,8,9),false,(208693/1000000)⟩⟩, ⟨.polynomial 68,[76, 8, 811],⟨areaIndex (0,5,9),true,(409597/1000000)⟩⟩,
    ⟨.polynomial 98,[7, 52, 817],⟨areaIndex (2,4,8),true,(131433/250000)⟩⟩, ⟨.polynomial 4,[790, 25, 822],⟨areaIndex (3,4,6),false,(54751/100000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(54751/100000)⟩, ⟨areaIndex (2,4,8),true,(131433/250000)⟩, ⟨areaIndex (0,5,9),true,(409597/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(208693/1000000)⟩, ⟨areaIndex (4,5,9),true,(16153/50000)⟩, ⟨areaIndex (4,7,9),true,(168711/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(81379/200000)⟩, ⟨areaIndex (3,1,9),false,(149281/250000)⟩, ⟨areaIndex (3,5,9),false,(134807/250000)⟩,
    ⟨areaIndex (2,4,9),true,(22067/100000)⟩, ⟨areaIndex (0,4,8),true,(141239/250000)⟩, ⟨areaIndex (0,6,9),true,(95093/500000)⟩] ++ state63

theorem areaSteps64_checked : replay facts clauses state63 areaSteps64 = some state64 := by
  decide +kernel

def areaSteps65 : List Step :=
  [⟨.polynomial 69,[8, 831, 814],⟨areaIndex (3,6,9),false,(88307/250000)⟩⟩, ⟨.polynomial 121,[25, 829, 65],⟨areaIndex (3,7,8),false,(11219/40000)⟩⟩,
    ⟨.polynomial 121,[26, 830, 84],⟨areaIndex (1,7,8),false,(330341/1000000)⟩⟩, ⟨.polynomial 5,[7, 822, 815],⟨areaIndex (4,5,8),true,(25453/50000)⟩⟩,
    ⟨.polynomial 6,[788, 827, 20],⟨areaIndex (1,6,8),false,(118231/500000)⟩⟩, ⟨.polynomial 70,[22, 57, 815],⟨areaIndex (4,1,6),false,(157709/1000000)⟩⟩,
    ⟨.polynomial 72,[11, 825, 65],⟨areaIndex (4,7,8),true,(381257/1000000)⟩⟩, ⟨.polynomial 73,[875, 17, 58, 52, 813],⟨areaIndex (0,1,8),true,(58443/250000)⟩⟩,
    ⟨.polynomial 142,[876, 52, 59, 867, 71],⟨areaIndex (0,2,5),true,(160589/1000000)⟩⟩, ⟨.polynomial 125,[58, 864, 873, 77, 56],⟨areaIndex (0,6,7),true,(25977/250000)⟩⟩,
    ⟨.polynomial 143,[1, 47, 61, 88, 804],⟨areaIndex (0,2,6),true,(154827/1000000)⟩⟩, ⟨.polynomial 144,[0, 97, 62, 850, 50],⟨areaIndex (0,2,7),true,(24061/250000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24061/250000)⟩, ⟨areaIndex (0,2,6),true,(154827/1000000)⟩, ⟨areaIndex (0,6,7),true,(25977/250000)⟩,
    ⟨areaIndex (0,2,5),true,(160589/1000000)⟩, ⟨areaIndex (0,1,8),true,(58443/250000)⟩, ⟨areaIndex (4,7,8),true,(381257/1000000)⟩,
    ⟨areaIndex (4,1,6),false,(157709/1000000)⟩, ⟨areaIndex (1,6,8),false,(118231/500000)⟩, ⟨areaIndex (4,5,8),true,(25453/50000)⟩,
    ⟨areaIndex (1,7,8),false,(330341/1000000)⟩, ⟨areaIndex (3,7,8),false,(11219/40000)⟩, ⟨areaIndex (3,6,9),false,(88307/250000)⟩] ++ state64

theorem areaSteps65_checked : replay facts clauses state64 areaSteps65 = some state65 := by
  decide +kernel

def areaSteps66 : List Step :=
  [⟨.polynomial 136,[96, 851, 54, 856, 53],⟨areaIndex (2,3,7),true,(24119/250000)⟩⟩, ⟨.polynomial 13,[857, 51, 14, 98, 810],⟨areaIndex (2,7,8),true,(176147/1000000)⟩⟩,
    ⟨.polynomial 137,[92, 0, 52, 853, 53],⟨areaIndex (2,5,7),true,(33143/200000)⟩⟩, ⟨.polynomial 15,[57, 47, 863, 48, 37],⟨areaIndex (2,3,4),true,(73393/250000)⟩⟩,
    ⟨.polynomial 145,[58, 41, 814, 89, 38],⟨areaIndex (2,3,1),true,(18543/125000)⟩⟩, ⟨.polynomial 16,[52, 845, 51, 847, 47],⟨areaIndex (3,4,7),true,(249167/1000000)⟩⟩,
    ⟨.polynomial 76,[848, 43, 47, 846, 48],⟨areaIndex (3,7,8),true,(82261/500000)⟩⟩, ⟨.polynomial 100,[3, 838, 20, 851, 809],⟨areaIndex (2,4,9),true,(111723/500000)⟩⟩,
    ⟨.polynomial 21,[2, 839, 852, 13, 810],⟨areaIndex (4,7,9),true,(171933/1000000)⟩⟩, ⟨.polynomial 101,[71, 835, 23, 852, 29],⟨areaIndex (0,5,6),true,(64859/500000)⟩⟩,
    ⟨.polynomial 22,[65, 836, 862, 853, 30],⟨areaIndex (2,5,6),true,(36009/200000)⟩⟩, ⟨.polynomial 138,[58, 838, 854, 19, 50],⟨areaIndex (4,5,6),true,(178561/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(178561/1000000)⟩, ⟨areaIndex (2,5,6),true,(36009/200000)⟩, ⟨areaIndex (0,5,6),true,(64859/500000)⟩,
    ⟨areaIndex (4,7,9),true,(171933/1000000)⟩, ⟨areaIndex (2,4,9),true,(111723/500000)⟩, ⟨areaIndex (3,7,8),true,(82261/500000)⟩,
    ⟨areaIndex (3,4,7),true,(249167/1000000)⟩, ⟨areaIndex (2,3,1),true,(18543/125000)⟩, ⟨areaIndex (2,3,4),true,(73393/250000)⟩,
    ⟨areaIndex (2,5,7),true,(33143/200000)⟩, ⟨areaIndex (2,7,8),true,(176147/1000000)⟩, ⟨areaIndex (2,3,7),true,(24119/250000)⟩] ++ state65

theorem areaSteps66_checked : replay facts clauses state65 areaSteps66 = some state66 := by
  decide +kernel

def areaSteps67 : List Step :=
  [⟨.polynomial 102,[55, 838, 855, 37, 32],⟨areaIndex (5,1,6),true,(116497/1000000)⟩⟩, ⟨.polynomial 112,[893, 59, 70, 8, 821],⟨areaIndex (0,3,1),true,(14857/125000)⟩⟩,
    ⟨.polynomial 113,[0, 849, 71, 52, 817],⟨areaIndex (0,1,6),true,(13767/125000)⟩⟩, ⟨.polynomial 139,[818, 22, 51, 21, 849],⟨areaIndex (3,1,6),false,(460841/1000000)⟩⟩,
    ⟨.polynomial 104,[54, 92, 856, 97, 52],⟨areaIndex (1,6,7),true,(35841/250000)⟩⟩, ⟨.polynomial 129,[815, 32, 46, 49, 851],⟨areaIndex (5,1,9),false,(15029/40000)⟩⟩,
    ⟨.polynomial 26,[853, 87, 852, 840, 47],⟨areaIndex (1,6,8),true,(171813/1000000)⟩⟩, ⟨.polynomial 27,[80, 47, 891, 93, 31],⟨areaIndex (0,6,8),true,(264799/1000000)⟩⟩,
    ⟨.polynomial 131,[862, 96, 860, 44, 30],⟨areaIndex (5,1,7),true,(196679/1000000)⟩⟩, ⟨.polynomial 126,[43, 845, 77, 852, 54],⟨areaIndex (0,8,9),true,(82927/500000)⟩⟩,
    ⟨.polynomial 33,[26, 27, 889, 856, 836],⟨areaIndex (1,7,8),true,(211821/1000000)⟩⟩, ⟨.polynomial 33,[837, 32, 890, 857, 28],⟨areaIndex (0,1,8),false,(91859/200000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(91859/200000)⟩, ⟨areaIndex (1,7,8),true,(211821/1000000)⟩, ⟨areaIndex (0,8,9),true,(82927/500000)⟩,
    ⟨areaIndex (5,1,7),true,(196679/1000000)⟩, ⟨areaIndex (0,6,8),true,(264799/1000000)⟩, ⟨areaIndex (1,6,8),true,(171813/1000000)⟩,
    ⟨areaIndex (5,1,9),false,(15029/40000)⟩, ⟨areaIndex (1,6,7),true,(35841/250000)⟩, ⟨areaIndex (3,1,6),false,(460841/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(13767/125000)⟩, ⟨areaIndex (0,3,1),true,(14857/125000)⟩, ⟨areaIndex (5,1,6),true,(116497/1000000)⟩] ++ state66

theorem areaSteps67_checked : replay facts clauses state66 areaSteps67 = some state67 := by
  decide +kernel

def areaSteps68 : List Step :=
  [⟨.polynomial 82,[68, 5, 61, 52, 820],⟨areaIndex (3,6,8),true,(325731/1000000)⟩⟩, ⟨.polynomial 35,[69, 94, 62, 856, 821],⟨areaIndex (3,8,9),true,(131929/1000000)⟩⟩,
    ⟨.polynomial 105,[59, 41, 857, 52, 860],⟨areaIndex (5,8,9),false,(62359/500000)⟩⟩, ⟨.polynomial 106,[32, 851, 858, 51, 60],⟨areaIndex (7,8,9),true,(122333/1000000)⟩⟩,
    ⟨.polynomial 83,[56, 5, 33, 9, 824],⟨areaIndex (6,7,8),true,(102991/500000)⟩⟩, ⟨.polynomial 36,[863, 849, 860, 10, 59],⟨areaIndex (1,8,9),true,(8591/50000)⟩⟩,
    ⟨.polynomial 37,[88, 861, 8, 874, 829],⟨areaIndex (0,4,9),true,(31031/100000)⟩⟩, ⟨.polynomial 38,[0, 855, 45, 862, 62],⟨areaIndex (0,8,9),true,(168473/1000000)⟩⟩,
    ⟨.polynomial 40,[24, 856, 884, 863, 63],⟨areaIndex (2,8,9),true,(214701/1000000)⟩⟩, ⟨.polynomial 107,[68, 853, 7, 855, 48],⟨areaIndex (3,6,9),true,(53989/200000)⟩⟩,
    ⟨.polynomial 41,[52, 854, 865, 856, 49],⟨areaIndex (4,6,9),true,(13923/62500)⟩⟩, ⟨.polynomial 86,[35, 902, 33],⟨areaIndex (0,2,8),true,(365391/1000000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(365391/1000000)⟩, ⟨areaIndex (4,6,9),true,(13923/62500)⟩, ⟨areaIndex (3,6,9),true,(53989/200000)⟩,
    ⟨areaIndex (2,8,9),true,(214701/1000000)⟩, ⟨areaIndex (0,8,9),true,(168473/1000000)⟩, ⟨areaIndex (0,4,9),true,(31031/100000)⟩,
    ⟨areaIndex (1,8,9),true,(8591/50000)⟩, ⟨areaIndex (6,7,8),true,(102991/500000)⟩, ⟨areaIndex (7,8,9),true,(122333/1000000)⟩,
    ⟨areaIndex (5,8,9),false,(62359/500000)⟩, ⟨areaIndex (3,8,9),true,(131929/1000000)⟩, ⟨areaIndex (3,6,8),true,(325731/1000000)⟩] ++ state67

theorem areaSteps68_checked : replay facts clauses state67 areaSteps68 = some state68 := by
  decide +kernel

def areaSteps69 : List Step :=
  [⟨.polynomial 127,[912, 38, 875],⟨areaIndex (0,3,6),true,(72477/250000)⟩⟩, ⟨.polynomial 123,[913, 904, 30],⟨areaIndex (0,3,8),true,(175261/500000)⟩⟩,
    ⟨.polynomial 87,[0, 6, 837],⟨areaIndex (0,3,9),true,(72799/200000)⟩⟩, ⟨.polynomial 115,[911, 24, 874],⟨areaIndex (0,4,1),true,(37017/125000)⟩⟩,
    ⟨.polynomial 116,[30, 20, 867],⟨areaIndex (0,5,8),true,(487517/1000000)⟩⟩, ⟨.polynomial 43,[40, 38, 883],⟨areaIndex (2,3,5),true,(355191/1000000)⟩⟩,
    ⟨.polynomial 140,[41, 893, 881],⟨areaIndex (2,3,6),true,(70619/250000)⟩⟩, ⟨.polynomial 45,[852, 32, 31],⟨areaIndex (2,4,6),false,(268847/500000)⟩⟩,
    ⟨.polynomial 128,[36, 11, 875],⟨areaIndex (2,4,8),true,(531147/1000000)⟩⟩, ⟨.polynomial 109,[897, 12, 18],⟨areaIndex (2,5,8),true,(783983/1000000)⟩⟩,
    ⟨.polynomial 117,[849, 89, 844],⟨areaIndex (3,4,5),false,(12741/15625)⟩⟩, ⟨.polynomial 110,[849, 88, 55],⟨areaIndex (3,4,5),true,(669763/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(669763/1000000)⟩, ⟨areaIndex (3,4,5),false,(12741/15625)⟩, ⟨areaIndex (2,5,8),true,(783983/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(531147/1000000)⟩, ⟨areaIndex (2,4,6),false,(268847/500000)⟩, ⟨areaIndex (2,3,6),true,(70619/250000)⟩,
    ⟨areaIndex (2,3,5),true,(355191/1000000)⟩, ⟨areaIndex (0,5,8),true,(487517/1000000)⟩, ⟨areaIndex (0,4,1),true,(37017/125000)⟩,
    ⟨areaIndex (0,3,9),true,(72799/200000)⟩, ⟨areaIndex (0,3,8),true,(175261/500000)⟩, ⟨areaIndex (0,3,6),true,(72477/250000)⟩] ++ state68

theorem areaSteps69_checked : replay facts clauses state68 areaSteps69 = some state69 := by
  decide +kernel

def areaSteps70 : List Step :=
  [⟨.polynomial 132,[850, 23, 76],⟨areaIndex (3,4,6),true,(2429/6250)⟩⟩, ⟨.polynomial 88,[893, 23, 880],⟨areaIndex (3,4,8),true,(317929/1000000)⟩⟩,
    ⟨.polynomial 89,[892, 890, 29],⟨areaIndex (3,5,1),true,(382679/1000000)⟩⟩, ⟨.polynomial 133,[91, 70, 33],⟨areaIndex (3,5,1),false,(105483/200000)⟩⟩,
    ⟨.polynomial 51,[895, 27, 879],⟨areaIndex (3,5,8),true,(511731/1000000)⟩⟩, ⟨.polynomial 90,[896, 19, 879],⟨areaIndex (3,5,9),true,(91189/200000)⟩⟩,
    ⟨.polynomial 91,[74, 853, 878],⟨areaIndex (3,5,8),false,(150307/250000)⟩⟩, ⟨.polynomial 52,[895, 894, 38],⟨areaIndex (3,1,6),true,(82341/250000)⟩⟩,
    ⟨.polynomial 53,[896, 49, 33],⟨areaIndex (3,1,8),true,(469343/1000000)⟩⟩, ⟨.polynomial 92,[76, 856, 27],⟨areaIndex (3,1,8),false,(36269/62500)⟩⟩,
    ⟨.polynomial 92,[1, 857, 28],⟨areaIndex (3,1,9),true,(486163/1000000)⟩⟩, ⟨.polynomial 134,[70, 858, 879],⟨areaIndex (3,6,8),false,(103807/250000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(103807/250000)⟩, ⟨areaIndex (3,1,9),true,(486163/1000000)⟩, ⟨areaIndex (3,1,8),false,(36269/62500)⟩,
    ⟨areaIndex (3,1,8),true,(469343/1000000)⟩, ⟨areaIndex (3,1,6),true,(82341/250000)⟩, ⟨areaIndex (3,5,8),false,(150307/250000)⟩,
    ⟨areaIndex (3,5,9),true,(91189/200000)⟩, ⟨areaIndex (3,5,8),true,(511731/1000000)⟩, ⟨areaIndex (3,5,1),false,(105483/200000)⟩,
    ⟨areaIndex (3,5,1),true,(382679/1000000)⟩, ⟨areaIndex (3,4,8),true,(317929/1000000)⟩, ⟨areaIndex (3,4,6),true,(2429/6250)⟩] ++ state69

theorem areaSteps70_checked : replay facts clauses state69 areaSteps70 = some state70 := by
  decide +kernel

def areaSteps71 : List Step :=
  [⟨.polynomial 93,[858, 856, 86],⟨areaIndex (4,5,8),false,(290277/500000)⟩⟩, ⟨.polynomial 93,[859, 69, 857],⟨areaIndex (5,1,8),false,(450017/1000000)⟩⟩,
    ⟨.polynomial 94,[860, 91, 87],⟨areaIndex (4,5,9),false,(394539/1000000)⟩⟩, ⟨.polynomial 56,[898, 859, 44],⟨areaIndex (4,6,8),false,(234279/500000)⟩⟩,
    ⟨.polynomial 57,[860, 895, 34],⟨areaIndex (4,1,9),false,(468551/1000000)⟩⟩, ⟨.polynomial 58,[30, 896, 885],⟨areaIndex (4,6,8),true,(6387/15625)⟩⟩,
    ⟨.polynomial 59,[57, 897, 38],⟨areaIndex (4,7,8),true,(193633/500000)⟩⟩, ⟨.polynomial 60,[54, 894, 48],⟨areaIndex (5,1,8),true,(38131/100000)⟩⟩,
    ⟨.polynomial 111,[55, 894, 890],⟨areaIndex (5,1,9),true,(302497/1000000)⟩⟩, ⟨.polynomial 96,[897, 896, 40],⟨areaIndex (5,7,8),true,(195991/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[33, 942, 50, 865, 864, 863, 862],⟨areaIndex (0,6,9),true,(48389/250000)⟩⟩, ⟨.polynomial 124,[33, 39],⟨areaIndex (0,4,8),true,(580953/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(580953/1000000)⟩, ⟨areaIndex (0,6,9),true,(48389/250000)⟩, ⟨areaIndex (5,7,8),true,(195991/500000)⟩,
    ⟨areaIndex (5,1,9),true,(302497/1000000)⟩, ⟨areaIndex (5,1,8),true,(38131/100000)⟩, ⟨areaIndex (4,7,8),true,(193633/500000)⟩,
    ⟨areaIndex (4,6,8),true,(6387/15625)⟩, ⟨areaIndex (4,1,9),false,(468551/1000000)⟩, ⟨areaIndex (4,6,8),false,(234279/500000)⟩,
    ⟨areaIndex (4,5,9),false,(394539/1000000)⟩, ⟨areaIndex (5,1,8),false,(450017/1000000)⟩, ⟨areaIndex (4,5,8),false,(290277/500000)⟩] ++ state70

theorem areaSteps71_checked : replay facts clauses state70 areaSteps71 = some state71 := by
  decide +kernel

def areaSteps72 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[68, 27, 867, 866, 865, 864],⟨areaIndex (2,4,9),true,(224923/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[26, 18, 868, 867, 866, 865],⟨areaIndex (3,5,9),false,(534619/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[877, 16, 869, 868, 867, 866],⟨areaIndex (3,1,9),false,(119417/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[69, 8, 870, 869, 868, 867],⟨areaIndex (4,7,9),true,(43393/250000)⟩⟩,
    ⟨.polynomial 135,[22, 900],⟨areaIndex (4,5,9),true,(329367/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[20, 873, 872, 871, 870, 869],⟨areaIndex (1,8,9),false,(51337/250000)⟩⟩,
    ⟨.polynomial 68,[68, 7, 904],⟨areaIndex (0,5,9),true,(208137/500000)⟩⟩, ⟨.polynomial 98,[6, 46, 910],⟨areaIndex (2,4,8),true,(33289/62500)⟩⟩,
    ⟨.polynomial 4,[31, 24, 915],⟨areaIndex (3,4,1),true,(202751/250000)⟩⟩, ⟨.polynomial 69,[7, 924, 907],⟨areaIndex (3,6,9),false,(348619/1000000)⟩⟩,
    ⟨.polynomial 121,[24, 922, 59],⟨areaIndex (3,7,8),false,(275483/1000000)⟩⟩, ⟨.polynomial 5,[6, 914, 907],⟨areaIndex (4,5,8),true,(515367/1000000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(515367/1000000)⟩, ⟨areaIndex (3,7,8),false,(275483/1000000)⟩, ⟨areaIndex (3,6,9),false,(348619/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(202751/250000)⟩, ⟨areaIndex (2,4,8),true,(33289/62500)⟩, ⟨areaIndex (0,5,9),true,(208137/500000)⟩,
    ⟨areaIndex (1,8,9),false,(51337/250000)⟩, ⟨areaIndex (4,5,9),true,(329367/1000000)⟩, ⟨areaIndex (4,7,9),true,(43393/250000)⟩,
    ⟨areaIndex (3,1,9),false,(119417/200000)⟩, ⟨areaIndex (3,5,9),false,(534619/1000000)⟩, ⟨areaIndex (2,4,9),true,(224923/1000000)⟩] ++ state71

theorem areaSteps72_checked : replay facts clauses state71 areaSteps72 = some state72 := by
  decide +kernel

def areaSteps73 : List Step :=
  [⟨.polynomial 6,[880, 919, 18],⟨areaIndex (1,6,8),false,(231603/1000000)⟩⟩, ⟨.polynomial 72,[9, 916, 57],⟨areaIndex (4,7,8),true,(77781/200000)⟩⟩,
    ⟨.polynomial 73,[966, 14, 50, 46, 904],⟨areaIndex (0,1,8),true,(120147/500000)⟩⟩, ⟨.polynomial 142,[967, 46, 51, 958, 63],⟨areaIndex (0,2,5),true,(1727/10000)⟩⟩,
    ⟨.polynomial 146,[0, 86, 52, 85, 894],⟨areaIndex (0,2,7),true,(12687/125000)⟩⟩, ⟨.polynomial 136,[85, 940, 46, 945, 45],⟨areaIndex (2,3,7),true,(99633/1000000)⟩⟩,
    ⟨.polynomial 13,[946, 44, 10, 87, 899],⟨areaIndex (2,7,8),true,(179821/1000000)⟩⟩, ⟨.polynomial 15,[48, 41, 951, 42, 31],⟨areaIndex (2,3,4),true,(303329/1000000)⟩⟩,
    ⟨.polynomial 145,[49, 35, 902, 76, 32],⟨areaIndex (2,3,1),true,(32893/200000)⟩⟩, ⟨.polynomial 16,[45, 933, 12, 935, 41],⟨areaIndex (3,4,7),true,(130553/500000)⟩⟩,
    ⟨.polynomial 76,[936, 37, 41, 934, 42],⟨areaIndex (3,7,8),true,(86497/500000)⟩⟩, ⟨.polynomial 20,[14, 926, 939, 929, 897],⟨areaIndex (4,1,9),true,(82091/200000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(82091/200000)⟩, ⟨areaIndex (3,7,8),true,(86497/500000)⟩, ⟨areaIndex (3,4,7),true,(130553/500000)⟩,
    ⟨areaIndex (2,3,1),true,(32893/200000)⟩, ⟨areaIndex (2,3,4),true,(303329/1000000)⟩, ⟨areaIndex (2,7,8),true,(179821/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(99633/1000000)⟩, ⟨areaIndex (0,2,7),true,(12687/125000)⟩, ⟨areaIndex (0,2,5),true,(1727/10000)⟩,
    ⟨areaIndex (0,1,8),true,(120147/500000)⟩, ⟨areaIndex (4,7,8),true,(77781/200000)⟩, ⟨areaIndex (1,6,8),false,(231603/1000000)⟩] ++ state72

theorem areaSteps73_checked : replay facts clauses state72 areaSteps73 = some state73 := by
  decide +kernel

def areaSteps74 : List Step :=
  [⟨.polynomial 21,[2, 927, 940, 10, 898],⟨areaIndex (4,7,9),true,(7091/40000)⟩⟩, ⟨.polynomial 22,[55, 923, 949, 940, 23],⟨areaIndex (2,5,6),true,(11407/62500)⟩⟩,
    ⟨.polynomial 138,[50, 925, 941, 14, 43],⟨areaIndex (4,5,6),true,(183319/1000000)⟩⟩, ⟨.polynomial 102,[48, 925, 942, 30, 25],⟨areaIndex (5,1,6),true,(11919/100000)⟩⟩,
    ⟨.polynomial 112,[980, 19, 60, 7, 908],⟨areaIndex (0,3,1),true,(15667/125000)⟩⟩, ⟨.polynomial 113,[0, 936, 61, 45, 904],⟨areaIndex (0,1,6),true,(22621/200000)⟩⟩,
    ⟨.polynomial 104,[46, 79, 942, 83, 44],⟨areaIndex (1,6,7),true,(73879/500000)⟩⟩, ⟨.polynomial 129,[901, 25, 38, 41, 937],⟨areaIndex (5,1,9),false,(92653/250000)⟩⟩,
    ⟨.polynomial 26,[39, 19, 939, 74, 938],⟨areaIndex (1,6,9),false,(133341/1000000)⟩⟩, ⟨.polynomial 147,[49, 925, 80, 927, 23],⟨areaIndex (1,6,8),true,(174757/1000000)⟩⟩,
    ⟨.polynomial 131,[948, 83, 946, 36, 23],⟨areaIndex (5,1,7),true,(203837/1000000)⟩⟩, ⟨.polynomial 126,[35, 931, 66, 938, 46],⟨areaIndex (0,8,9),true,(4279/25000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(4279/25000)⟩, ⟨areaIndex (5,1,7),true,(203837/1000000)⟩, ⟨areaIndex (1,6,8),true,(174757/1000000)⟩,
    ⟨areaIndex (1,6,9),false,(133341/1000000)⟩, ⟨areaIndex (5,1,9),false,(92653/250000)⟩, ⟨areaIndex (1,6,7),true,(73879/500000)⟩,
    ⟨areaIndex (0,1,6),true,(22621/200000)⟩, ⟨areaIndex (0,3,1),true,(15667/125000)⟩, ⟨areaIndex (5,1,6),true,(11919/100000)⟩,
    ⟨areaIndex (4,5,6),true,(183319/1000000)⟩, ⟨areaIndex (2,5,6),true,(11407/62500)⟩, ⟨areaIndex (4,7,9),true,(7091/40000)⟩] ++ state73

theorem areaSteps74_checked : replay facts clauses state73 areaSteps74 = some state74 := by
  decide +kernel

def areaSteps75 : List Step :=
  [⟨.polynomial 33,[21, 22, 975, 942, 922],⟨areaIndex (1,7,8),true,(108891/500000)⟩⟩, ⟨.polynomial 82,[59, 3, 52, 43, 905],⟨areaIndex (3,6,8),true,(337363/1000000)⟩⟩,
    ⟨.polynomial 35,[60, 80, 53, 941, 906],⟨areaIndex (3,8,9),true,(26801/200000)⟩⟩, ⟨.polynomial 106,[25, 935, 942, 41, 50],⟨areaIndex (7,8,9),true,(125091/1000000)⟩⟩,
    ⟨.polynomial 83,[46, 3, 26, 6, 908],⟨areaIndex (6,7,8),true,(214061/1000000)⟩⟩, ⟨.polynomial 36,[947, 933, 944, 7, 49],⟨areaIndex (1,8,9),true,(10777/62500)⟩⟩,
    ⟨.polynomial 37,[75, 945, 6, 958, 913],⟨areaIndex (0,4,9),true,(321093/1000000)⟩⟩, ⟨.polynomial 38,[0, 939, 36, 946, 52],⟨areaIndex (0,8,9),true,(17381/100000)⟩⟩,
    ⟨.polynomial 107,[57, 936, 5, 938, 38],⟨areaIndex (3,6,9),true,(280867/1000000)⟩⟩, ⟨.polynomial 41,[21, 937, 948, 939, 39],⟨areaIndex (4,6,9),true,(228009/1000000)⟩⟩,
    ⟨.polynomial 86,[29, 985, 27],⟨areaIndex (0,2,8),true,(374317/1000000)⟩⟩, ⟨.polynomial 123,[995, 986, 24],⟨areaIndex (0,3,8),true,(179497/500000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(179497/500000)⟩, ⟨areaIndex (0,2,8),true,(374317/1000000)⟩, ⟨areaIndex (4,6,9),true,(228009/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(280867/1000000)⟩, ⟨areaIndex (0,8,9),true,(17381/100000)⟩, ⟨areaIndex (0,4,9),true,(321093/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(10777/62500)⟩, ⟨areaIndex (6,7,8),true,(214061/1000000)⟩, ⟨areaIndex (7,8,9),true,(125091/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(26801/200000)⟩, ⟨areaIndex (3,6,8),true,(337363/1000000)⟩, ⟨areaIndex (1,7,8),true,(108891/500000)⟩] ++ state74

theorem areaSteps75_checked : replay facts clauses state74 areaSteps75 = some state75 := by
  decide +kernel

def areaSteps76 : List Step :=
  [⟨.polynomial 115,[992, 18, 955],⟨areaIndex (0,4,1),true,(59821/200000)⟩⟩, ⟨.polynomial 140,[31, 972, 960],⟨areaIndex (2,3,6),true,(285633/1000000)⟩⟩,
    ⟨.polynomial 45,[931, 24, 23],⟨areaIndex (2,4,6),false,(530469/1000000)⟩⟩, ⟨.polynomial 117,[926, 72, 921],⟨areaIndex (3,4,5),false,(808431/1000000)⟩⟩,
    ⟨.polynomial 110,[926, 71, 40],⟨areaIndex (3,4,5),true,(343049/500000)⟩⟩, ⟨.polynomial 132,[927, 15, 59],⟨areaIndex (3,4,6),true,(405131/1000000)⟩⟩,
    ⟨.polynomial 88,[970, 15, 957],⟨areaIndex (3,4,8),true,(64001/200000)⟩⟩, ⟨.polynomial 89,[969, 967, 20],⟨areaIndex (3,5,1),true,(389837/1000000)⟩⟩,
    ⟨.polynomial 133,[74, 53, 24],⟨areaIndex (3,5,1),false,(63969/125000)⟩⟩, ⟨.polynomial 51,[972, 19, 956],⟨areaIndex (3,5,8),true,(523363/1000000)⟩⟩,
    ⟨.polynomial 90,[973, 13, 956],⟨areaIndex (3,5,9),true,(466867/1000000)⟩⟩, ⟨.polynomial 91,[57, 930, 955],⟨areaIndex (3,5,8),false,(596619/1000000)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(596619/1000000)⟩, ⟨areaIndex (3,5,9),true,(466867/1000000)⟩, ⟨areaIndex (3,5,8),true,(523363/1000000)⟩,
    ⟨areaIndex (3,5,1),false,(63969/125000)⟩, ⟨areaIndex (3,5,1),true,(389837/1000000)⟩, ⟨areaIndex (3,4,8),true,(64001/200000)⟩,
    ⟨areaIndex (3,4,6),true,(405131/1000000)⟩, ⟨areaIndex (3,4,5),true,(343049/500000)⟩, ⟨areaIndex (3,4,5),false,(808431/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(530469/1000000)⟩, ⟨areaIndex (2,3,6),true,(285633/1000000)⟩, ⟨areaIndex (0,4,1),true,(59821/200000)⟩] ++ state75

theorem areaSteps76_checked : replay facts clauses state75 areaSteps76 = some state76 := by
  decide +kernel

def areaSteps77 : List Step :=
  [⟨.polynomial 52,[972, 971, 29],⟨areaIndex (3,1,6),true,(166879/500000)⟩⟩, ⟨.polynomial 148,[58, 16, 28],⟨areaIndex (3,1,6),false,(449559/1000000)⟩⟩,
    ⟨.polynomial 53,[974, 39, 25],⟨areaIndex (3,1,8),true,(7559/15625)⟩⟩, ⟨.polynomial 92,[60, 934, 21],⟨areaIndex (3,1,8),false,(579653/1000000)⟩⟩,
    ⟨.polynomial 92,[1, 935, 22],⟨areaIndex (3,1,9),true,(62651/125000)⟩⟩, ⟨.polynomial 134,[55, 936, 957],⟨areaIndex (3,6,8),false,(410619/1000000)⟩⟩,
    ⟨.polynomial 93,[936, 934, 70],⟨areaIndex (4,5,8),false,(577767/1000000)⟩⟩, ⟨.polynomial 93,[937, 55, 935],⟨areaIndex (5,1,8),false,(44371/100000)⟩⟩,
    ⟨.polynomial 56,[975, 936, 34],⟨areaIndex (4,6,8),false,(232807/500000)⟩⟩, ⟨.polynomial 57,[937, 972, 27],⟨areaIndex (4,1,9),false,(467939/1000000)⟩⟩,
    ⟨.polynomial 58,[24, 973, 962],⟨areaIndex (4,6,8),true,(414009/1000000)⟩⟩, ⟨.polynomial 59,[46, 974, 31],⟨areaIndex (4,7,8),true,(197683/500000)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(197683/500000)⟩, ⟨areaIndex (4,6,8),true,(414009/1000000)⟩, ⟨areaIndex (4,1,9),false,(467939/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(232807/500000)⟩, ⟨areaIndex (5,1,8),false,(44371/100000)⟩, ⟨areaIndex (4,5,8),false,(577767/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(410619/1000000)⟩, ⟨areaIndex (3,1,9),true,(62651/125000)⟩, ⟨areaIndex (3,1,8),false,(579653/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(7559/15625)⟩, ⟨areaIndex (3,1,6),false,(449559/1000000)⟩, ⟨areaIndex (3,1,6),true,(166879/500000)⟩] ++ state76

theorem areaSteps77_checked : replay facts clauses state76 areaSteps77 = some state77 := by
  decide +kernel

def areaSteps78 : List Step :=
  [⟨.polynomial 111,[44, 970, 966],⟨areaIndex (5,1,9),true,(30519/100000)⟩⟩, ⟨.polynomial 96,[973, 972, 32],⟨areaIndex (5,7,8),true,(400061/1000000)⟩⟩,
    ⟨.polynomial 124,[26, 30],⟨areaIndex (0,4,8),true,(298889/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[23, 15, 942, 941, 940, 939],⟨areaIndex (3,5,9),false,(530183/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[951, 12, 943, 942, 941, 940],⟨areaIndex (3,1,9),false,(149227/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[55, 5, 944, 943, 942, 941],⟨areaIndex (4,7,9),true,(179037/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[15, 946, 945, 944, 943, 942],⟨areaIndex (1,8,9),false,(50353/250000)⟩⟩, ⟨.polynomial 4,[25, 18, 986],⟨areaIndex (3,4,1),true,(831889/1000000)⟩⟩,
    ⟨.polynomial 69,[4, 995, 978],⟨areaIndex (3,6,9),false,(344183/1000000)⟩⟩, ⟨.polynomial 121,[17, 993, 44],⟨areaIndex (3,7,8),false,(268871/1000000)⟩⟩,
    ⟨.polynomial 6,[950, 989, 11],⟨areaIndex (1,6,8),false,(113181/500000)⟩⟩, ⟨.polynomial 72,[5, 986, 43],⟨areaIndex (4,7,8),true,(49641/125000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49641/125000)⟩, ⟨areaIndex (1,6,8),false,(113181/500000)⟩, ⟨areaIndex (3,7,8),false,(268871/1000000)⟩,
    ⟨areaIndex (3,6,9),false,(344183/1000000)⟩, ⟨areaIndex (3,4,1),true,(831889/1000000)⟩, ⟨areaIndex (1,8,9),false,(50353/250000)⟩,
    ⟨areaIndex (4,7,9),true,(179037/1000000)⟩, ⟨areaIndex (3,1,9),false,(149227/250000)⟩, ⟨areaIndex (3,5,9),false,(530183/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(298889/500000)⟩, ⟨areaIndex (5,7,8),true,(400061/1000000)⟩, ⟨areaIndex (5,1,9),true,(30519/100000)⟩] ++ state77

theorem areaSteps78_checked : replay facts clauses state77 areaSteps78 = some state78 := by
  decide +kernel

def areaSteps79 : List Step :=
  [⟨.polynomial 73,[1036, 9, 37, 35, 974],⟨areaIndex (0,1,8),true,(248173/1000000)⟩⟩, ⟨.polynomial 136,[65, 1008, 35, 1013, 34],⟨areaIndex (2,3,7),true,(51627/500000)⟩⟩,
    ⟨.polynomial 145,[36, 23, 968, 24, 20],⟨areaIndex (2,3,1),true,(183793/1000000)⟩⟩, ⟨.polynomial 16,[34, 999, 7, 1001, 30],⟨areaIndex (3,4,7),true,(275861/1000000)⟩⟩,
    ⟨.polynomial 76,[1002, 25, 30, 1000, 31],⟨areaIndex (3,7,8),true,(91513/500000)⟩⟩, ⟨.polynomial 20,[9, 992, 1005, 995, 963],⟨areaIndex (4,1,9),true,(416151/1000000)⟩⟩,
    ⟨.polynomial 21,[2, 993, 1006, 6, 964],⟨areaIndex (4,7,9),true,(91771/500000)⟩⟩, ⟨.polynomial 102,[35, 989, 1006, 18, 15],⟨areaIndex (5,1,6),true,(24383/200000)⟩⟩,
    ⟨.polynomial 112,[1044, 12, 43, 5, 972],⟨areaIndex (0,3,1),true,(133627/1000000)⟩⟩, ⟨.polynomial 113,[0, 1000, 44, 32, 968],⟨areaIndex (0,1,6),true,(58139/500000)⟩⟩,
    ⟨.polynomial 104,[33, 57, 1006, 60, 30],⟨areaIndex (1,6,7),true,(76717/500000)⟩⟩, ⟨.polynomial 129,[965, 16, 25, 27, 1001],⟨areaIndex (5,1,9),false,(182341/500000)⟩⟩]

def state79 : List Endpoint :=
  [⟨areaIndex (5,1,9),false,(182341/500000)⟩, ⟨areaIndex (1,6,7),true,(76717/500000)⟩, ⟨areaIndex (0,1,6),true,(58139/500000)⟩,
    ⟨areaIndex (0,3,1),true,(133627/1000000)⟩, ⟨areaIndex (5,1,6),true,(24383/200000)⟩, ⟨areaIndex (4,7,9),true,(91771/500000)⟩,
    ⟨areaIndex (4,1,9),true,(416151/1000000)⟩, ⟨areaIndex (3,7,8),true,(91513/500000)⟩, ⟨areaIndex (3,4,7),true,(275861/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(183793/1000000)⟩, ⟨areaIndex (2,3,7),true,(51627/500000)⟩, ⟨areaIndex (0,1,8),true,(248173/1000000)⟩] ++ state78

theorem areaSteps79_checked : replay facts clauses state78 areaSteps79 = some state79 := by
  decide +kernel

def areaSteps80 : List Step :=
  [⟨.polynomial 26,[26, 13, 1003, 54, 1002],⟨areaIndex (1,6,9),false,(129521/1000000)⟩⟩, ⟨.polynomial 147,[36, 989, 59, 991, 16],⟨areaIndex (1,6,8),true,(9067/50000)⟩⟩,
    ⟨.polynomial 131,[1012, 61, 1010, 24, 16],⟨areaIndex (5,1,7),true,(106853/500000)⟩⟩, ⟨.polynomial 33,[14, 15, 1038, 1005, 985],⟨areaIndex (1,7,8),true,(112409/500000)⟩⟩,
    ⟨.polynomial 82,[45, 2, 37, 29, 968],⟨areaIndex (3,6,8),true,(44029/125000)⟩⟩, ⟨.polynomial 35,[46, 59, 38, 1004, 969],⟨areaIndex (3,8,9),true,(34147/250000)⟩⟩,
    ⟨.polynomial 106,[18, 998, 1005, 28, 35],⟨areaIndex (7,8,9),true,(128319/1000000)⟩⟩, ⟨.polynomial 83,[32, 3, 19, 5, 971],⟨areaIndex (6,7,8),true,(225113/1000000)⟩⟩,
    ⟨.polynomial 36,[1010, 996, 1007, 6, 35],⟨areaIndex (1,8,9),true,(174837/1000000)⟩⟩, ⟨.polynomial 107,[40, 997, 3, 999, 26],⟨areaIndex (3,6,9),true,(58899/200000)⟩⟩,
    ⟨.polynomial 41,[16, 998, 1009, 1000, 27],⟨areaIndex (4,6,9),true,(47019/200000)⟩⟩, ⟨.polynomial 115,[1051, 13, 1014],⟨areaIndex (0,4,1),true,(151139/500000)⟩⟩]

def state80 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(151139/500000)⟩, ⟨areaIndex (4,6,9),true,(47019/200000)⟩, ⟨areaIndex (3,6,9),true,(58899/200000)⟩,
    ⟨areaIndex (1,8,9),true,(174837/1000000)⟩, ⟨areaIndex (6,7,8),true,(225113/1000000)⟩, ⟨areaIndex (7,8,9),true,(128319/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(34147/250000)⟩, ⟨areaIndex (3,6,8),true,(44029/125000)⟩, ⟨areaIndex (1,7,8),true,(112409/500000)⟩,
    ⟨areaIndex (5,1,7),true,(106853/500000)⟩, ⟨areaIndex (1,6,8),true,(9067/50000)⟩, ⟨areaIndex (1,6,9),false,(129521/1000000)⟩] ++ state79

theorem areaSteps80_checked : replay facts clauses state79 areaSteps80 = some state80 := by
  decide +kernel

def areaSteps81 : List Step :=
  [⟨.polynomial 140,[22, 1031, 1019],⟨areaIndex (2,3,6),true,(144627/500000)⟩⟩, ⟨.polynomial 117,[984, 53, 979],⟨areaIndex (3,4,5),false,(801273/1000000)⟩⟩,
    ⟨.polynomial 132,[984, 9, 39],⟨areaIndex (3,4,6),true,(425241/1000000)⟩⟩, ⟨.polynomial 88,[1027, 9, 1014],⟨areaIndex (3,4,8),true,(80647/250000)⟩⟩,
    ⟨.polynomial 89,[1026, 1024, 13],⟨areaIndex (3,5,1),true,(199853/500000)⟩⟩, ⟨.polynomial 133,[54, 36, 17],⟨areaIndex (3,5,1),false,(494723/1000000)⟩⟩,
    ⟨.polynomial 51,[1029, 13, 1013],⟨areaIndex (3,5,8),true,(67279/125000)⟩⟩, ⟨.polynomial 90,[1030, 9, 1013],⟨areaIndex (3,5,9),true,(96099/200000)⟩⟩,
    ⟨.polynomial 91,[40, 987, 1012],⟨areaIndex (3,5,8),false,(592183/1000000)⟩⟩, ⟨.polynomial 52,[1029, 1028, 22],⟨areaIndex (3,1,6),true,(169717/500000)⟩⟩,
    ⟨.polynomial 148,[41, 12, 21],⟨areaIndex (3,1,6),false,(215967/500000)⟩⟩, ⟨.polynomial 53,[1031, 30, 19],⟨areaIndex (3,1,8),true,(125211/250000)⟩⟩]

def state81 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(125211/250000)⟩, ⟨areaIndex (3,1,6),false,(215967/500000)⟩, ⟨areaIndex (3,1,6),true,(169717/500000)⟩,
    ⟨areaIndex (3,5,8),false,(592183/1000000)⟩, ⟨areaIndex (3,5,9),true,(96099/200000)⟩, ⟨areaIndex (3,5,8),true,(67279/125000)⟩,
    ⟨areaIndex (3,5,1),false,(494723/1000000)⟩, ⟨areaIndex (3,5,1),true,(199853/500000)⟩, ⟨areaIndex (3,4,8),true,(80647/250000)⟩,
    ⟨areaIndex (3,4,6),true,(425241/1000000)⟩, ⟨areaIndex (3,4,5),false,(801273/1000000)⟩, ⟨areaIndex (2,3,6),true,(144627/500000)⟩] ++ state80

theorem areaSteps81_checked : replay facts clauses state80 areaSteps81 = some state81 := by
  decide +kernel

def areaSteps82 : List Step :=
  [⟨.polynomial 92,[43, 991, 15],⟨areaIndex (3,1,8),false,(577071/1000000)⟩⟩, ⟨.polynomial 92,[1, 992, 16],⟨areaIndex (3,1,9),true,(520681/1000000)⟩⟩,
    ⟨.polynomial 134,[41, 993, 1014],⟨areaIndex (3,6,8),false,(406183/1000000)⟩⟩, ⟨.polynomial 56,[1030, 991, 25],⟨areaIndex (4,6,8),false,(459031/1000000)⟩⟩,
    ⟨.polynomial 57,[992, 1027, 19],⟨areaIndex (4,1,9),false,(232767/500000)⟩⟩, ⟨.polynomial 58,[18, 1028, 1017],⟨areaIndex (4,6,8),true,(84219/200000)⟩⟩,
    ⟨.polynomial 59,[35, 1029, 23],⟨areaIndex (4,7,8),true,(404861/1000000)⟩⟩, ⟨.polynomial 111,[35, 1025, 1021],⟨areaIndex (5,1,9),true,(61583/200000)⟩⟩,
    ⟨.polynomial 96,[1028, 1027, 24],⟨areaIndex (5,7,8),true,(411113/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[19, 12, 996, 995, 994, 993],⟨areaIndex (3,5,9),false,(13143/25000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[42, 3, 997, 996, 995, 994],⟨areaIndex (4,7,9),true,(185651/1000000)⟩⟩, ⟨.polynomial 135,[15, 1027],⟨areaIndex (4,5,9),true,(344097/1000000)⟩⟩]

def state82 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(344097/1000000)⟩, ⟨areaIndex (4,7,9),true,(185651/1000000)⟩, ⟨areaIndex (3,5,9),false,(13143/25000)⟩,
    ⟨areaIndex (5,7,8),true,(411113/1000000)⟩, ⟨areaIndex (5,1,9),true,(61583/200000)⟩, ⟨areaIndex (4,7,8),true,(404861/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(84219/200000)⟩, ⟨areaIndex (4,1,9),false,(232767/500000)⟩, ⟨areaIndex (4,6,8),false,(459031/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(406183/1000000)⟩, ⟨areaIndex (3,1,9),true,(520681/1000000)⟩, ⟨areaIndex (3,1,8),false,(577071/1000000)⟩] ++ state81

theorem areaSteps82_checked : replay facts clauses state81 areaSteps82 = some state82 := by
  decide +kernel

def areaSteps83 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[12, 1000, 999, 998, 997, 996],⟨areaIndex (1,8,9),false,(196757/1000000)⟩⟩, ⟨.polynomial 4,[22, 15, 1040],⟨areaIndex (3,4,1),true,(34307/40000)⟩⟩,
    ⟨.polynomial 69,[4, 1049, 1032],⟨areaIndex (3,6,9),false,(8493/25000)⟩⟩, ⟨.polynomial 121,[14, 1047, 35],⟨areaIndex (3,7,8),false,(259253/1000000)⟩⟩,
    ⟨.polynomial 5,[4, 1039, 1032],⟨areaIndex (4,5,8),true,(530097/1000000)⟩⟩, ⟨.polynomial 6,[1044, 11, 39],⟨areaIndex (4,1,8),true,(139087/200000)⟩⟩,
    ⟨.polynomial 72,[7, 1041, 35],⟨areaIndex (4,7,8),true,(40697/100000)⟩⟩, ⟨.polynomial 145,[30, 19, 1021, 20, 16],⟨areaIndex (2,3,1),true,(651/3125)⟩⟩,
    ⟨.polynomial 76,[1054, 20, 25, 1052, 26],⟨areaIndex (3,7,8),true,(195329/1000000)⟩⟩, ⟨.polynomial 20,[7, 1044, 1057, 3, 1015],⟨areaIndex (4,1,9),true,(16943/40000)⟩⟩,
    ⟨.polynomial 112,[1094, 8, 34, 2, 1022],⟨areaIndex (0,3,1),true,(36031/250000)⟩⟩, ⟨.polynomial 149,[0, 5, 35, 23, 1018],⟨areaIndex (0,1,8),true,(1629/6250)⟩⟩]

def state83 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(1629/6250)⟩, ⟨areaIndex (0,3,1),true,(36031/250000)⟩, ⟨areaIndex (4,1,9),true,(16943/40000)⟩,
    ⟨areaIndex (3,7,8),true,(195329/1000000)⟩, ⟨areaIndex (2,3,1),true,(651/3125)⟩, ⟨areaIndex (4,7,8),true,(40697/100000)⟩,
    ⟨areaIndex (4,1,8),true,(139087/200000)⟩, ⟨areaIndex (4,5,8),true,(530097/1000000)⟩, ⟨areaIndex (3,7,8),false,(259253/1000000)⟩,
    ⟨areaIndex (3,6,9),false,(8493/25000)⟩, ⟨areaIndex (3,4,1),true,(34307/40000)⟩, ⟨areaIndex (1,8,9),false,(196757/1000000)⟩] ++ state82

theorem areaSteps83_checked : replay facts clauses state82 areaSteps83 = some state83 := by
  decide +kernel

def areaSteps84 : List Step :=
  [⟨.polynomial 147,[26, 1036, 43, 1038, 9],⟨areaIndex (1,6,8),true,(94673/500000)⟩⟩, ⟨.polynomial 131,[1059, 45, 1057, 16, 9],⟨areaIndex (5,1,7),true,(228123/1000000)⟩⟩,
    ⟨.polynomial 33,[2, 7, 1085, 8, 1032],⟨areaIndex (1,7,8),true,(235363/1000000)⟩⟩, ⟨.polynomial 82,[35, 2, 27, 21, 1015],⟨areaIndex (3,6,8),true,(370867/1000000)⟩⟩,
    ⟨.polynomial 150,[36, 1040, 0, 1051, 24],⟨areaIndex (3,8,9),true,(70247/500000)⟩⟩, ⟨.polynomial 151,[29, 1041, 0, 4, 16],⟨areaIndex (3,6,8),true,(371933/1000000)⟩⟩,
    ⟨.polynomial 107,[28, 1042, 1, 1044, 17],⟨areaIndex (3,6,9),true,(312513/1000000)⟩⟩, ⟨.polynomial 107,[29, 1043, 2, 1045, 16],⟨areaIndex (1,8,9),true,(180999/1000000)⟩⟩,
    ⟨.polynomial 107,[17, 19, 3, 1046, 1044],⟨areaIndex (3,1,9),false,(578241/1000000)⟩⟩, ⟨.polynomial 152,[11, 1049, 1056, 25, 20],⟨areaIndex (4,5,9),true,(345749/1000000)⟩⟩,
    ⟨.polynomial 117,[1029, 41, 1024],⟨areaIndex (3,4,5),false,(197851/250000)⟩⟩, ⟨.polynomial 89,[1069, 1067, 9],⟨areaIndex (3,5,1),true,(414123/1000000)⟩⟩]

def state84 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(414123/1000000)⟩, ⟨areaIndex (3,4,5),false,(197851/250000)⟩, ⟨areaIndex (4,5,9),true,(345749/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(578241/1000000)⟩, ⟨areaIndex (1,8,9),true,(180999/1000000)⟩, ⟨areaIndex (3,6,9),true,(312513/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(371933/1000000)⟩, ⟨areaIndex (3,8,9),true,(70247/500000)⟩, ⟨areaIndex (3,6,8),true,(370867/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(235363/1000000)⟩, ⟨areaIndex (5,1,7),true,(228123/1000000)⟩, ⟨areaIndex (1,6,8),true,(94673/500000)⟩] ++ state83

theorem areaSteps84_checked : replay facts clauses state83 areaSteps84 = some state84 := by
  decide +kernel

def areaSteps85 : List Step :=
  [⟨.polynomial 133,[0, 40, 3],⟨areaIndex (5,1,9),true,(316377/1000000)⟩⟩, ⟨.polynomial 51,[1072, 7, 1056],⟨areaIndex (3,5,8),true,(557933/1000000)⟩⟩,
    ⟨.polynomial 90,[1073, 7, 1056],⟨areaIndex (3,5,9),true,(498513/1000000)⟩⟩, ⟨.polynomial 53,[1071, 18, 12],⟨areaIndex (3,1,8),true,(130923/250000)⟩⟩,
    ⟨.polynomial 92,[7, 1031, 8],⟨areaIndex (3,1,8),false,(276121/500000)⟩⟩, ⟨.polynomial 93,[1031, 24, 1029],⟨areaIndex (5,1,8),false,(21449/50000)⟩⟩,
    ⟨.polynomial 94,[8, 37, 5],⟨areaIndex (4,5,1),true,(12287/62500)⟩⟩, ⟨.polynomial 135,[4, 1059],⟨areaIndex (4,5,9),true,(354907/1000000)⟩⟩,
    ⟨.polynomial 121,[3, 1076, 17],⟨areaIndex (3,7,8),false,(223879/1000000)⟩⟩, ⟨.polynomial 5,[1, 1068, 1061],⟨areaIndex (4,5,8),true,(540907/1000000)⟩⟩,
    ⟨.polynomial 76,[1080, 6, 8, 1078, 1],⟨areaIndex (3,5,1),true,(44931/100000)⟩⟩, ⟨.polynomial 153,[0, 18, 8, 7, 14],⟨areaIndex (3,5,8),true,(560653/1000000)⟩⟩]

def state85 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(560653/1000000)⟩, ⟨areaIndex (3,5,1),true,(44931/100000)⟩, ⟨areaIndex (4,5,8),true,(540907/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(223879/1000000)⟩, ⟨areaIndex (4,5,9),true,(354907/1000000)⟩, ⟨areaIndex (4,5,1),true,(12287/62500)⟩,
    ⟨areaIndex (5,1,8),false,(21449/50000)⟩, ⟨areaIndex (3,1,8),false,(276121/500000)⟩, ⟨areaIndex (3,1,8),true,(130923/250000)⟩,
    ⟨areaIndex (3,5,9),true,(498513/1000000)⟩, ⟨areaIndex (3,5,8),true,(557933/1000000)⟩, ⟨areaIndex (5,1,9),true,(316377/1000000)⟩] ++ state84

theorem areaSteps85_checked : replay facts clauses state84 areaSteps85 = some state85 := by
  decide +kernel

def areaSteps86 : List Step :=
  [⟨.polynomial 154,[1, 2, 0, 5, 6],⟨areaIndex (3,4,5),true,(205869/250000)⟩⟩]

def state86 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(205869/250000)⟩] ++ state85

theorem areaSteps86_checked : replay facts clauses state85 areaSteps86 = some state86 := by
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
  have hb83 := replay_sound hs hx hrel hb82 areaSteps83_checked
  have hb84 := replay_sound hs hx hrel hb83 areaSteps84_checked
  have hb85 := replay_sound hs hx hrel hb84 areaSteps85_checked
  have hb86 := replay_sound hs hx hrel hb85 areaSteps86_checked
  exact false_of_endpoints (l := 0) (u := 14)
    (index := areaIndex (3,4,5)) (low := (205869/250000)) (high := (197851/250000)) hb86
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmmppmpmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
