module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmppmpp

/-! Scalar-area row `rppppmppmpp` of the six-contact IIRR proof. -/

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


namespace rppppmppmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,9),false,(156203803/215875000)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (2,1,9),false,(7317405427/8635000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,9),false,(3165732607/6130850000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,9),false,(654699218697/1226170000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,1,9),true,(347/500)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,9) false ((156203803/215875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,9) false ((7317405427/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC061 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,9) true ((3165732607/6130850000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC053 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,9) true ((654699218697/1226170000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC065 p),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨1,0,2,3,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨1,0,3,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨1,0,4,5,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨1,3,4,8,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨1,3,5,8,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.affine (3,4,1,8))

def clause16 : Clause := [(rel16.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[36, 29, 35, 34, 13],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 1,[37, 29, 36, 34, 15],⟨areaIndex (0,3,1),true,(137077/1000000)⟩⟩,
    ⟨.polynomial 2,[38, 23, 0, 28, 14],⟨areaIndex (2,3,1),true,(74841/500000)⟩⟩, ⟨.polynomial 3,[35, 22, 34, 23, 14],⟨areaIndex (4,1,8),true,(145029/500000)⟩⟩,
    ⟨.polynomial 4,[29, 22, 27, 0, 8],⟨areaIndex (4,1,9),true,(268379/1000000)⟩⟩, ⟨.polynomial 5,[40, 26, 33, 2, 11],⟨areaIndex (0,3,1),true,(198747/1000000)⟩⟩,
    ⟨.polynomial 6,[0, 1, 38, 27, 14],⟨areaIndex (3,4,1),true,(182523/250000)⟩⟩, ⟨.polynomial 7,[1, 24, 37, 28, 15],⟨areaIndex (3,5,1),true,(28947/100000)⟩⟩,
    ⟨.polynomial 8,[38, 3, 36, 28, 18],⟨areaIndex (5,1,9),true,(85171/500000)⟩⟩, ⟨.polynomial 9,[2, 24, 31, 4, 11],⟨areaIndex (4,1,8),true,(175621/500000)⟩⟩,
    ⟨.polynomial 10,[2, 25, 32, 1, 12],⟨areaIndex (5,1,8),true,(100291/500000)⟩⟩, ⟨.polynomial 11,[10, 33, 40, 38, 18],⟨areaIndex (0,3,8),true,(175041/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(175041/1000000)⟩, ⟨areaIndex (5,1,8),true,(100291/500000)⟩, ⟨areaIndex (4,1,8),true,(175621/500000)⟩,
    ⟨areaIndex (5,1,9),true,(85171/500000)⟩, ⟨areaIndex (3,5,1),true,(28947/100000)⟩, ⟨areaIndex (3,4,1),true,(182523/250000)⟩,
    ⟨areaIndex (0,3,1),true,(198747/1000000)⟩, ⟨areaIndex (4,1,9),true,(268379/1000000)⟩, ⟨areaIndex (4,1,8),true,(145029/500000)⟩,
    ⟨areaIndex (2,3,1),true,(74841/500000)⟩, ⟨areaIndex (0,3,1),true,(137077/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[0, 2, 41, 36, 15],⟨areaIndex (0,4,8),true,(31883/100000)⟩⟩, ⟨.polynomial 13,[0, 28, 42, 31, 13],⟨areaIndex (0,8,9),true,(64219/500000)⟩⟩,
    ⟨.polynomial 14,[43, 30, 0, 3, 23],⟨areaIndex (1,8,9),true,(110333/1000000)⟩⟩, ⟨.polynomial 15,[39, 0, 37, 33, 16],⟨areaIndex (4,1,8),true,(614999/1000000)⟩⟩,
    ⟨.polynomial 16,[20, 38, 0],⟨areaIndex (3,4,1),true,(967999/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(967999/1000000)⟩, ⟨areaIndex (4,1,8),true,(614999/1000000)⟩, ⟨areaIndex (1,8,9),true,(110333/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(64219/500000)⟩, ⟨areaIndex (0,4,8),true,(31883/100000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  exact false_of_endpoints (l := 0) (u := 22)
    (index := areaIndex (3,4,1)) (low := (967999/1000000)) (high := (241351/250000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmppmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
