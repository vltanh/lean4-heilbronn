module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmppmp

/-! Scalar-area row `rppmppmp` of the six-contact IIRR proof. -/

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


namespace rppmppmp

def seeds : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,9),false,(156203803/215875000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (2,1,9),false,(7317405427/8635000000)⟩,
    ⟨areaIndex (2,3,9),false,(2382046433/8635000000)⟩, ⟨areaIndex (0,3,9),false,(3165732607/6130850000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(347/500)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,9) false ((156203803/215875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (2,1,9) false ((7317405427/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (2,3,9) true ((2382046433/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC054 p),
    cap_seed hs (0,3,9) true ((3165732607/6130850000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC053 p),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (4,1,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (5,1,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨3,2,1,8,9⟩)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨8,3,5,1,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨9,3,4,5,1⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨9,3,5,1,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[1, 10, 8],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 1,[1, 10, 9],⟨areaIndex (5,1,9),false,(202423/500000)⟩⟩,
    ⟨.polynomial 2,[27, 16, 26, 24, 9],⟨areaIndex (2,3,1),true,(141743/1000000)⟩⟩, ⟨.polynomial 3,[0, 16, 26, 17, 7],⟨areaIndex (2,3,9),true,(48569/500000)⟩⟩,
    ⟨.polynomial 4,[25, 12, 24, 13, 4],⟨areaIndex (2,8,9),true,(153151/1000000)⟩⟩, ⟨.polynomial 5,[23, 13, 20, 15, 7],⟨areaIndex (4,1,8),true,(2919/5000)⟩⟩,
    ⟨.polynomial 5,[8, 7, 24, 14, 21],⟨areaIndex (4,8,9),false,(63203/500000)⟩⟩, ⟨.polynomial 6,[23, 15, 22, 16, 7],⟨areaIndex (3,8,9),true,(153151/1000000)⟩⟩,
    ⟨.polynomial 6,[10, 8, 23, 17, 24],⟨areaIndex (1,8,9),false,(19383/200000)⟩⟩, ⟨.polynomial 7,[21, 17, 3, 18, 9],⟨areaIndex (4,8,9),true,(106529/1000000)⟩⟩,
    ⟨.polynomial 8,[6, 0, 5, 27, 12],⟨areaIndex (2,4,9),true,(158651/1000000)⟩⟩, ⟨.polynomial 9,[7, 19, 30, 3, 14],⟨areaIndex (2,8,9),true,(79687/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(79687/500000)⟩, ⟨areaIndex (2,4,9),true,(158651/1000000)⟩, ⟨areaIndex (4,8,9),true,(106529/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(19383/200000)⟩, ⟨areaIndex (3,8,9),true,(153151/1000000)⟩, ⟨areaIndex (4,8,9),false,(63203/500000)⟩,
    ⟨areaIndex (4,1,8),true,(2919/5000)⟩, ⟨areaIndex (2,8,9),true,(153151/1000000)⟩, ⟨areaIndex (2,3,9),true,(48569/500000)⟩,
    ⟨areaIndex (2,3,1),true,(141743/1000000)⟩, ⟨areaIndex (5,1,9),false,(202423/500000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[18, 3, 17, 14, 26],⟨areaIndex (2,8,9),false,(227787/1000000)⟩⟩, ⟨.polynomial 11,[2, 22, 1, 24, 6],⟨areaIndex (2,5,9),true,(116989/500000)⟩⟩,
    ⟨.polynomial 12,[0, 22, 33, 23, 1],⟨areaIndex (5,1,9),true,(378871/1000000)⟩⟩, ⟨.polynomial 13,[32, 0, 29, 26, 14],⟨areaIndex (3,5,9),true,(45571/250000)⟩⟩,
    ⟨.polynomial 14,[0, 24, 30, 25, 14],⟨areaIndex (3,8,9),true,(201297/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(201297/1000000)⟩, ⟨areaIndex (3,5,9),true,(45571/250000)⟩, ⟨areaIndex (5,1,9),true,(378871/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(116989/500000)⟩, ⟨areaIndex (2,8,9),false,(227787/1000000)⟩] ++ state0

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
  exact false_of_endpoints (l := 0) (u := 19)
    (index := areaIndex (3,8,9)) (low := (201297/1000000)) (high := (31/200)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
