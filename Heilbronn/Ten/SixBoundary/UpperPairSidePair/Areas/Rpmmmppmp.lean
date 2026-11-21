module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rpmmmppmp

/-! Scalar-area row `rpmmmppmp` of the six-contact IIRR proof. -/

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


namespace rpmmmppmp

def seeds : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (4,1,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.plucker ⟨4,5,1,8,9⟩)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.quad (4,5,9,8) [6] true)

def clause3 : Clause := [(rel3.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] true (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[2, 6, 4],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 1,[9, 8, 4, 2, 0],⟨areaIndex (4,5,8),true,(9057/31250)⟩⟩,
    ⟨.polynomial 2,[3, 2, 9, 7, 6],⟨areaIndex (4,5,8),false,(36343/125000)⟩⟩, ⟨.polynomial 2,[4, 3, 1, 7, 10],⟨areaIndex (5,8,9),false,(23281/250000)⟩⟩,
    ⟨.polynomial 3,[0],⟨areaIndex (4,5,8),true,(88969/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(88969/250000)⟩, ⟨areaIndex (5,8,9),false,(23281/250000)⟩, ⟨areaIndex (4,5,8),false,(36343/125000)⟩,
    ⟨areaIndex (4,5,8),true,(9057/31250)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (4,5,8)) (low := (88969/250000)) (high := (36343/125000)) hb0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpmmmppmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
