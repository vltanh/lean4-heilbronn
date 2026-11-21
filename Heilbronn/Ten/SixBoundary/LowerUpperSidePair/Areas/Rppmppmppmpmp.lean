module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmppmpmp

/-! Scalar-area row `rppmppmppmpmp` of the six-contact BIRR proof. -/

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

namespace rppmppmppmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC061 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC059 p),
    cost_seed p.originalDomain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨0,4,6,8,9⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[3, 10, 4],⟨areaIndex (0,5,6),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[9, 2, 1],⟨areaIndex (0,4,9),true,(56759/250000)⟩⟩,
    ⟨.polynomial 2,[4, 1, 11, 8, 9],⟨areaIndex (0,4,6),false,(254321/1000000)⟩⟩, ⟨.polynomial 3,[11, 8, 1, 9, 4],⟨areaIndex (0,4,6),true,(274571/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(274571/1000000)⟩, ⟨areaIndex (0,4,6),false,(254321/1000000)⟩, ⟨areaIndex (0,4,9),true,(56759/250000)⟩,
    ⟨areaIndex (0,5,6),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,4,6)) (low := (274571/1000000)) (high := (254321/1000000)) hb0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmppmpmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
