module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((25467/200000),(124573/200000)), ((10657/100000),(201211/500000)), ((56779/125000),(836853/1000000)), ((121331/200000),(907/1000)), ((10657/100000),(781387/1000000)), ((303299/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421909/1000000),(104603/125000)), ((35419/200000),(159151/250000)), ((19957/100000),(122897/200000)), ((315947/1000000),(401129/500000)), ((818519/1000000),(1)), ((67413/200000),(368299/500000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55022148921/62500000000)⟩, ⟨areaIndex (2,5,7),false,(20992434629/31250000000)⟩, ⟨areaIndex (2,3,5),false,(119719553/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(48596462443/50000000000)⟩, ⟨areaIndex (1,4,9),false,(89343/100000)⟩, ⟨areaIndex (1,4,7),false,(365127/500000)⟩,
   ⟨areaIndex (1,3,5),false,(99008899/100000000)⟩, ⟨areaIndex (1,2,5),false,(730283/1000000)⟩, ⟨areaIndex (1,2,4),false,(730283/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(662366681/1000000000)⟩, ⟨areaIndex (0,3,5),false,(174533/200000)⟩, ⟨areaIndex (0,3,4),false,(2053959669/2500000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(172128845431/200000000000)⟩, ⟨areaIndex (0,1,3),false,(73720717497/100000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60660407449/100000000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(134788079/390625000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(10657/100000)⟩, ⟨areaIndex (0,1,3),true,(446040331/2500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55022148921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (20992434629/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119719553/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48596462443/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (365127/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (99008899/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730283/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (730283/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662366681/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (174533/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (2053959669/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (172128845431/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (73720717497/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60660407449/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (134788079/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10657/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (446040331/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 1 2 3 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,5,7) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,5,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,4,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 8 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 26],⟨areaIndex (3,5,7),false,(585757/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 39, 57, 42, 15],⟨areaIndex (1,2,5),true,(2793/25000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 28, 54, 34, 4],⟨areaIndex (0,2,7),true,(109547/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 27, 33, 29, 5],⟨areaIndex (2,7,9),true,(1181/12500)⟩⟩,
   .regular ⟨.polynomial 4,[42, 36, 41, 37, 13],⟨areaIndex (3,5,7),true,(45653/250000)⟩⟩, .regular ⟨.polynomial 5,[43, 23, 42, 24, 4],⟨areaIndex (1,3,9),true,(4443/40000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 21, 31, 1, 7],⟨areaIndex (3,5,8),true,(1517/12500)⟩⟩, .regular ⟨.polynomial 7,[48, 52, 40, 61, 5, 57, 13],⟨areaIndex (0,2,8),true,(1592/15625)⟩⟩,
   .regular ⟨.polynomial 8,[54, 38, 51, 41, 52, 40, 21],⟨areaIndex (5,7,9),true,(135289/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 54, 2],⟨areaIndex (0,3,5),true,(1921/6250)⟩⟩,
   .regular ⟨.polynomial 10,[10, 6, 1],⟨areaIndex (2,5,7),false,(325293/500000)⟩⟩, .support 11 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [57, 0] ⟨areaIndex (0,2,5),true,(101567/1000000)⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(101567/1000000)⟩, ⟨areaIndex (2,5,7),false,(325293/500000)⟩, ⟨areaIndex (0,3,5),true,(1921/6250)⟩,
   ⟨areaIndex (5,7,9),true,(135289/1000000)⟩, ⟨areaIndex (0,2,8),true,(1592/15625)⟩, ⟨areaIndex (3,5,8),true,(1517/12500)⟩,
   ⟨areaIndex (1,3,9),true,(4443/40000)⟩, ⟨areaIndex (3,5,7),true,(45653/250000)⟩, ⟨areaIndex (2,7,9),true,(1181/12500)⟩,
   ⟨areaIndex (0,2,7),true,(109547/1000000)⟩, ⟨areaIndex (1,2,5),true,(2793/25000)⟩, ⟨areaIndex (3,5,7),false,(585757/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[43],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[27, 11, 58, 12, 66, 49, 35],⟨areaIndex (3,4,7),true,(71623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[28, 12, 59, 13, 6, 49, 35],⟨areaIndex (3,5,7),true,(1267/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[29, 13, 60, 14, 67, 48, 34],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[29, 39, 65, 68, 77, 59, 58],⟨areaIndex (1,2,8),true,(33777/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[30, 40, 66, 69, 74, 56, 55],⟨areaIndex (1,7,8),true,(57027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[30, 13, 65, 70, 63, 38, 11],⟨areaIndex (7,8,9),true,(48753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[30, 53, 58, 60, 75, 13, 71],⟨areaIndex (0,7,8),true,(94247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[30, 49, 57, 3, 16, 52, 42],⟨areaIndex (3,8,9),true,(95301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[28, 39, 3, 58, 79, 71, 69],⟨areaIndex (0,5,8),true,(116687/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116687/1000000)⟩, ⟨areaIndex (3,8,9),true,(95301/1000000)⟩, ⟨areaIndex (0,7,8),true,(94247/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(48753/500000)⟩, ⟨areaIndex (1,7,8),true,(57027/500000)⟩, ⟨areaIndex (1,2,8),true,(33777/250000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(1267/6250)⟩, ⟨areaIndex (3,4,7),true,(71623/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 7, 50, 56, 83, 82, 80],⟨areaIndex (0,1,7),true,(59637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[11, 8, 51, 57, 78, 13],⟨areaIndex (0,2,7),true,(29139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 9, 52, 58, 67, 13],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 10, 53, 59, 13],⟨areaIndex (2,5,7),false,(7641/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 11, 54, 60, 14],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 22, 54, 60, 88, 87, 85],⟨areaIndex (0,1,8),true,(50879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 45, 53, 55, 64, 52, 14],⟨areaIndex (3,4,8),true,(64471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 46, 54, 56, 64, 14],⟨areaIndex (3,5,8),true,(68213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 47, 55, 57, 56, 23],⟨areaIndex (5,8,9),true,(126167/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 48],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 13],⟨areaIndex (2,5,9),true,(174339/250000)⟩⟩, .regular ⟨.polynomial 17,[85, 82, 4],⟨areaIndex (0,3,4),true,(157471/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(157471/500000)⟩, ⟨areaIndex (2,5,9),true,(174339/250000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (5,8,9),true,(126167/1000000)⟩, ⟨areaIndex (3,5,8),true,(68213/500000)⟩, ⟨areaIndex (3,4,8),true,(64471/500000)⟩,
   ⟨areaIndex (0,1,8),true,(50879/500000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,5,7),false,(7641/12500)⟩,
   ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,2,7),true,(29139/250000)⟩, ⟨areaIndex (0,1,7),true,(59637/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[86, 12, 4],⟨areaIndex (0,3,5),true,(346113/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 15, 52],⟨areaIndex (0,5,7),true,(151967/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 80, 5],⟨areaIndex (0,5,9),true,(167927/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 76, 71],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 20, 56],⟨areaIndex (1,4,7),true,(150027/500000)⟩⟩, .regular ⟨.polynomial 23,[73, 69, 25],⟨areaIndex (2,3,4),true,(164623/500000)⟩⟩,
   .regular ⟨.polynomial 24,[74, 65, 24],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[3, 69, 30, 75, 29],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[76, 9, 74, 70, 30],⟨areaIndex (2,7,9),true,(100111/1000000)⟩⟩, .regular ⟨.polynomial 5,[83, 63, 82, 64, 16],⟨areaIndex (1,3,9),true,(121613/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 66, 76, 68, 31],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩, .regular ⟨.polynomial 27,[103, 13, 10, 34, 53],⟨areaIndex (0,2,5),true,(164953/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(164953/1000000)⟩, ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,3,9),true,(121613/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(100111/1000000)⟩, ⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩,
   ⟨areaIndex (2,3,4),true,(164623/500000)⟩, ⟨areaIndex (1,4,7),true,(150027/500000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(167927/500000)⟩, ⟨areaIndex (0,5,7),true,(151967/500000)⟩, ⟨areaIndex (0,3,5),true,(346113/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[35, 16, 86, 73, 34],⟨areaIndex (1,5,8),true,(26041/250000)⟩⟩, .regular ⟨.polynomial 6,[15, 64, 74, 32, 21],⟨areaIndex (3,5,8),true,(140043/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 26, 16, 20, 37, 100, 56],⟨areaIndex (0,2,8),true,(16923/125000)⟩⟩, .regular ⟨.polynomial 29,[4, 0, 16, 101, 81, 27, 37],⟨areaIndex (0,8,9),true,(49539/500000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 82, 95, 18, 13, 84, 65],⟨areaIndex (5,7,9),true,(18337/125000)⟩⟩, .regular ⟨.polynomial 9,[103, 29, 3],⟨areaIndex (0,3,5),true,(34973/100000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 91, 86],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩, .regular ⟨.polynomial 12,[0],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[68, 11, 99, 30, 113, 64, 60],⟨areaIndex (1,4,7),false,(181829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[69, 12, 100, 31, 113, 64, 60],⟨areaIndex (1,5,7),false,(785929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[70, 13, 101, 32, 22, 16, 78],⟨areaIndex (3,4,7),true,(156673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[71, 14, 102, 33, 5, 25, 12],⟨areaIndex (3,5,7),true,(111057/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(111057/500000)⟩, ⟨areaIndex (3,4,7),true,(156673/1000000)⟩, ⟨areaIndex (1,5,7),false,(785929/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(181829/250000)⟩, ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(34973/100000)⟩, ⟨areaIndex (5,7,9),true,(18337/125000)⟩, ⟨areaIndex (0,8,9),true,(49539/500000)⟩,
   ⟨areaIndex (0,2,8),true,(16923/125000)⟩, ⟨areaIndex (3,5,8),true,(140043/1000000)⟩, ⟨areaIndex (1,5,8),true,(26041/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[72, 15, 103, 34, 110, 17, 37],⟨areaIndex (3,7,8),true,(121651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[72, 30, 108, 111, 36, 98, 20],⟨areaIndex (1,7,8),true,(120561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[72, 12, 38, 112, 105, 80, 9],⟨areaIndex (7,8,9),true,(49361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[72, 95, 100, 19, 33, 12, 113],⟨areaIndex (0,7,8),true,(5009/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 80, 2, 99, 120, 112, 26],⟨areaIndex (0,5,8),true,(119971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 80, 3, 16, 19, 18, 83],⟨areaIndex (3,8,9),true,(49081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[52, 6, 92, 98, 119, 18],⟨areaIndex (0,2,7),true,(24611/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[53, 7, 93, 99, 12, 11],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[54, 8, 94, 100, 54],⟨areaIndex (2,5,7),false,(295943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 84, 92, 94, 27, 91, 10],⟨areaIndex (3,4,8),true,(35031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 85, 93, 95, 36, 10],⟨areaIndex (3,5,8),true,(147679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 86, 94, 96, 36, 18],⟨areaIndex (5,8,9),true,(132621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(132621/1000000)⟩, ⟨areaIndex (3,5,8),true,(147679/1000000)⟩, ⟨areaIndex (3,4,8),true,(35031/250000)⟩,
   ⟨areaIndex (2,5,7),false,(295943/500000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (0,2,7),true,(24611/200000)⟩,
   ⟨areaIndex (3,8,9),true,(49081/500000)⟩, ⟨areaIndex (0,5,8),true,(119971/1000000)⟩, ⟨areaIndex (0,7,8),true,(5009/50000)⟩,
   ⟨areaIndex (7,8,9),true,(49361/500000)⟩, ⟨areaIndex (1,7,8),true,(120561/1000000)⟩, ⟨areaIndex (3,7,8),true,(121651/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[11, 87],⟨areaIndex (2,3,5),true,(721501/1000000)⟩⟩, .regular ⟨.polynomial 16,[88, 10],⟨areaIndex (2,5,9),true,(174643/250000)⟩⟩,
   .regular ⟨.polynomial 17,[124, 121, 4],⟨areaIndex (0,3,4),true,(81531/250000)⟩⟩, .regular ⟨.polynomial 18,[125, 10, 4],⟨areaIndex (0,3,5),true,(7213/20000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 12, 91],⟨areaIndex (0,5,7),true,(313151/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 25, 5],⟨areaIndex (0,5,9),true,(35167/100000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 115, 110],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩, .regular ⟨.polynomial 23,[111, 107, 20],⟨areaIndex (2,3,4),true,(342673/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[112, 103, 19],⟨areaIndex (2,3,8),true,(307651/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 107, 25, 113, 67],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩,
   .regular ⟨.polynomial 3,[114, 8, 112, 108, 68],⟨areaIndex (2,7,9),true,(25059/250000)⟩⟩, .regular ⟨.polynomial 5,[121, 101, 120, 36, 54],⟨areaIndex (1,3,9),true,(61813/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(61813/500000)⟩, ⟨areaIndex (2,7,9),true,(25059/250000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩,
   ⟨areaIndex (2,3,8),true,(307651/1000000)⟩, ⟨areaIndex (2,3,4),true,(342673/1000000)⟩, ⟨areaIndex (1,2,3),true,(155961/500000)⟩,
   ⟨areaIndex (0,5,9),true,(35167/100000)⟩, ⟨areaIndex (0,5,7),true,(313151/1000000)⟩, ⟨areaIndex (0,3,5),true,(7213/20000)⟩,
   ⟨areaIndex (0,3,4),true,(81531/250000)⟩, ⟨areaIndex (2,5,9),true,(174643/250000)⟩, ⟨areaIndex (2,3,5),true,(721501/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[11, 104, 114, 106, 69],⟨areaIndex (3,5,9),true,(5253/50000)⟩⟩, .regular ⟨.polynomial 27,[141, 12, 9, 29, 91],⟨areaIndex (0,2,5),true,(89803/500000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 15, 124, 111, 72],⟨areaIndex (1,5,8),true,(28047/250000)⟩⟩, .regular ⟨.polynomial 6,[14, 102, 112, 27, 18],⟨areaIndex (3,5,8),true,(29653/200000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 23, 15, 58, 32, 138, 94],⟨areaIndex (0,2,8),true,(35197/250000)⟩⟩, .regular ⟨.polynomial 8,[12, 119, 132, 16, 11, 121, 102],⟨areaIndex (5,7,9),true,(149803/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[140, 16, 24, 4, 139, 115, 76],⟨areaIndex (0,8,9),true,(50301/500000)⟩⟩, .regular ⟨.polynomial 9,[141, 26, 3],⟨areaIndex (0,3,5),true,(90309/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 129, 124],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩, .regular ⟨.polynomial 32,[6, 31, 108],⟨areaIndex (1,5,7),true,(325749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[107, 12, 138, 28, 152, 103, 99],⟨areaIndex (1,4,7),false,(22723/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(22723/31250)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (1,5,7),true,(325749/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (0,3,5),true,(90309/250000)⟩, ⟨areaIndex (0,8,9),true,(50301/500000)⟩,
   ⟨areaIndex (5,7,9),true,(149803/1000000)⟩, ⟨areaIndex (0,2,8),true,(35197/250000)⟩, ⟨areaIndex (3,5,8),true,(29653/200000)⟩,
   ⟨areaIndex (1,5,8),true,(28047/250000)⟩, ⟨areaIndex (0,2,5),true,(89803/500000)⟩, ⟨areaIndex (3,5,9),true,(5253/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[108, 13, 139, 29, 152, 103, 99],⟨areaIndex (1,5,7),false,(392869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[109, 14, 140, 30, 22, 17, 117],⟨areaIndex (3,4,7),true,(2502/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[110, 15, 141, 31, 6, 25, 13],⟨areaIndex (3,5,7),true,(112333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[111, 16, 142, 32, 149, 18, 33],⟨areaIndex (3,7,8),true,(122679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 12, 35, 150, 75, 137, 6],⟨areaIndex (1,7,8),true,(30567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[111, 13, 36, 151, 144, 119, 11],⟨areaIndex (7,8,9),true,(99053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[111, 134, 139, 20, 72, 13, 152],⟨areaIndex (0,7,8),true,(100939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 119, 2, 138, 159, 151, 26],⟨areaIndex (0,5,8),true,(121157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 119, 3, 17, 20, 19, 122],⟨areaIndex (3,8,9),true,(98501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[91, 6, 131, 137, 158, 19],⟨areaIndex (0,2,7),true,(62279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[92, 7, 132, 138, 13, 11],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[93, 8, 133, 139, 93],⟨areaIndex (2,5,7),false,(294667/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(294667/500000)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (0,2,7),true,(62279/500000)⟩,
   ⟨areaIndex (3,8,9),true,(98501/1000000)⟩, ⟨areaIndex (0,5,8),true,(121157/1000000)⟩, ⟨areaIndex (0,7,8),true,(100939/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99053/1000000)⟩, ⟨areaIndex (1,7,8),true,(30567/250000)⟩, ⟨areaIndex (3,7,8),true,(122679/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(112333/500000)⟩, ⟨areaIndex (3,4,7),true,(2502/15625)⟩, ⟨areaIndex (1,5,7),false,(392869/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 123, 131, 133, 28, 130, 10],⟨areaIndex (3,4,8),true,(8937/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 124, 132, 134, 36, 10],⟨areaIndex (3,5,8),true,(14931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 125, 133, 135, 36, 20],⟨areaIndex (5,8,9),true,(66939/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 126],⟨areaIndex (2,3,5),true,(722529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[127, 10],⟨areaIndex (2,5,9),true,(698903/1000000)⟩⟩, .regular ⟨.polynomial 17,[163, 160, 4],⟨areaIndex (0,3,4),true,(10281/31250)⟩⟩,
   .regular ⟨.polynomial 18,[164, 10, 4],⟨areaIndex (0,3,5),true,(363467/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 12, 130],⟨areaIndex (0,5,7),true,(39387/125000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 25, 5],⟨areaIndex (0,5,9),true,(355637/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 154, 149],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 146, 20],⟨areaIndex (2,3,4),true,(21633/62500)⟩⟩, .regular ⟨.polynomial 24,[151, 142, 19],⟨areaIndex (2,3,8),true,(308679/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(308679/1000000)⟩, ⟨areaIndex (2,3,4),true,(21633/62500)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(355637/1000000)⟩, ⟨areaIndex (0,5,7),true,(39387/125000)⟩, ⟨areaIndex (0,3,5),true,(363467/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10281/31250)⟩, ⟨areaIndex (2,5,9),true,(698903/1000000)⟩, ⟨areaIndex (2,3,5),true,(722529/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(66939/500000)⟩, ⟨areaIndex (3,5,8),true,(14931/100000)⟩, ⟨areaIndex (3,4,8),true,(8937/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[2, 146, 25, 152, 106],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 3,[153, 8, 151, 147, 107],⟨areaIndex (2,7,9),true,(10027/100000)⟩⟩,
   .regular ⟨.polynomial 5,[160, 140, 159, 37, 93],⟨areaIndex (1,3,9),true,(123709/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 143, 153, 145, 108],⟨areaIndex (3,5,9),true,(105193/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[180, 12, 9, 29, 130],⟨areaIndex (0,2,5),true,(182929/1000000)⟩⟩, .regular ⟨.polynomial 28,[30, 15, 163, 150, 111],⟨areaIndex (1,5,8),true,(22759/200000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 141, 151, 27, 18],⟨areaIndex (3,5,8),true,(4671/31250)⟩⟩, .regular ⟨.polynomial 7,[9, 23, 15, 97, 32, 177, 133],⟨areaIndex (0,2,8),true,(142191/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 158, 171, 16, 11, 160, 141],⟨areaIndex (5,7,9),true,(150553/1000000)⟩⟩, .regular ⟨.polynomial 33,[147, 4, 172, 17, 178, 155, 129],⟨areaIndex (0,3,7),true,(1001/8000)⟩⟩,
   .regular ⟨.polynomial 31,[180, 17, 25, 5, 179, 155, 116],⟨areaIndex (0,8,9),true,(12633/125000)⟩⟩, .regular ⟨.polynomial 9,[181, 27, 4],⟨areaIndex (0,3,5),true,(363629/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(363629/1000000)⟩, ⟨areaIndex (0,8,9),true,(12633/125000)⟩, ⟨areaIndex (0,3,7),true,(1001/8000)⟩,
   ⟨areaIndex (5,7,9),true,(150553/1000000)⟩, ⟨areaIndex (0,2,8),true,(142191/1000000)⟩, ⟨areaIndex (3,5,8),true,(4671/31250)⟩,
   ⟨areaIndex (1,5,8),true,(22759/200000)⟩, ⟨areaIndex (0,2,5),true,(182929/1000000)⟩, ⟨areaIndex (3,5,9),true,(105193/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(123709/1000000)⟩, ⟨areaIndex (2,7,9),true,(10027/100000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[11, 169, 164],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 32, 148],⟨areaIndex (1,5,7),true,(329063/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (3,4,5),false,(277471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[148, 14, 179, 30, 193, 144, 140],⟨areaIndex (1,4,7),false,(727087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[149, 15, 180, 31, 193, 144, 140],⟨areaIndex (1,5,7),false,(157137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[150, 16, 181, 32, 24, 19, 158],⟨areaIndex (3,4,7),true,(161017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[151, 17, 182, 33, 7, 27, 15],⟨areaIndex (3,5,7),true,(112629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[152, 18, 183, 34, 190, 20, 35],⟨areaIndex (3,7,8),true,(122889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[151, 14, 37, 191, 116, 178, 7],⟨areaIndex (1,7,8),true,(122657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[152, 15, 38, 192, 185, 160, 13],⟨areaIndex (7,8,9),true,(99133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[152, 175, 180, 22, 113, 15, 193],⟨areaIndex (0,7,8),true,(6321/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6321/62500)⟩, ⟨areaIndex (7,8,9),true,(99133/1000000)⟩, ⟨areaIndex (1,7,8),true,(122657/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122889/1000000)⟩, ⟨areaIndex (3,5,7),true,(112629/500000)⟩, ⟨areaIndex (3,4,7),true,(161017/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(157137/200000)⟩, ⟨areaIndex (1,4,7),false,(727087/1000000)⟩, ⟨areaIndex (3,4,5),false,(277471/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (1,5,7),true,(329063/1000000)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 160, 2, 179, 200, 192, 28],⟨areaIndex (0,5,8),true,(121407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 160, 3, 19, 22, 21, 163],⟨areaIndex (3,8,9),true,(49269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[132, 6, 172, 178, 199, 21],⟨areaIndex (0,2,7),true,(124899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[133, 7, 173, 179, 14, 12],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[134, 8, 174, 180, 134],⟨areaIndex (2,5,7),false,(294371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 9, 175, 181, 134, 13],⟨areaIndex (3,4,7),false,(226869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 165, 173, 175, 31, 172, 11],⟨areaIndex (3,4,8),true,(143729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 166, 174, 176, 39, 11],⟨areaIndex (3,5,8),true,(37429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 167, 175, 177, 39, 23],⟨areaIndex (5,8,9),true,(134183/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 168],⟨areaIndex (2,3,5),true,(722739/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 11],⟨areaIndex (2,5,9),true,(698983/1000000)⟩⟩, .regular ⟨.polynomial 17,[205, 202, 4],⟨areaIndex (0,3,4),true,(329729/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(329729/1000000)⟩, ⟨areaIndex (2,5,9),true,(698983/1000000)⟩, ⟨areaIndex (2,3,5),true,(722739/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(134183/1000000)⟩, ⟨areaIndex (3,5,8),true,(37429/250000)⟩, ⟨areaIndex (3,4,8),true,(143729/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(226869/500000)⟩, ⟨areaIndex (2,5,7),false,(294371/500000)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩,
   ⟨areaIndex (0,2,7),true,(124899/1000000)⟩, ⟨areaIndex (3,8,9),true,(49269/500000)⟩, ⟨areaIndex (0,5,8),true,(121407/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[206, 11, 4],⟨areaIndex (0,3,5),true,(364123/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 13, 172],⟨areaIndex (0,5,7),true,(315543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 27, 5],⟨areaIndex (0,5,9),true,(178327/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 196, 191],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩,
   .regular ⟨.polynomial 23,[192, 188, 21],⟨areaIndex (2,3,4),true,(347017/1000000)⟩⟩, .regular ⟨.polynomial 24,[193, 184, 20],⟨areaIndex (2,3,8),true,(308889/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 188, 27, 194, 148],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩, .regular ⟨.polynomial 3,[195, 8, 193, 189, 149],⟨areaIndex (2,7,9),true,(50139/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 182, 34, 184, 14],⟨areaIndex (0,3,9),true,(23307/250000)⟩⟩, .regular ⟨.polynomial 5,[203, 183, 202, 41, 136],⟨areaIndex (1,3,9),true,(30933/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 186, 196, 188, 151],⟨areaIndex (3,5,9),true,(5261/50000)⟩⟩, .regular ⟨.polynomial 27,[223, 13, 10, 32, 173],⟨areaIndex (0,2,5),true,(11481/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(11481/62500)⟩, ⟨areaIndex (3,5,9),true,(5261/50000)⟩, ⟨areaIndex (1,3,9),true,(30933/250000)⟩,
   ⟨areaIndex (0,3,9),true,(23307/250000)⟩, ⟨areaIndex (2,7,9),true,(50139/500000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(308889/1000000)⟩, ⟨areaIndex (2,3,4),true,(347017/1000000)⟩, ⟨areaIndex (1,2,3),true,(19697/62500)⟩,
   ⟨areaIndex (0,5,9),true,(178327/500000)⟩, ⟨areaIndex (0,5,7),true,(315543/1000000)⟩, ⟨areaIndex (0,3,5),true,(364123/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[33, 16, 206, 193, 154],⟨areaIndex (1,5,8),true,(114177/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 184, 194, 29, 20],⟨areaIndex (3,5,8),true,(149749/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 25, 16, 140, 35, 220, 176],⟨areaIndex (0,2,8),true,(142503/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 201, 214, 17, 12, 203, 184],⟨areaIndex (5,7,9),true,(75367/500000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 4, 215, 18, 7, 198, 172],⟨areaIndex (0,3,7),true,(1253/10000)⟩⟩, .regular ⟨.polynomial 31,[223, 18, 27, 5, 8, 198, 159],⟨areaIndex (0,8,9),true,(101187/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[224, 29, 4],⟨areaIndex (0,3,5),true,(91039/250000)⟩⟩, .regular ⟨.polynomial 30,[12, 212, 207],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 34, 191],⟨areaIndex (1,5,7),true,(164917/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24],⟨areaIndex (3,4,5),false,(277261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[191, 15, 222, 32, 236, 187, 183],⟨areaIndex (1,4,7),false,(29083/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(29083/40000)⟩, ⟨areaIndex (3,4,5),false,(277261/1000000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(164917/500000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,3,5),true,(91039/250000)⟩,
   ⟨areaIndex (0,8,9),true,(101187/1000000)⟩, ⟨areaIndex (0,3,7),true,(1253/10000)⟩, ⟨areaIndex (5,7,9),true,(75367/500000)⟩,
   ⟨areaIndex (0,2,8),true,(142503/1000000)⟩, ⟨areaIndex (3,5,8),true,(149749/1000000)⟩, ⟨areaIndex (1,5,8),true,(114177/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[192, 16, 223, 33, 236, 187, 183],⟨areaIndex (1,5,7),false,(785673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[193, 17, 224, 34, 25, 20, 201],⟨areaIndex (3,4,7),true,(32249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[194, 18, 225, 35, 7, 28, 15],⟨areaIndex (3,5,7),true,(45077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 19, 226, 36, 233, 21, 37],⟨areaIndex (3,7,8),true,(122927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[194, 14, 39, 234, 159, 221, 7],⟨areaIndex (1,7,8),true,(30687/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[195, 15, 40, 235, 228, 203, 13],⟨areaIndex (7,8,9),true,(6197/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 218, 223, 23, 156, 15, 236],⟨areaIndex (0,7,8),true,(5059/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 203, 2, 222, 243, 235, 29],⟨areaIndex (0,5,8),true,(24293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 203, 3, 19, 22, 21, 206],⟨areaIndex (3,8,9),true,(49273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[175, 6, 215, 221, 242, 21],⟨areaIndex (0,2,7),true,(124977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[176, 7, 216, 222, 14, 12],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[177, 8, 217, 223, 177],⟨areaIndex (2,5,7),false,(117723/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(117723/200000)⟩, ⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (0,2,7),true,(124977/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(49273/500000)⟩, ⟨areaIndex (0,5,8),true,(24293/200000)⟩, ⟨areaIndex (0,7,8),true,(5059/50000)⟩,
   ⟨areaIndex (7,8,9),true,(6197/62500)⟩, ⟨areaIndex (1,7,8),true,(30687/250000)⟩, ⟨areaIndex (3,7,8),true,(122927/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(45077/200000)⟩, ⟨areaIndex (3,4,7),true,(32249/200000)⟩, ⟨areaIndex (1,5,7),false,(785673/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[178, 9, 218, 224, 177, 13],⟨areaIndex (3,4,7),false,(113429/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 208, 216, 218, 32, 215, 11],⟨areaIndex (3,4,8),true,(35979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 209, 217, 219, 40, 11],⟨areaIndex (3,5,8),true,(149801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 210, 218, 220, 40, 23],⟨areaIndex (5,8,9),true,(134253/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 211],⟨areaIndex (2,3,5),true,(722777/1000000)⟩⟩, .regular ⟨.polynomial 16,[212, 11],⟨areaIndex (2,5,9),true,(349501/500000)⟩⟩,
   .regular ⟨.polynomial 17,[248, 245, 4],⟨areaIndex (0,3,4),true,(82479/250000)⟩⟩, .regular ⟨.polynomial 18,[249, 11, 4],⟨areaIndex (0,3,5),true,(182133/500000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 13, 215],⟨areaIndex (0,5,7),true,(63129/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 27, 5],⟨areaIndex (0,5,9),true,(71381/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 239, 234],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩, .regular ⟨.polynomial 23,[235, 231, 21],⟨areaIndex (2,3,4),true,(69449/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(69449/200000)⟩, ⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (0,5,9),true,(71381/200000)⟩,
   ⟨areaIndex (0,5,7),true,(63129/200000)⟩, ⟨areaIndex (0,3,5),true,(182133/500000)⟩, ⟨areaIndex (0,3,4),true,(82479/250000)⟩,
   ⟨areaIndex (2,5,9),true,(349501/500000)⟩, ⟨areaIndex (2,3,5),true,(722777/1000000)⟩, ⟨areaIndex (5,8,9),true,(134253/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(149801/1000000)⟩, ⟨areaIndex (3,4,8),true,(35979/250000)⟩, ⟨areaIndex (3,4,7),false,(113429/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[236, 227, 20],⟨areaIndex (2,3,8),true,(308927/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 231, 27, 237, 191],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[238, 8, 236, 232, 192],⟨areaIndex (2,7,9),true,(2507/25000)⟩⟩, .regular ⟨.polynomial 34,[8, 225, 34, 227, 14],⟨areaIndex (0,3,9),true,(93307/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[246, 226, 245, 41, 179],⟨areaIndex (1,3,9),true,(123737/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 229, 239, 231, 194],⟨areaIndex (3,5,9),true,(4209/40000)⟩⟩,
   .regular ⟨.polynomial 27,[266, 13, 10, 32, 216],⟨areaIndex (0,2,5),true,(45967/250000)⟩⟩, .regular ⟨.polynomial 28,[33, 16, 249, 236, 197],⟨areaIndex (1,5,8),true,(57131/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 227, 237, 29, 20],⟨areaIndex (3,5,8),true,(149807/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 25, 16, 183, 35, 263, 219],⟨areaIndex (0,2,8),true,(71287/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 244, 257, 17, 12, 246, 227],⟨areaIndex (5,7,9),true,(150777/1000000)⟩⟩, .regular ⟨.polynomial 31,[265, 17, 26, 4, 7, 240, 201],⟨areaIndex (0,8,9),true,(101217/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(101217/1000000)⟩, ⟨areaIndex (5,7,9),true,(150777/1000000)⟩, ⟨areaIndex (0,2,8),true,(71287/500000)⟩,
   ⟨areaIndex (3,5,8),true,(149807/1000000)⟩, ⟨areaIndex (1,5,8),true,(57131/500000)⟩, ⟨areaIndex (0,2,5),true,(45967/250000)⟩,
   ⟨areaIndex (3,5,9),true,(4209/40000)⟩, ⟨areaIndex (1,3,9),true,(123737/1000000)⟩, ⟨areaIndex (0,3,9),true,(93307/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2507/25000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,3,8),true,(308927/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[266, 28, 3],⟨areaIndex (0,3,5),true,(22767/62500)⟩⟩, .regular ⟨.polynomial 30,[11, 254, 249],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 33, 233],⟨areaIndex (1,5,7),true,(33001/100000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, false⟩,[232, 13, 263, 30, 277, 228, 224],⟨areaIndex (1,4,7),false,(22721/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[233, 14, 264, 31, 277, 228, 224],⟨areaIndex (1,5,7),false,(78567/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[234, 15, 265, 32, 23, 18, 242],⟨areaIndex (3,4,7),true,(161303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[235, 16, 266, 33, 6, 26, 13],⟨areaIndex (3,5,7),true,(225411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[236, 17, 267, 34, 274, 19, 35],⟨areaIndex (3,7,8),true,(61467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[235, 12, 37, 275, 200, 262, 6],⟨areaIndex (1,7,8),true,(7673/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[235, 258, 263, 20, 196, 12, 276],⟨areaIndex (0,7,8),true,(10119/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 243, 1, 262, 283, 275, 26],⟨areaIndex (0,5,8),true,(60739/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(60739/500000)⟩, ⟨areaIndex (0,7,8),true,(10119/100000)⟩, ⟨areaIndex (1,7,8),true,(7673/62500)⟩,
   ⟨areaIndex (3,7,8),true,(61467/500000)⟩, ⟨areaIndex (3,5,7),true,(225411/1000000)⟩, ⟨areaIndex (3,4,7),true,(161303/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(78567/100000)⟩, ⟨areaIndex (1,4,7),false,(22721/31250)⟩, ⟨areaIndex (1,2,5),true,(315307/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(33001/100000)⟩, ⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (0,3,5),true,(22767/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 243, 2, 16, 19, 18, 246],⟨areaIndex (3,8,9),true,(24637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[215, 5, 255, 261, 282, 18],⟨areaIndex (0,2,7),true,(24999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[216, 6, 256, 262, 12, 10],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[217, 7, 257, 263, 217],⟨areaIndex (2,5,7),false,(588589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 247, 255, 257, 28, 254, 9],⟨areaIndex (3,4,8),true,(35991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 248, 256, 258, 36, 9],⟨areaIndex (3,5,8),true,(74909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 249, 257, 259, 36, 19],⟨areaIndex (5,8,9),true,(134269/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 250],⟨areaIndex (2,3,5),true,(22587/31250)⟩⟩,
   .regular ⟨.polynomial 17,[286, 283, 3],⟨areaIndex (0,3,4),true,(82491/250000)⟩⟩, .regular ⟨.polynomial 18,[287, 9, 3],⟨areaIndex (0,3,5),true,(45537/125000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 11, 253],⟨areaIndex (0,5,7),true,(78917/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 23, 4],⟨areaIndex (0,5,9),true,(89241/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(89241/250000)⟩, ⟨areaIndex (0,5,7),true,(78917/250000)⟩, ⟨areaIndex (0,3,5),true,(45537/125000)⟩,
   ⟨areaIndex (0,3,4),true,(82491/250000)⟩, ⟨areaIndex (2,3,5),true,(22587/31250)⟩, ⟨areaIndex (5,8,9),true,(134269/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(74909/500000)⟩, ⟨areaIndex (3,4,8),true,(35991/250000)⟩, ⟨areaIndex (2,5,7),false,(588589/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129321/1000000)⟩, ⟨areaIndex (0,2,7),true,(24999/200000)⟩, ⟨areaIndex (3,8,9),true,(24637/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[9, 277, 272],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩, .regular ⟨.polynomial 23,[273, 269, 18],⟨areaIndex (2,3,4),true,(347303/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[274, 265, 17],⟨areaIndex (2,3,8),true,(154467/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 269, 23, 275, 229],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩,
   .regular ⟨.polynomial 27,[300, 8, 6, 24, 250],⟨areaIndex (0,2,5),true,(91953/500000)⟩⟩, .regular ⟨.polynomial 28,[25, 11, 283, 270, 231],⟨areaIndex (1,5,8),true,(2857/25000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 261, 271, 22, 14],⟨areaIndex (3,5,8),true,(149819/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 19, 11, 217, 27, 297, 253],⟨areaIndex (0,2,8),true,(14259/100000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 278, 291, 12, 8, 280, 261],⟨areaIndex (5,7,9),true,(75393/500000)⟩⟩, .regular ⟨.polynomial 9,[299, 21, 2],⟨areaIndex (0,3,5),true,(364297/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 287, 282],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 32,[5, 25, 266],⟨areaIndex (1,5,7),true,(5157/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5157/15625)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (0,3,5),true,(364297/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(75393/500000)⟩, ⟨areaIndex (0,2,8),true,(14259/100000)⟩, ⟨areaIndex (3,5,8),true,(149819/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2857/25000)⟩, ⟨areaIndex (0,2,5),true,(91953/500000)⟩, ⟨areaIndex (1,2,7),true,(5173/40000)⟩,
   ⟨areaIndex (2,3,8),true,(154467/500000)⟩, ⟨areaIndex (2,3,4),true,(347303/1000000)⟩, ⟨areaIndex (1,2,3),true,(315321/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[265, 46, 296, 23, 16, 11, 273],⟨areaIndex (3,4,7),true,(80659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[266, 47, 297, 24, 4, 18, 44],⟨areaIndex (3,5,7),true,(28177/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[267, 48, 298, 25, 305, 12, 26],⟨areaIndex (3,7,8),true,(24587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[266, 9, 28, 306, 231, 293, 4],⟨areaIndex (1,7,8),true,(30693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[267, 10, 29, 307, 300, 275, 8],⟨areaIndex (7,8,9),true,(49579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[267, 290, 295, 14, 228, 10, 308],⟨areaIndex (0,7,8),true,(12649/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[38, 275, 2, 294, 315, 307, 20],⟨areaIndex (0,5,8),true,(121481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[246, 5, 286, 292, 313, 15],⟨areaIndex (0,2,7),true,(124999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[247, 6, 287, 293, 10, 8],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[248, 7, 288, 294, 248],⟨areaIndex (2,5,7),false,(73573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[249, 16, 288, 20, 10, 301],⟨areaIndex (1,5,8),true,(28571/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28571/250000)⟩, ⟨areaIndex (2,5,7),false,(73573/125000)⟩, ⟨areaIndex (1,2,7),true,(8083/62500)⟩,
   ⟨areaIndex (0,2,7),true,(124999/1000000)⟩, ⟨areaIndex (0,5,8),true,(121481/1000000)⟩, ⟨areaIndex (0,7,8),true,(12649/125000)⟩,
   ⟨areaIndex (7,8,9),true,(49579/500000)⟩, ⟨areaIndex (1,7,8),true,(30693/250000)⟩, ⟨areaIndex (3,7,8),true,(24587/200000)⟩,
   ⟨areaIndex (3,5,7),true,(28177/125000)⟩, ⟨areaIndex (3,4,7),true,(80659/500000)⟩, ⟨areaIndex (1,2,5),true,(12613/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 279, 287, 289, 22, 286, 10],⟨areaIndex (3,4,8),true,(17997/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 280, 288, 290, 29, 10],⟨areaIndex (3,5,8),true,(149821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 281],⟨areaIndex (2,3,5),true,(144557/200000)⟩⟩, .regular ⟨.polynomial 16,[282, 9],⟨areaIndex (2,5,9),true,(10922/15625)⟩⟩,
   .regular ⟨.polynomial 17,[318, 315, 3],⟨areaIndex (0,3,4),true,(41247/125000)⟩⟩, .regular ⟨.polynomial 18,[319, 9, 3],⟨areaIndex (0,3,5),true,(182151/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 11, 285],⟨areaIndex (0,5,7),true,(315673/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 308, 303],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 35,[8, 15, 287],⟨areaIndex (1,5,7),true,(41257/125000)⟩⟩, .regular ⟨.polynomial 23,[305, 301, 19],⟨areaIndex (2,3,4),true,(173659/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 300, 21, 306, 260],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 295, 305, 297, 260],⟨areaIndex (3,5,9),true,(52613/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(52613/500000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(173659/500000)⟩,
   ⟨areaIndex (1,5,7),true,(41257/125000)⟩, ⟨areaIndex (1,2,3),true,(4927/15625)⟩, ⟨areaIndex (0,5,7),true,(315673/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(182151/500000)⟩, ⟨areaIndex (0,3,4),true,(41247/125000)⟩, ⟨areaIndex (2,5,9),true,(10922/15625)⟩,
   ⟨areaIndex (2,3,5),true,(144557/200000)⟩, ⟨areaIndex (3,5,8),true,(149821/1000000)⟩, ⟨areaIndex (3,4,8),true,(17997/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[332, 9, 6, 23, 282],⟨areaIndex (0,2,5),true,(36783/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 314, 309],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[291, 72, 322, 18, 10, 5, 299],⟨areaIndex (3,4,7),true,(80661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[292, 73, 323, 19, 10, 13, 4],⟨areaIndex (3,5,7),true,(225417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[291, 15, 21, 331, 256, 318, 8],⟨areaIndex (1,7,8),true,(122773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[61, 298, 0, 317, 338, 330, 11],⟨areaIndex (0,5,8),true,(60741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[269, 2, 309, 315, 336, 6],⟨areaIndex (0,2,7),true,(1/8)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[270, 3, 310, 316, 6, 5],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[271, 4, 311, 317, 271],⟨areaIndex (2,5,7),false,(588583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 301, 309, 311, 12, 308, 6],⟨areaIndex (3,4,8),true,(143979/1000000)⟩⟩, .regular ⟨.polynomial 17,[337, 334, 0],⟨areaIndex (0,3,4),true,(329979/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(329979/1000000)⟩, ⟨areaIndex (3,4,8),true,(143979/1000000)⟩, ⟨areaIndex (2,5,7),false,(588583/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (0,2,7),true,(1/8)⟩, ⟨areaIndex (0,5,8),true,(60741/500000)⟩,
   ⟨areaIndex (1,7,8),true,(122773/1000000)⟩, ⟨areaIndex (3,5,7),true,(225417/1000000)⟩, ⟨areaIndex (3,4,7),true,(80661/500000)⟩,
   ⟨areaIndex (1,2,5),true,(315329/1000000)⟩, ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (0,2,5),true,(36783/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[5, 29, 303],⟨areaIndex (0,5,7),true,(157837/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 326, 321],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 23,[322, 318, 10],⟨areaIndex (2,3,4),true,(173661/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(31533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[304, 85, 335, 8, 4, 1, 312],⟨areaIndex (3,4,7),true,(161323/1000000)⟩⟩, .regular ⟨.polynomial 23,[325, 321, 0],⟨areaIndex (2,3,4),true,(347323/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 11, 27, 264, 2, 344, 300],⟨areaIndex (0,2,8),true,(28519/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[304, 327, 332, 10, 265, 0, 345],⟨areaIndex (0,7,8),true,(101193/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101193/1000000)⟩, ⟨areaIndex (0,2,8),true,(28519/200000)⟩, ⟨areaIndex (2,3,4),true,(347323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(161323/1000000)⟩, ⟨areaIndex (1,2,5),true,(31533/100000)⟩, ⟨areaIndex (2,3,4),true,(173661/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (0,5,7),true,(157837/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(174533/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(157837/500000)⟩, ⟨areaIndex (0,7,8),true,(101193/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (2,3,4),true,(347323/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(10922/15625)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmStage1
