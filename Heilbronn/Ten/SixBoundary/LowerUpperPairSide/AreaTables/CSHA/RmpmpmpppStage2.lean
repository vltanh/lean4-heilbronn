module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7613/62500),(327203/500000)), ((52949/500000),(589857/1000000)), ((93/250),(434697/500000)), ((416059/1000000),(907/1000)), ((52949/500000),(388489/500000)), ((154137/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((368711/1000000),(434697/500000)), ((7613/62500),(70507/100000)), ((52949/500000),(40767/62500)), ((15373/62500),(415279/500000)), ((395101/500000),(1)), ((194951/1000000),(119149/157000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(355511796933/500000000000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(65150893599/78500000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76495827401/78500000000)⟩, ⟨areaIndex (1,4,5),false,(388489/500000)⟩,
   ⟨areaIndex (1,3,5),false,(495075743/500000000)⟩, ⟨areaIndex (1,2,5),false,(95437/125000)⟩, ⟨areaIndex (0,5,9),false,(54887/62500)⟩,
   ⟨areaIndex (0,3,5),false,(54887/62500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(23859214239/31250000000)⟩,
   ⟨areaIndex (0,2,3),false,(218502427009/250000000000)⟩, ⟨areaIndex (0,1,9),false,(56209838991053/78500000000000)⟩, ⟨areaIndex (0,1,5),false,(32375481159/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(356155052563/500000000000)⟩, ⟨areaIndex (0,1,3),false,(401700169529/500000000000)⟩, ⟨areaIndex (0,1,2),false,(31227272711/62500000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (355511796933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (65150893599/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76495827401/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (388489/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495075743/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (95437/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (54887/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (54887/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (23859214239/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218502427009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (56209838991053/78500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (32375481159/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (356155052563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (401700169529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (31227272711/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 1 2 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 0 2 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 1 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 9 1 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 0 2 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 8 1 2 3 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 7 0 1 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 1 2 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 3 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,3,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 9 0 2 3 4

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,9) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 9 1 2 4 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 18],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 0,[2, 31, 28],⟨areaIndex (5,7,9),false,(107663/200000)⟩⟩,
   .regular ⟨.polynomial 1,[68, 30, 64, 48, 12],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 2,[39, 31, 37, 33, 6],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 48, 63, 49, 20],⟨areaIndex (3,5,7),true,(14079/125000)⟩⟩, .regular ⟨.polynomial 4,[69, 33, 58, 2, 9],⟨areaIndex (0,2,5),true,(96427/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 25, 35, 1, 5],⟨areaIndex (3,5,8),true,(103569/1000000)⟩⟩, .regular ⟨.polynomial 6,[62, 3, 58, 37, 5],⟨areaIndex (0,2,7),true,(96779/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 4, 59, 36, 18],⟨areaIndex (5,7,9),true,(130681/1000000)⟩⟩, .regular ⟨.polynomial 8,[39, 72, 0, 75, 5, 73, 10],⟨areaIndex (0,1,7),true,(27109/250000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 61, 34, 2, 44, 65, 11],⟨areaIndex (0,3,7),true,(109291/1000000)⟩⟩, .regular ⟨.polynomial 10,[48, 62, 41, 68, 47, 64, 21],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (0,3,7),true,(109291/1000000)⟩, ⟨areaIndex (0,1,7),true,(27109/250000)⟩,
   ⟨areaIndex (5,7,9),true,(130681/1000000)⟩, ⟨areaIndex (0,2,7),true,(96779/1000000)⟩, ⟨areaIndex (3,5,8),true,(103569/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(96427/1000000)⟩, ⟨areaIndex (3,5,7),true,(14079/125000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(107663/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 54, 63, 57, 65, 56, 28],⟨areaIndex (5,7,9),true,(4529/31250)⟩⟩, .regular ⟨.polynomial 12,[37, 60, 41, 57, 47, 53, 16],⟨areaIndex (1,7,9),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 0, 44, 77, 69, 60, 18],⟨areaIndex (0,2,7),true,(29167/250000)⟩⟩, .regular ⟨.polynomial 14,[59, 43, 38, 12, 57, 45, 18],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 62, 56, 50, 60, 44, 22],⟨areaIndex (2,7,9),true,(107147/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 42, 0, 78, 68, 55, 27],⟨areaIndex (3,4,7),true,(3003/31250)⟩⟩,
   .regular ⟨.polynomial 17,[8, 7, 62],⟨areaIndex (0,1,3),true,(310727/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 70, 2],⟨areaIndex (0,2,9),true,(63363/200000)⟩⟩,
   .regular ⟨.polynomial 19,[78, 74, 13],⟨areaIndex (0,3,5),true,(289569/1000000)⟩⟩, .regular ⟨.polynomial 20,[57, 53, 3],⟨areaIndex (2,3,4),true,(17631/62500)⟩⟩,
   .regular ⟨.polynomial 21,[23, 5, 9],⟨areaIndex (2,5,7),false,(2057/3125)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [78, 0] ⟨areaIndex (0,2,5),true,(2487/25000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2487/25000)⟩, ⟨areaIndex (2,5,7),false,(2057/3125)⟩, ⟨areaIndex (2,3,4),true,(17631/62500)⟩,
   ⟨areaIndex (0,3,5),true,(289569/1000000)⟩, ⟨areaIndex (0,2,9),true,(63363/200000)⟩, ⟨areaIndex (0,1,3),true,(310727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3003/31250)⟩, ⟨areaIndex (2,7,9),true,(107147/1000000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29167/250000)⟩, ⟨areaIndex (1,7,9),true,(10269/100000)⟩, ⟨areaIndex (5,7,9),true,(4529/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(44869/62500)⟩⟩,
   .regular ⟨.polynomial 24,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[43, 71, 16, 17, 7, 73, 61],⟨areaIndex (2,7,9),true,(29727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[41, 12, 79, 18, 42, 36],⟨areaIndex (0,5,7),false,(175999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[39, 1, 80, 14, 90, 7, 54],⟨areaIndex (3,4,7),true,(2347/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[40, 2, 81, 15, 9, 67, 54],⟨areaIndex (3,5,7),true,(207217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[41, 3, 82, 16, 89, 66, 53],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[41, 25, 86, 90, 83, 55, 19],⟨areaIndex (7,8,9),true,(98499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 52, 85, 87, 99, 30, 80],⟨areaIndex (1,2,8),true,(47323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[40, 3, 74, 78, 80, 68, 62],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[40, 56, 74, 76, 82, 67, 65],⟨areaIndex (2,7,8),true,(115263/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(115263/1000000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,2,8),true,(47323/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98499/1000000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(207217/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2347/15625)⟩, ⟨areaIndex (0,5,7),false,(175999/250000)⟩, ⟨areaIndex (2,7,9),true,(29727/250000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(44869/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 6, 68, 72, 2, 79, 77],⟨areaIndex (1,7,8),true,(58667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 6, 67, 73, 103, 18, 101],⟨areaIndex (0,1,7),true,(79987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 7, 68, 74, 13],⟨areaIndex (2,5,7),false,(606783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 60, 68, 70, 105, 104, 103],⟨areaIndex (0,1,8),true,(23419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 59, 4, 69, 18, 66, 10],⟨areaIndex (3,4,8),true,(523/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 60, 5, 70, 69, 28],⟨areaIndex (5,8,9),true,(6429/50000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 61],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 26,[62, 10],⟨areaIndex (2,5,9),true,(698349/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 100, 85],⟨areaIndex (0,1,4),true,(60619/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 96, 29],⟨areaIndex (0,1,9),true,(71373/200000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 102, 5],⟨areaIndex (0,3,4),true,(1267/4000)⟩⟩, .regular ⟨.polynomial 30,[101, 97, 5],⟨areaIndex (0,5,9),true,(15729/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(15729/50000)⟩, ⟨areaIndex (0,3,4),true,(1267/4000)⟩, ⟨areaIndex (0,1,9),true,(71373/200000)⟩,
   ⟨areaIndex (0,1,4),true,(60619/200000)⟩, ⟨areaIndex (2,5,9),true,(698349/1000000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (5,8,9),true,(6429/50000)⟩, ⟨areaIndex (3,4,8),true,(523/4000)⟩, ⟨areaIndex (0,1,8),true,(23419/200000)⟩,
   ⟨areaIndex (2,5,7),false,(606783/1000000)⟩, ⟨areaIndex (0,1,7),true,(79987/500000)⟩, ⟨areaIndex (1,7,8),true,(58667/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[92, 11, 16],⟨areaIndex (1,3,8),true,(328259/1000000)⟩⟩, .regular ⟨.polynomial 32,[88, 12, 68],⟨areaIndex (1,5,7),true,(151667/500000)⟩⟩,
   .regular ⟨.polynomial 33,[79, 14, 69],⟨areaIndex (2,5,7),true,(301263/1000000)⟩⟩, .regular ⟨.polynomial 0,[52, 0, 16],⟨areaIndex (5,7,9),false,(114901/250000)⟩⟩,
   .regular ⟨.polynomial 1,[118, 8, 28, 98, 62],⟨areaIndex (1,2,5),true,(106913/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 78, 87, 79, 26],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 73, 83, 23, 15],⟨areaIndex (3,5,8),true,(141771/1000000)⟩⟩, .regular ⟨.polynomial 35,[84, 42, 11, 74, 16],⟨areaIndex (5,8,9),true,(64623/500000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 21, 107, 5, 4],⟨areaIndex (0,2,7),true,(151681/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 22, 108, 13, 67],⟨areaIndex (5,7,9),true,(6453/40000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 109, 4, 1, 92, 113, 59],⟨areaIndex (0,3,7),true,(59629/500000)⟩⟩, .regular ⟨.polynomial 36,[108, 113, 16, 19, 6, 117, 65],⟨areaIndex (0,2,8),true,(5183/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(5183/50000)⟩, ⟨areaIndex (0,3,7),true,(59629/500000)⟩, ⟨areaIndex (5,7,9),true,(6453/40000)⟩,
   ⟨areaIndex (0,2,7),true,(151681/1000000)⟩, ⟨areaIndex (5,8,9),true,(64623/500000)⟩, ⟨areaIndex (3,5,8),true,(141771/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,2,5),true,(106913/1000000)⟩, ⟨areaIndex (5,7,9),false,(114901/250000)⟩,
   ⟨areaIndex (2,5,7),true,(301263/1000000)⟩, ⟨areaIndex (1,5,7),true,(151667/500000)⟩, ⟨areaIndex (1,3,8),true,(328259/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[6, 0, 16, 118, 94, 114, 35],⟨areaIndex (0,8,9),true,(93093/1000000)⟩⟩, .regular ⟨.polynomial 14,[105, 17, 84, 8, 103, 10, 36],⟨areaIndex (1,7,9),true,(56729/500000)⟩⟩,
   .regular ⟨.polynomial 38,[126, 27, 14, 109, 16, 11, 66],⟨areaIndex (0,2,7),true,(38653/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 86, 19, 107, 109, 32, 67],⟨areaIndex (2,3,7),true,(96627/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 108],⟨areaIndex (0,1,3),true,(46529/125000)⟩⟩, .regular ⟨.polynomial 19,[123, 119, 10],⟨areaIndex (0,3,5),true,(327771/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[120, 5, 10],⟨areaIndex (0,5,9),true,(315339/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 99, 37],⟨areaIndex (2,3,4),true,(67967/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 32, 36],⟨areaIndex (2,3,8),true,(65963/200000)⟩⟩, .regular ⟨.polynomial 21,[70, 34, 11],⟨areaIndex (2,5,7),false,(299771/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [125, 0] ⟨areaIndex (0,2,5),true,(3609/31250)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(132033/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(132033/200000)⟩, ⟨areaIndex (0,2,5),true,(3609/31250)⟩, ⟨areaIndex (2,5,7),false,(299771/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65963/200000)⟩, ⟨areaIndex (2,3,4),true,(67967/200000)⟩, ⟨areaIndex (0,5,9),true,(315339/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(327771/1000000)⟩, ⟨areaIndex (0,1,3),true,(46529/125000)⟩, ⟨areaIndex (2,3,7),true,(96627/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(38653/250000)⟩, ⟨areaIndex (1,7,9),true,(56729/500000)⟩, ⟨areaIndex (0,8,9),true,(93093/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[82, 37, 123, 9, 83, 80],⟨areaIndex (0,5,7),false,(67371/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[83, 38, 124, 10, 2, 74],⟨areaIndex (2,5,7),false,(141857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[84, 39, 125, 11, 27, 6, 99],⟨areaIndex (3,4,7),true,(8713/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[85, 40, 126, 12, 9, 32, 21],⟨areaIndex (3,5,7),true,(234813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[86, 41, 127, 13, 134, 7, 98],⟨areaIndex (3,7,8),true,(62367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[87, 42, 128, 14, 10, 33],⟨areaIndex (5,7,9),true,(10093/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[87, 23, 132, 136, 129, 101, 0],⟨areaIndex (7,8,9),true,(25063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 98, 131, 133, 145, 26, 126],⟨areaIndex (1,2,8),true,(2373/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[86, 4, 30, 124, 126, 114, 36],⟨areaIndex (2,7,9),true,(149857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[86, 102, 120, 122, 128, 113, 30],⟨areaIndex (2,7,8),true,(117927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[55, 7, 114, 18, 2, 33, 123],⟨areaIndex (1,7,8),true,(123809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[58, 7, 32, 19, 149, 18, 147],⟨areaIndex (0,1,7),true,(185747/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(185747/1000000)⟩, ⟨areaIndex (1,7,8),true,(123809/1000000)⟩, ⟨areaIndex (2,7,8),true,(117927/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(149857/1000000)⟩, ⟨areaIndex (1,2,8),true,(2373/25000)⟩, ⟨areaIndex (7,8,9),true,(25063/250000)⟩,
   ⟨areaIndex (5,7,9),true,(10093/62500)⟩, ⟨areaIndex (3,7,8),true,(62367/500000)⟩, ⟨areaIndex (3,5,7),true,(234813/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8713/50000)⟩, ⟨areaIndex (2,5,7),false,(141857/250000)⟩, ⟨areaIndex (0,5,7),false,(67371/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 105, 113, 115, 150, 39, 148],⟨areaIndex (0,1,8),true,(30649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 104, 3, 114, 17, 111, 10],⟨areaIndex (3,4,8),true,(146773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 105, 4, 115, 43, 10],⟨areaIndex (3,5,8),true,(78063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 106, 5, 116, 121, 33, 110],⟨areaIndex (3,8,9),true,(47703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 107, 6, 117, 44, 10],⟨areaIndex (5,8,9),true,(5637/40000)⟩⟩, .regular ⟨.polynomial 42,[12, 108],⟨areaIndex (1,3,5),true,(90573/125000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 109],⟨areaIndex (2,3,5),true,(90573/125000)⟩⟩, .regular ⟨.polynomial 26,[110, 12],⟨areaIndex (2,5,9),true,(350051/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 143, 30],⟨areaIndex (0,1,9),true,(78441/200000)⟩⟩, .regular ⟨.polynomial 29,[151, 149, 7],⟨areaIndex (0,3,4),true,(332773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 33, 5],⟨areaIndex (0,5,9),true,(163509/500000)⟩⟩, .regular ⟨.polynomial 31,[139, 12, 18],⟨areaIndex (1,3,8),true,(341543/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(341543/1000000)⟩, ⟨areaIndex (0,5,9),true,(163509/500000)⟩, ⟨areaIndex (0,3,4),true,(332773/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(78441/200000)⟩, ⟨areaIndex (2,5,9),true,(350051/500000)⟩, ⟨areaIndex (2,3,5),true,(90573/125000)⟩,
   ⟨areaIndex (1,3,5),true,(90573/125000)⟩, ⟨areaIndex (5,8,9),true,(5637/40000)⟩, ⟨areaIndex (3,8,9),true,(47703/500000)⟩,
   ⟨areaIndex (3,5,8),true,(78063/500000)⟩, ⟨areaIndex (3,4,8),true,(146773/1000000)⟩, ⟨areaIndex (0,1,8),true,(30649/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[135, 13, 115],⟨areaIndex (1,5,7),true,(309809/1000000)⟩⟩, .regular ⟨.polynomial 33,[126, 15, 116],⟨areaIndex (2,5,7),true,(303927/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[164, 6, 27, 144, 108],⟨areaIndex (1,2,5),true,(109293/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 124, 133, 125, 72],⟨areaIndex (3,5,9),true,(52729/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 13, 10, 129, 75],⟨areaIndex (1,5,8),true,(23277/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 120, 130, 25, 27],⟨areaIndex (3,5,8),true,(78621/500000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 24, 10, 121, 28],⟨areaIndex (5,8,9),true,(35303/250000)⟩⟩, .regular ⟨.polynomial 9,[12, 154, 3, 40, 137, 158, 104],⟨areaIndex (0,3,7),true,(3011/25000)⟩⟩,
   .regular ⟨.polynomial 36,[153, 158, 13, 19, 5, 162, 110],⟨areaIndex (0,2,8),true,(21743/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 0, 13, 163, 139, 159, 80],⟨areaIndex (0,8,9),true,(93961/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 153, 14, 150, 140, 9, 81],⟨areaIndex (1,7,9),true,(22873/200000)⟩⟩, .regular ⟨.polynomial 38,[171, 26, 12, 154, 14, 9, 111],⟨areaIndex (0,2,7),true,(41959/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(41959/250000)⟩, ⟨areaIndex (1,7,9),true,(22873/200000)⟩, ⟨areaIndex (0,8,9),true,(93961/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21743/200000)⟩, ⟨areaIndex (0,3,7),true,(3011/25000)⟩, ⟨areaIndex (5,8,9),true,(35303/250000)⟩,
   ⟨areaIndex (3,5,8),true,(78621/500000)⟩, ⟨areaIndex (1,5,8),true,(23277/250000)⟩, ⟨areaIndex (3,5,9),true,(52729/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109293/1000000)⟩, ⟨areaIndex (2,5,7),true,(303927/1000000)⟩, ⟨areaIndex (1,5,7),true,(309809/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[9, 131, 16, 152, 154, 32, 112],⟨areaIndex (2,3,7),true,(19931/200000)⟩⟩, .regular ⟨.polynomial 17,[25, 5, 153],⟨areaIndex (0,1,3),true,(399187/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[168, 164, 8],⟨areaIndex (0,3,5),true,(171621/500000)⟩⟩, .regular ⟨.polynomial 40,[165, 5, 8],⟨areaIndex (0,5,9),true,(328173/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 29, 131],⟨areaIndex (1,5,7),true,(309917/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 145, 38],⟨areaIndex (2,3,4),true,(73383/200000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 32, 37],⟨areaIndex (2,3,8),true,(85579/250000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [170, 41] ⟨areaIndex (0,2,5),true,(62123/500000)⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(34427/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[127, 36, 168, 9, 128, 125],⟨areaIndex (0,5,7),false,(84149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[128, 37, 169, 10, 2, 119],⟨areaIndex (2,5,7),false,(564933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[129, 38, 170, 11, 25, 5, 144],⟨areaIndex (3,4,7),true,(4537/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4537/25000)⟩, ⟨areaIndex (2,5,7),false,(564933/1000000)⟩, ⟨areaIndex (0,5,7),false,(84149/125000)⟩,
   ⟨areaIndex (3,4,5),false,(34427/125000)⟩, ⟨areaIndex (0,2,5),true,(62123/500000)⟩, ⟨areaIndex (2,3,8),true,(85579/250000)⟩,
   ⟨areaIndex (2,3,4),true,(73383/200000)⟩, ⟨areaIndex (1,5,7),true,(309917/1000000)⟩, ⟨areaIndex (0,5,9),true,(328173/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(171621/500000)⟩, ⟨areaIndex (0,1,3),true,(399187/1000000)⟩, ⟨areaIndex (2,3,7),true,(19931/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[130, 39, 171, 12, 9, 29, 20],⟨areaIndex (3,5,7),true,(239769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[131, 40, 172, 13, 179, 6, 33],⟨areaIndex (3,7,8),true,(126991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[132, 41, 173, 14, 10, 30],⟨areaIndex (5,7,9),true,(4117/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[132, 21, 177, 181, 174, 146, 0],⟨areaIndex (7,8,9),true,(10059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 143, 176, 178, 190, 25, 171],⟨areaIndex (1,2,8),true,(381/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[131, 4, 12, 169, 171, 159, 33],⟨areaIndex (2,7,9),true,(75011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[131, 147, 25, 167, 173, 158, 28],⟨areaIndex (2,7,8),true,(59123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[100, 7, 159, 18, 2, 31, 168],⟨areaIndex (1,7,8),true,(201/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 7, 30, 19, 194, 18, 192],⟨areaIndex (0,1,7),true,(489/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[104, 8, 31, 20, 102, 12],⟨areaIndex (3,4,7),false,(430443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[105, 28, 159, 15, 31, 40],⟨areaIndex (1,5,8),true,(93243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 150, 4, 160, 17, 157, 11],⟨areaIndex (3,4,8),true,(152657/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(152657/1000000)⟩, ⟨areaIndex (1,5,8),true,(93243/1000000)⟩, ⟨areaIndex (3,4,7),false,(430443/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(489/2500)⟩, ⟨areaIndex (1,7,8),true,(201/1600)⟩, ⟨areaIndex (2,7,8),true,(59123/500000)⟩,
   ⟨areaIndex (2,7,9),true,(75011/500000)⟩, ⟨areaIndex (1,2,8),true,(381/4000)⟩, ⟨areaIndex (7,8,9),true,(10059/100000)⟩,
   ⟨areaIndex (5,7,9),true,(4117/25000)⟩, ⟨areaIndex (3,7,8),true,(126991/1000000)⟩, ⟨areaIndex (3,5,7),true,(239769/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 151, 5, 161, 41, 11],⟨areaIndex (3,5,8),true,(158753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 152, 6, 162, 167, 33, 156],⟨areaIndex (3,8,9),true,(95607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 153, 7, 163, 42, 11],⟨areaIndex (5,8,9),true,(142361/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 154],⟨areaIndex (1,3,5),true,(726841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 155],⟨areaIndex (2,3,5),true,(726841/1000000)⟩⟩, .regular ⟨.polynomial 26,[156, 13],⟨areaIndex (2,5,9),true,(17511/25000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 189, 31],⟨areaIndex (0,1,9),true,(80593/200000)⟩⟩, .regular ⟨.polynomial 29,[197, 195, 7],⟨areaIndex (0,3,4),true,(338657/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[194, 34, 5],⟨areaIndex (0,5,9),true,(164661/500000)⟩⟩, .regular ⟨.polynomial 31,[185, 13, 19],⟨areaIndex (1,3,8),true,(21601/62500)⟩⟩,
   .regular ⟨.polynomial 32,[11, 14, 161],⟨areaIndex (1,5,7),true,(77967/250000)⟩⟩, .regular ⟨.polynomial 33,[172, 16, 162],⟨areaIndex (2,5,7),true,(152123/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(152123/500000)⟩, ⟨areaIndex (1,5,7),true,(77967/250000)⟩, ⟨areaIndex (1,3,8),true,(21601/62500)⟩,
   ⟨areaIndex (0,5,9),true,(164661/500000)⟩, ⟨areaIndex (0,3,4),true,(338657/1000000)⟩, ⟨areaIndex (0,1,9),true,(80593/200000)⟩,
   ⟨areaIndex (2,5,9),true,(17511/25000)⟩, ⟨areaIndex (2,3,5),true,(726841/1000000)⟩, ⟨areaIndex (1,3,5),true,(726841/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(142361/1000000)⟩, ⟨areaIndex (3,8,9),true,(95607/1000000)⟩, ⟨areaIndex (3,5,8),true,(158753/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[210, 6, 28, 190, 154],⟨areaIndex (1,2,5),true,(6907/62500)⟩⟩, .regular ⟨.polynomial 45,[5, 168, 41, 170, 15],⟨areaIndex (0,3,9),true,(9919/100000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 171, 180, 172, 119],⟨areaIndex (3,5,9),true,(105749/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 14, 11, 176, 122],⟨areaIndex (1,5,8),true,(9387/100000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 167, 177, 27, 29],⟨areaIndex (3,5,8),true,(39781/250000)⟩⟩, .regular ⟨.polynomial 35,[178, 26, 11, 168, 30],⟨areaIndex (5,8,9),true,(142417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 201, 3, 42, 184, 205, 151],⟨areaIndex (0,3,7),true,(7641/62500)⟩⟩, .regular ⟨.polynomial 12,[4, 198, 13, 195, 185, 8, 126],⟨areaIndex (1,7,9),true,(1433/12500)⟩⟩,
   .regular ⟨.polynomial 46,[210, 14, 18, 36, 6, 181, 127],⟨areaIndex (0,8,9),true,(95087/1000000)⟩⟩, .regular ⟨.polynomial 38,[217, 27, 12, 200, 14, 9, 157],⟨areaIndex (0,2,7),true,(171559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 177, 16, 198, 200, 33, 158],⟨areaIndex (2,3,7),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 47,[204, 176, 18, 196, 10, 23, 161],⟨areaIndex (2,4,8),true,(94041/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94041/1000000)⟩, ⟨areaIndex (2,3,7),true,(100277/1000000)⟩, ⟨areaIndex (0,2,7),true,(171559/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(95087/1000000)⟩, ⟨areaIndex (1,7,9),true,(1433/12500)⟩, ⟨areaIndex (0,3,7),true,(7641/62500)⟩,
   ⟨areaIndex (5,8,9),true,(142417/1000000)⟩, ⟨areaIndex (3,5,8),true,(39781/250000)⟩, ⟨areaIndex (1,5,8),true,(9387/100000)⟩,
   ⟨areaIndex (3,5,9),true,(105749/1000000)⟩, ⟨areaIndex (0,3,9),true,(9919/100000)⟩, ⟨areaIndex (1,2,5),true,(6907/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[27, 5, 200],⟨areaIndex (0,1,3),true,(51357/125000)⟩⟩, .regular ⟨.polynomial 19,[215, 211, 8],⟨areaIndex (0,3,5),true,(86281/250000)⟩⟩,
   .regular ⟨.polynomial 40,[212, 5, 8],⟨areaIndex (0,5,9),true,(41313/125000)⟩⟩, .regular ⟨.polynomial 44,[11, 31, 178],⟨areaIndex (1,5,7),true,(62499/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 192, 40],⟨areaIndex (2,3,4),true,(374757/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 34, 39],⟨areaIndex (2,3,8),true,(172757/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 191, 183],⟨areaIndex (2,4,5),true,(280041/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [218, 44] ⟨areaIndex (0,2,5),true,(124927/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(273159/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[176, 40, 217, 12, 177, 174],⟨areaIndex (0,5,7),false,(84123/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[177, 41, 218, 13, 3, 168],⟨areaIndex (2,5,7),false,(28227/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(28227/50000)⟩, ⟨areaIndex (0,5,7),false,(84123/125000)⟩, ⟨areaIndex (2,3,4),false,(719959/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(273159/1000000)⟩, ⟨areaIndex (0,2,5),true,(124927/1000000)⟩, ⟨areaIndex (2,4,5),true,(280041/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(172757/500000)⟩, ⟨areaIndex (2,3,4),true,(374757/1000000)⟩, ⟨areaIndex (1,5,7),true,(62499/200000)⟩,
   ⟨areaIndex (0,5,9),true,(41313/125000)⟩, ⟨areaIndex (0,3,5),true,(86281/250000)⟩, ⟨areaIndex (0,1,3),true,(51357/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[178, 42, 219, 14, 28, 7, 193],⟨areaIndex (3,4,7),true,(9193/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 43, 220, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(60181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[180, 44, 221, 16, 228, 8, 36],⟨areaIndex (3,7,8),true,(63741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[181, 45, 222, 17, 12, 33],⟨areaIndex (5,7,9),true,(41327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[181, 23, 226, 230, 223, 195, 0],⟨areaIndex (7,8,9),true,(100657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 192, 225, 227, 239, 28, 220],⟨areaIndex (1,2,8),true,(95419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[180, 4, 14, 218, 220, 208, 36],⟨areaIndex (2,7,9),true,(150053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[180, 196, 27, 216, 222, 207, 31],⟨areaIndex (2,7,8),true,(29571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 7, 208, 21, 2, 34, 217],⟨areaIndex (1,7,8),true,(126249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[152, 7, 33, 22, 243, 20, 241],⟨areaIndex (0,1,7),true,(99811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[153, 8, 34, 23, 12, 13],⟨areaIndex (3,4,7),false,(429057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 30, 208, 17, 34, 43],⟨areaIndex (1,5,8),true,(18783/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18783/200000)⟩, ⟨areaIndex (3,4,7),false,(429057/1000000)⟩, ⟨areaIndex (0,1,7),true,(99811/500000)⟩,
   ⟨areaIndex (1,7,8),true,(126249/1000000)⟩, ⟨areaIndex (2,7,8),true,(29571/250000)⟩, ⟨areaIndex (2,7,9),true,(150053/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95419/1000000)⟩, ⟨areaIndex (7,8,9),true,(100657/1000000)⟩, ⟨areaIndex (5,7,9),true,(41327/250000)⟩,
   ⟨areaIndex (3,7,8),true,(63741/500000)⟩, ⟨areaIndex (3,5,7),true,(60181/250000)⟩, ⟨areaIndex (3,4,7),true,(9193/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 199, 4, 209, 19, 206, 11],⟨areaIndex (3,4,8),true,(154383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 200, 5, 210, 44, 11],⟨areaIndex (3,5,8),true,(4981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 201, 6, 211, 216, 35, 205],⟨areaIndex (3,8,9),true,(95671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 202, 7, 212, 45, 11],⟨areaIndex (5,8,9),true,(142619/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 203],⟨areaIndex (1,3,5),true,(181833/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 204],⟨areaIndex (2,3,5),true,(181833/250000)⟩⟩,
   .regular ⟨.polynomial 26,[205, 13],⟨areaIndex (2,5,9),true,(700507/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 238, 35],⟨areaIndex (0,1,9),true,(203631/500000)⟩⟩,
   .regular ⟨.polynomial 29,[246, 244, 7],⟨areaIndex (0,3,4),true,(340383/1000000)⟩⟩, .regular ⟨.polynomial 30,[243, 36, 5],⟨areaIndex (0,5,9),true,(165353/500000)⟩⟩,
   .regular ⟨.polynomial 31,[234, 13, 19],⟨areaIndex (1,3,8),true,(346731/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 14, 210],⟨areaIndex (1,5,7),true,(78291/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(78291/250000)⟩, ⟨areaIndex (1,3,8),true,(346731/1000000)⟩, ⟨areaIndex (0,5,9),true,(165353/500000)⟩,
   ⟨areaIndex (0,3,4),true,(340383/1000000)⟩, ⟨areaIndex (0,1,9),true,(203631/500000)⟩, ⟨areaIndex (2,5,9),true,(700507/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(181833/250000)⟩, ⟨areaIndex (1,3,5),true,(181833/250000)⟩, ⟨areaIndex (5,8,9),true,(142619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95671/1000000)⟩, ⟨areaIndex (3,5,8),true,(4981/31250)⟩, ⟨areaIndex (3,4,8),true,(154383/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[221, 16, 211],⟨areaIndex (2,5,7),true,(76071/250000)⟩⟩, .regular ⟨.polynomial 1,[259, 6, 29, 239, 203],⟨areaIndex (1,2,5),true,(27653/250000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 217, 43, 219, 15],⟨areaIndex (0,3,9),true,(100279/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 220, 229, 221, 29],⟨areaIndex (3,5,9),true,(21193/200000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 14, 11, 225, 171],⟨areaIndex (1,5,8),true,(1469/15625)⟩⟩, .regular ⟨.polynomial 5,[11, 216, 226, 27, 29],⟨areaIndex (3,5,8),true,(159473/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[227, 26, 11, 217, 30],⟨areaIndex (5,8,9),true,(14263/100000)⟩⟩, .regular ⟨.polynomial 9,[13, 250, 3, 45, 233, 254, 200],⟨areaIndex (0,3,7),true,(122779/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 247, 13, 244, 234, 8, 175],⟨areaIndex (1,7,9),true,(57401/500000)⟩⟩, .regular ⟨.polynomial 46,[259, 14, 18, 37, 6, 230, 176],⟨areaIndex (0,8,9),true,(47643/500000)⟩⟩,
   .regular ⟨.polynomial 38,[266, 27, 12, 249, 14, 9, 206],⟨areaIndex (0,2,7),true,(43263/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 226, 16, 247, 249, 33, 207],⟨areaIndex (2,3,7),true,(3137/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3137/31250)⟩, ⟨areaIndex (0,2,7),true,(43263/250000)⟩, ⟨areaIndex (0,8,9),true,(47643/500000)⟩,
   ⟨areaIndex (1,7,9),true,(57401/500000)⟩, ⟨areaIndex (0,3,7),true,(122779/1000000)⟩, ⟨areaIndex (5,8,9),true,(14263/100000)⟩,
   ⟨areaIndex (3,5,8),true,(159473/1000000)⟩, ⟨areaIndex (1,5,8),true,(1469/15625)⟩, ⟨areaIndex (3,5,9),true,(21193/200000)⟩,
   ⟨areaIndex (0,3,9),true,(100279/1000000)⟩, ⟨areaIndex (1,2,5),true,(27653/250000)⟩, ⟨areaIndex (2,5,7),true,(76071/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[253, 225, 18, 245, 10, 23, 210],⟨areaIndex (2,4,8),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 17,[27, 5, 249],⟨areaIndex (0,1,3),true,(415401/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[264, 260, 8],⟨areaIndex (0,3,5),true,(345473/1000000)⟩⟩, .regular ⟨.polynomial 40,[261, 5, 8],⟨areaIndex (0,5,9),true,(82729/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 31, 227],⟨areaIndex (1,5,7),true,(62653/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 241, 40],⟨areaIndex (2,3,4),true,(94311/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 34, 39],⟨areaIndex (2,3,8),true,(6923/20000)⟩⟩, .regular ⟨.polynomial 48,[6, 240, 232],⟨areaIndex (2,4,5),true,(35037/125000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [267, 44] ⟨areaIndex (0,2,5),true,(62517/500000)⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(68167/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(89963/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[225, 40, 266, 12, 226, 223],⟨areaIndex (0,5,7),false,(42059/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(42059/62500)⟩, ⟨areaIndex (2,3,4),false,(89963/125000)⟩, ⟨areaIndex (3,4,5),false,(68167/250000)⟩,
   ⟨areaIndex (0,2,5),true,(62517/500000)⟩, ⟨areaIndex (2,4,5),true,(35037/125000)⟩, ⟨areaIndex (2,3,8),true,(6923/20000)⟩,
   ⟨areaIndex (2,3,4),true,(94311/250000)⟩, ⟨areaIndex (1,5,7),true,(62653/200000)⟩, ⟨areaIndex (0,5,9),true,(82729/250000)⟩,
   ⟨areaIndex (0,3,5),true,(345473/1000000)⟩, ⟨areaIndex (0,1,3),true,(415401/1000000)⟩, ⟨areaIndex (2,4,8),true,(11787/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[226, 41, 267, 13, 3, 217],⟨areaIndex (2,5,7),false,(56447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[227, 42, 268, 14, 28, 7, 242],⟨areaIndex (3,4,7),true,(92289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[228, 43, 269, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(30127/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[229, 44, 270, 16, 277, 8, 36],⟨areaIndex (3,7,8),true,(127589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[230, 45, 271, 17, 12, 33],⟨areaIndex (5,7,9),true,(8271/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[230, 23, 275, 279, 272, 244, 0],⟨areaIndex (7,8,9),true,(100669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 241, 274, 276, 288, 28, 269],⟨areaIndex (1,2,8),true,(95433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 242, 275, 277, 28, 27, 246],⟨areaIndex (3,8,9),true,(95797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[230, 5, 15, 268, 270, 258, 37],⟨areaIndex (2,7,9),true,(7503/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[230, 246, 28, 266, 272, 257, 32],⟨areaIndex (2,7,8),true,(118289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 258, 22, 3, 35, 267],⟨areaIndex (1,7,8),true,(126411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[202, 8, 34, 23, 293, 21, 291],⟨areaIndex (0,1,7),true,(5029/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5029/25000)⟩, ⟨areaIndex (1,7,8),true,(126411/1000000)⟩, ⟨areaIndex (2,7,8),true,(118289/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(7503/50000)⟩, ⟨areaIndex (3,8,9),true,(95797/1000000)⟩, ⟨areaIndex (1,2,8),true,(95433/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(100669/1000000)⟩, ⟨areaIndex (5,7,9),true,(8271/50000)⟩, ⟨areaIndex (3,7,8),true,(127589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30127/125000)⟩, ⟨areaIndex (3,4,7),true,(92289/500000)⟩, ⟨areaIndex (2,5,7),false,(56447/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[203, 9, 35, 24, 13, 14],⟨areaIndex (3,4,7),false,(428779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[204, 31, 258, 18, 35, 44],⟨areaIndex (1,5,8),true,(3761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 249, 4, 259, 20, 256, 12],⟨areaIndex (3,4,8),true,(154919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 250, 5, 260, 45, 12],⟨areaIndex (3,5,8),true,(159541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 251, 6, 261, 45, 11],⟨areaIndex (5,8,9),true,(71333/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 252],⟨areaIndex (1,3,5),true,(727439/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 253],⟨areaIndex (2,3,5),true,(727439/1000000)⟩⟩, .regular ⟨.polynomial 26,[254, 13],⟨areaIndex (2,5,9),true,(700519/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 287, 35],⟨areaIndex (0,1,9),true,(204481/500000)⟩⟩, .regular ⟨.polynomial 29,[295, 293, 6],⟨areaIndex (0,3,4),true,(340919/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[292, 36, 5],⟨areaIndex (0,5,9),true,(41369/125000)⟩⟩, .regular ⟨.polynomial 31,[283, 12, 19],⟨areaIndex (1,3,8),true,(347/1000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(347/1000)⟩, ⟨areaIndex (0,5,9),true,(41369/125000)⟩, ⟨areaIndex (0,3,4),true,(340919/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(204481/500000)⟩, ⟨areaIndex (2,5,9),true,(700519/1000000)⟩, ⟨areaIndex (2,3,5),true,(727439/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(727439/1000000)⟩, ⟨areaIndex (5,8,9),true,(71333/500000)⟩, ⟨areaIndex (3,5,8),true,(159541/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(154919/1000000)⟩, ⟨areaIndex (1,5,8),true,(3761/40000)⟩, ⟨areaIndex (3,4,7),false,(428779/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[10, 13, 259],⟨areaIndex (1,5,7),true,(78359/250000)⟩⟩, .regular ⟨.polynomial 33,[270, 15, 260],⟨areaIndex (2,5,7),true,(304289/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[308, 6, 29, 288, 252],⟨areaIndex (1,2,5),true,(27657/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 266, 43, 268, 14],⟨areaIndex (0,3,9),true,(100573/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 269, 278, 270, 29],⟨areaIndex (3,5,9),true,(3313/31250)⟩⟩, .regular ⟨.polynomial 43,[2, 13, 11, 274, 220],⟨areaIndex (1,5,8),true,(94047/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 265, 275, 27, 29],⟨areaIndex (3,5,8),true,(159559/1000000)⟩⟩, .regular ⟨.polynomial 35,[276, 26, 11, 266, 30],⟨areaIndex (5,8,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 299, 3, 45, 282, 303, 249],⟨areaIndex (0,3,7),true,(61487/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 296, 13, 293, 283, 8, 224],⟨areaIndex (1,7,9),true,(114837/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[308, 14, 26, 37, 6, 279, 225],⟨areaIndex (0,8,9),true,(47673/500000)⟩⟩, .regular ⟨.polynomial 38,[315, 26, 12, 298, 14, 9, 255],⟨areaIndex (0,2,7),true,(173609/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(173609/1000000)⟩, ⟨areaIndex (0,8,9),true,(47673/500000)⟩, ⟨areaIndex (1,7,9),true,(114837/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61487/500000)⟩, ⟨areaIndex (5,8,9),true,(35667/250000)⟩, ⟨areaIndex (3,5,8),true,(159559/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94047/1000000)⟩, ⟨areaIndex (3,5,9),true,(3313/31250)⟩, ⟨areaIndex (0,3,9),true,(100573/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27657/250000)⟩, ⟨areaIndex (2,5,7),true,(304289/1000000)⟩, ⟨areaIndex (1,5,7),true,(78359/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[9, 275, 16, 296, 298, 33, 256],⟨areaIndex (2,3,7),true,(50207/500000)⟩⟩, .regular ⟨.polynomial 47,[302, 274, 18, 294, 10, 22, 259],⟨areaIndex (2,4,8),true,(2949/31250)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 298],⟨areaIndex (0,1,3),true,(208567/500000)⟩⟩, .regular ⟨.polynomial 19,[313, 309, 8],⟨areaIndex (0,3,5),true,(345559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[310, 5, 8],⟨areaIndex (0,5,9),true,(165507/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 30, 276],⟨areaIndex (1,5,7),true,(156729/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 290, 40],⟨areaIndex (2,3,4),true,(47249/125000)⟩⟩, .regular ⟨.polynomial 41,[6, 33, 39],⟨areaIndex (2,3,8),true,(86573/250000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 289, 281],⟨areaIndex (2,4,5),true,(17523/62500)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [316, 44] ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(272561/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(44977/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(44977/62500)⟩, ⟨areaIndex (3,4,5),false,(272561/1000000)⟩, ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17523/62500)⟩, ⟨areaIndex (2,3,8),true,(86573/250000)⟩, ⟨areaIndex (2,3,4),true,(47249/125000)⟩,
   ⟨areaIndex (1,5,7),true,(156729/500000)⟩, ⟨areaIndex (0,5,9),true,(165507/500000)⟩, ⟨areaIndex (0,3,5),true,(345559/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(208567/500000)⟩, ⟨areaIndex (2,4,8),true,(2949/31250)⟩, ⟨areaIndex (2,3,7),true,(50207/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[274, 39, 315, 12, 275, 272],⟨areaIndex (0,5,7),false,(84117/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[275, 40, 316, 13, 3, 266],⟨areaIndex (2,5,7),false,(70557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[276, 41, 317, 14, 28, 7, 291],⟨areaIndex (3,4,7),true,(46199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[277, 42, 318, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(48217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[278, 43, 319, 16, 326, 8, 44],⟨areaIndex (3,7,8),true,(63821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[279, 44, 320, 17, 12, 33],⟨areaIndex (5,7,9),true,(165447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[279, 23, 324, 328, 321, 293, 0],⟨areaIndex (7,8,9),true,(1573/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 290, 323, 325, 337, 28, 318],⟨areaIndex (1,2,8),true,(23859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 291, 324, 326, 28, 27, 295],⟨areaIndex (3,8,9),true,(19169/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[279, 5, 15, 317, 319, 307, 37],⟨areaIndex (2,7,9),true,(150061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[279, 295, 28, 315, 321, 306, 32],⟨areaIndex (2,7,8),true,(11829/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 307, 22, 3, 35, 316],⟨areaIndex (1,7,8),true,(2529/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2529/20000)⟩, ⟨areaIndex (2,7,8),true,(11829/100000)⟩, ⟨areaIndex (2,7,9),true,(150061/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19169/200000)⟩, ⟨areaIndex (1,2,8),true,(23859/250000)⟩, ⟨areaIndex (7,8,9),true,(1573/15625)⟩,
   ⟨areaIndex (5,7,9),true,(165447/1000000)⟩, ⟨areaIndex (3,7,8),true,(63821/500000)⟩, ⟨areaIndex (3,5,7),true,(48217/200000)⟩,
   ⟨areaIndex (3,4,7),true,(46199/250000)⟩, ⟨areaIndex (2,5,7),false,(70557/125000)⟩, ⟨areaIndex (0,5,7),false,(84117/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[251, 8, 34, 23, 342, 21, 340],⟨areaIndex (0,1,7),true,(201743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[252, 9, 35, 24, 13, 14],⟨areaIndex (3,4,7),false,(107177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[253, 31, 307, 18, 35, 44],⟨areaIndex (1,5,8),true,(1881/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 298, 4, 308, 20, 305, 12],⟨areaIndex (3,4,8),true,(155079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 299, 5, 309, 44, 10],⟨areaIndex (5,8,9),true,(35669/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 300],⟨areaIndex (1,3,5),true,(181873/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 301],⟨areaIndex (2,3,5),true,(181873/250000)⟩⟩, .regular ⟨.polynomial 26,[302, 12],⟨areaIndex (2,5,9),true,(350261/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 335, 34],⟨areaIndex (0,1,9),true,(20479/50000)⟩⟩, .regular ⟨.polynomial 49,[295, 336, 11],⟨areaIndex (0,2,7),false,(450939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[344, 342, 6],⟨areaIndex (0,3,4),true,(341079/1000000)⟩⟩, .regular ⟨.polynomial 30,[341, 36, 6],⟨areaIndex (0,5,9),true,(165511/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(165511/500000)⟩, ⟨areaIndex (0,3,4),true,(341079/1000000)⟩, ⟨areaIndex (0,2,7),false,(450939/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(20479/50000)⟩, ⟨areaIndex (2,5,9),true,(350261/500000)⟩, ⟨areaIndex (2,3,5),true,(181873/250000)⟩,
   ⟨areaIndex (1,3,5),true,(181873/250000)⟩, ⟨areaIndex (5,8,9),true,(35669/250000)⟩, ⟨areaIndex (3,4,8),true,(155079/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1881/20000)⟩, ⟨areaIndex (3,4,7),false,(107177/250000)⟩, ⟨areaIndex (0,1,7),true,(201743/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[332, 12, 19],⟨areaIndex (1,3,8),true,(86773/250000)⟩⟩, .regular ⟨.polynomial 32,[10, 13, 308],⟨areaIndex (1,5,7),true,(627/2000)⟩⟩,
   .regular ⟨.polynomial 33,[319, 15, 309],⟨areaIndex (2,5,7),true,(30429/100000)⟩⟩, .regular ⟨.polynomial 0,[292, 0, 17],⟨areaIndex (5,7,9),false,(113991/250000)⟩⟩,
   .regular ⟨.polynomial 1,[358, 8, 30, 338, 302],⟨areaIndex (1,2,5),true,(110631/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 316, 44, 318, 15],⟨areaIndex (0,3,9),true,(100667/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 319, 328, 320, 30],⟨areaIndex (3,5,9),true,(53017/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 314, 324, 27, 29],⟨areaIndex (3,5,8),true,(159583/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[325, 26, 12, 315, 30],⟨areaIndex (5,8,9),true,(142677/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 348, 2, 45, 331, 352, 298],⟨areaIndex (0,3,7),true,(123047/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 345, 14, 342, 332, 8, 273],⟨areaIndex (1,7,9),true,(22969/200000)⟩⟩, .regular ⟨.polynomial 46,[357, 15, 26, 37, 5, 328, 274],⟨areaIndex (0,8,9),true,(19073/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(19073/200000)⟩, ⟨areaIndex (1,7,9),true,(22969/200000)⟩, ⟨areaIndex (0,3,7),true,(123047/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(142677/1000000)⟩, ⟨areaIndex (3,5,8),true,(159583/1000000)⟩, ⟨areaIndex (3,5,9),true,(53017/500000)⟩,
   ⟨areaIndex (0,3,9),true,(100667/1000000)⟩, ⟨areaIndex (1,2,5),true,(110631/1000000)⟩, ⟨areaIndex (5,7,9),false,(113991/250000)⟩,
   ⟨areaIndex (2,5,7),true,(30429/100000)⟩, ⟨areaIndex (1,5,7),true,(627/2000)⟩, ⟨areaIndex (1,3,8),true,(86773/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[364, 26, 12, 347, 15, 9, 304],⟨areaIndex (0,2,7),true,(173809/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 324, 17, 345, 347, 33, 305],⟨areaIndex (2,3,7),true,(100421/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[351, 323, 19, 343, 9, 22, 308],⟨areaIndex (2,4,8),true,(94391/1000000)⟩⟩, .regular ⟨.polynomial 17,[26, 5, 347],⟨areaIndex (0,1,3),true,(41779/100000)⟩⟩,
   .regular ⟨.polynomial 19,[362, 358, 8],⟨areaIndex (0,3,5),true,(345583/1000000)⟩⟩, .regular ⟨.polynomial 40,[359, 5, 8],⟨areaIndex (0,5,9),true,(165521/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 338, 39],⟨areaIndex (2,3,4),true,(378217/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 32, 38],⟨areaIndex (2,3,8),true,(346353/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 337, 329],⟨areaIndex (2,4,5),true,(280391/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [364, 43] ⟨areaIndex (0,2,5),true,(125057/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(68127/250000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719609/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(719609/1000000)⟩, ⟨areaIndex (3,4,5),false,(68127/250000)⟩, ⟨areaIndex (0,2,5),true,(125057/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(280391/1000000)⟩, ⟨areaIndex (2,3,8),true,(346353/1000000)⟩, ⟨areaIndex (2,3,4),true,(378217/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(165521/500000)⟩, ⟨areaIndex (0,3,5),true,(345583/1000000)⟩, ⟨areaIndex (0,1,3),true,(41779/100000)⟩,
   ⟨areaIndex (2,4,8),true,(94391/1000000)⟩, ⟨areaIndex (2,3,7),true,(100421/1000000)⟩, ⟨areaIndex (0,2,7),true,(173809/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[322, 38, 363, 11, 323, 320],⟨areaIndex (0,5,7),false,(336467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[323, 39, 364, 12, 3, 314],⟨areaIndex (2,5,7),false,(564453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[324, 40, 365, 13, 27, 7, 339],⟨areaIndex (3,4,7),true,(184861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[325, 41, 366, 14, 10, 32, 20],⟨areaIndex (3,5,7),true,(241109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[326, 42, 367, 15, 374, 8, 43],⟨areaIndex (3,7,8),true,(127663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[327, 43, 368, 16, 11, 33],⟨areaIndex (5,7,9),true,(165453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[5, 337, 370, 372, 5],⟨areaIndex (0,5,8),false,(243467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[6, 338, 371, 373, 25, 24, 342],⟨areaIndex (3,8,9),true,(4793/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 5, 352, 18, 48, 31, 361],⟨areaIndex (1,7,8),true,(126463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[296, 5, 30, 19, 387, 17, 385],⟨areaIndex (0,1,7),true,(50491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[297, 6, 31, 20, 10, 11],⟨areaIndex (3,4,7),false,(85737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[298, 27, 352, 15, 389, 19, 387],⟨areaIndex (0,1,8),true,(63151/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(63151/500000)⟩, ⟨areaIndex (3,4,7),false,(85737/200000)⟩, ⟨areaIndex (0,1,7),true,(50491/250000)⟩,
   ⟨areaIndex (1,7,8),true,(126463/1000000)⟩, ⟨areaIndex (3,8,9),true,(4793/50000)⟩, ⟨areaIndex (0,5,8),false,(243467/500000)⟩,
   ⟨areaIndex (5,7,9),true,(165453/1000000)⟩, ⟨areaIndex (3,7,8),true,(127663/1000000)⟩, ⟨areaIndex (3,5,7),true,(241109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(184861/1000000)⟩, ⟨areaIndex (2,5,7),false,(564453/1000000)⟩, ⟨areaIndex (0,5,7),false,(336467/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[299, 28, 353, 16, 31, 42],⟨areaIndex (1,5,8),true,(94059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 344, 50, 354, 336, 39],⟨areaIndex (0,2,8),false,(146551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[12, 345, 51, 355, 12],⟨areaIndex (2,5,8),false,(353163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[13, 346, 52, 356, 13],⟨areaIndex (2,7,8),false,(378453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 347, 53, 357, 21, 354, 13],⟨areaIndex (3,4,8),true,(155127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 348, 54, 358, 45, 11],⟨areaIndex (5,8,9),true,(142679/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 349],⟨areaIndex (1,3,5),true,(727513/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 350],⟨areaIndex (2,3,5),true,(727513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 383, 33],⟨areaIndex (0,1,9),true,(409809/1000000)⟩⟩, .regular ⟨.polynomial 29,[391, 389, 4],⟨areaIndex (0,3,4),true,(341127/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[388, 34, 4],⟨areaIndex (0,5,9),true,(82761/250000)⟩⟩, .regular ⟨.polynomial 31,[379, 14, 18],⟨areaIndex (1,3,8),true,(173563/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(173563/500000)⟩, ⟨areaIndex (0,5,9),true,(82761/250000)⟩, ⟨areaIndex (0,3,4),true,(341127/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(409809/1000000)⟩, ⟨areaIndex (2,3,5),true,(727513/1000000)⟩, ⟨areaIndex (1,3,5),true,(727513/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(142679/1000000)⟩, ⟨areaIndex (3,4,8),true,(155127/1000000)⟩, ⟨areaIndex (2,7,8),false,(378453/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(353163/1000000)⟩, ⟨areaIndex (0,2,8),false,(146551/250000)⟩, ⟨areaIndex (1,5,8),true,(94059/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[11, 15, 355],⟨areaIndex (1,5,7),true,(156761/500000)⟩⟩, .regular ⟨.polynomial 1,[403, 53, 27, 383, 347],⟨areaIndex (1,2,5),true,(13829/125000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 361, 40, 363, 15],⟨areaIndex (0,3,9),true,(100699/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 364, 373, 365, 27],⟨areaIndex (3,5,9),true,(2651/25000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 359, 369, 24, 26],⟨areaIndex (3,5,8),true,(159591/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 392, 1, 40, 375, 396, 342],⟨areaIndex (0,3,7),true,(61537/500000)⟩⟩,
   .regular ⟨.polynomial 36,[391, 396, 10, 18, 4, 400, 348],⟨areaIndex (0,2,8),true,(55963/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 390, 59, 387, 377, 6, 318],⟨areaIndex (1,7,9),true,(3589/31250)⟩⟩,
   .regular ⟨.polynomial 46,[402, 60, 24, 34, 5, 373, 319],⟨areaIndex (0,8,9),true,(95371/1000000)⟩⟩, .regular ⟨.polynomial 38,[409, 71, 10, 392, 12, 54, 349],⟨areaIndex (0,2,7),true,(86941/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 369, 62, 390, 392, 30, 350],⟨areaIndex (2,3,7),true,(12553/125000)⟩⟩, .regular ⟨.polynomial 47,[396, 368, 15, 388, 9, 18, 353],⟨areaIndex (2,4,8),true,(94399/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94399/1000000)⟩, ⟨areaIndex (2,3,7),true,(12553/125000)⟩, ⟨areaIndex (0,2,7),true,(86941/500000)⟩,
   ⟨areaIndex (0,8,9),true,(95371/1000000)⟩, ⟨areaIndex (1,7,9),true,(3589/31250)⟩, ⟨areaIndex (0,2,8),true,(55963/500000)⟩,
   ⟨areaIndex (0,3,7),true,(61537/500000)⟩, ⟨areaIndex (3,5,8),true,(159591/1000000)⟩, ⟨areaIndex (3,5,9),true,(2651/25000)⟩,
   ⟨areaIndex (0,3,9),true,(100699/1000000)⟩, ⟨areaIndex (1,2,5),true,(13829/125000)⟩, ⟨areaIndex (1,5,7),true,(156761/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[26, 6, 392],⟨areaIndex (0,1,3),true,(209019/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 405, 1],⟨areaIndex (0,2,4),true,(11973/40000)⟩⟩,
   .regular ⟨.polynomial 19,[408, 404, 9],⟨areaIndex (0,3,5),true,(345591/1000000)⟩⟩, .regular ⟨.polynomial 40,[405, 6, 21],⟨areaIndex (0,5,9),true,(6621/20000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 384, 37],⟨areaIndex (2,3,4),true,(75657/200000)⟩⟩, .regular ⟨.polynomial 41,[6, 78, 36],⟨areaIndex (2,3,8),true,(346377/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 383, 375],⟨areaIndex (2,4,5),true,(280399/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [410, 41] ⟨areaIndex (0,2,5),true,(62529/500000)⟩,
   .regular ⟨.polynomial 23,[24],⟨areaIndex (3,4,5),false,(272487/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[368, 84, 409, 12, 24, 5, 383],⟨areaIndex (3,4,7),true,(184881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[369, 85, 410, 13, 8, 27, 19],⟨areaIndex (3,5,7),true,(120559/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(120559/500000)⟩, ⟨areaIndex (3,4,7),true,(184881/1000000)⟩, ⟨areaIndex (2,3,4),false,(719601/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(272487/1000000)⟩, ⟨areaIndex (0,2,5),true,(62529/500000)⟩, ⟨areaIndex (2,4,5),true,(280399/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(346377/1000000)⟩, ⟨areaIndex (2,3,4),true,(75657/200000)⟩, ⟨areaIndex (0,5,9),true,(6621/20000)⟩,
   ⟨areaIndex (0,3,5),true,(345591/1000000)⟩, ⟨areaIndex (0,2,4),true,(11973/40000)⟩, ⟨areaIndex (0,1,3),true,(209019/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[370, 86, 411, 14, 418, 6, 40],⟨areaIndex (3,7,8),true,(12767/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[48, 380, 413, 415, 22, 21, 384],⟨areaIndex (3,8,9),true,(47933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[4, 3, 394, 15, 90, 26, 403],⟨areaIndex (1,7,8),true,(31617/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[338, 3, 72, 16, 429, 14, 427],⟨areaIndex (0,1,7),true,(202047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[339, 4, 73, 17, 6, 7],⟨areaIndex (3,4,7),false,(428677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[340, 5, 74, 18, 367, 390, 365],⟨areaIndex (4,7,9),false,(25357/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[341, 25, 395, 12, 432, 17, 430],⟨areaIndex (0,1,8),true,(15791/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[342, 26, 396, 13, 29, 36],⟨areaIndex (1,5,8),true,(47031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[54, 387, 93, 397, 15, 394, 9],⟨areaIndex (3,4,8),true,(77571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[55, 388, 94, 398, 37, 9],⟨areaIndex (3,5,8),true,(19949/125000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 389],⟨areaIndex (1,3,5),true,(4547/6250)⟩⟩, .regular ⟨.polynomial 25,[10, 390],⟨areaIndex (2,3,5),true,(4547/6250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(4547/6250)⟩, ⟨areaIndex (1,3,5),true,(4547/6250)⟩, ⟨areaIndex (3,5,8),true,(19949/125000)⟩,
   ⟨areaIndex (3,4,8),true,(77571/500000)⟩, ⟨areaIndex (1,5,8),true,(47031/500000)⟩, ⟨areaIndex (0,1,8),true,(15791/125000)⟩,
   ⟨areaIndex (4,7,9),false,(25357/50000)⟩, ⟨areaIndex (3,4,7),false,(428677/1000000)⟩, ⟨areaIndex (0,1,7),true,(202047/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31617/250000)⟩, ⟨areaIndex (3,8,9),true,(47933/500000)⟩, ⟨areaIndex (3,7,8),true,(12767/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[8, 423, 28],⟨areaIndex (0,1,9),true,(81979/200000)⟩⟩, .regular ⟨.polynomial 28,[386, 9, 424],⟨areaIndex (1,7,9),false,(210501/500000)⟩⟩,
   .regular ⟨.polynomial 29,[432, 430, 5],⟨areaIndex (0,3,4),true,(170571/500000)⟩⟩, .regular ⟨.polynomial 31,[419, 12, 14],⟨areaIndex (1,3,8),true,(173569/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 13, 395],⟨areaIndex (1,5,7),true,(31353/100000)⟩⟩, .regular ⟨.polynomial 51,[30, 409, 18],⟨areaIndex (2,3,4),true,(75661/200000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 401, 36, 403, 13],⟨areaIndex (0,3,9),true,(10071/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 404, 413, 405, 21],⟨areaIndex (3,5,9),true,(53021/500000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 10, 9, 409, 355],⟨areaIndex (1,5,8),true,(94063/1000000)⟩⟩, .regular ⟨.polynomial 52,[26, 1, 97, 407, 356],⟨areaIndex (4,5,9),true,(104611/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 401, 411, 22, 68],⟨areaIndex (3,5,8),true,(79797/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 434, 3, 37, 417, 438, 384],⟨areaIndex (0,3,7),true,(123083/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(123083/1000000)⟩, ⟨areaIndex (3,5,8),true,(79797/500000)⟩, ⟨areaIndex (4,5,9),true,(104611/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94063/1000000)⟩, ⟨areaIndex (3,5,9),true,(53021/500000)⟩, ⟨areaIndex (0,3,9),true,(10071/100000)⟩,
   ⟨areaIndex (2,3,4),true,(75661/200000)⟩, ⟨areaIndex (1,5,7),true,(31353/100000)⟩, ⟨areaIndex (1,3,8),true,(173569/500000)⟩,
   ⟨areaIndex (0,3,4),true,(170571/500000)⟩, ⟨areaIndex (1,7,9),false,(210501/500000)⟩, ⟨areaIndex (0,1,9),true,(81979/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 36,[433, 438, 12, 17, 46, 442, 390],⟨areaIndex (0,2,8),true,(55973/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 432, 101, 429, 419, 8, 360],⟨areaIndex (1,7,9),true,(114849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[444, 102, 24, 30, 7, 415, 361],⟨areaIndex (0,8,9),true,(95373/1000000)⟩⟩, .regular ⟨.polynomial 38,[451, 113, 35, 434, 14, 96, 391],⟨areaIndex (0,2,7),true,(17391/100000)⟩⟩,
   .regular ⟨.polynomial 39,[50, 411, 104, 432, 434, 28, 392],⟨areaIndex (2,3,7),true,(4017/40000)⟩⟩, .regular ⟨.polynomial 47,[438, 410, 17, 430, 51, 20, 395],⟨areaIndex (2,4,8),true,(94401/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 441, 15, 116, 40, 413, 402],⟨areaIndex (4,7,9),true,(5227/40000)⟩⟩, .regular ⟨.polynomial 17,[27, 7, 435],⟨areaIndex (0,1,3),true,(41813/100000)⟩⟩,
   .regular ⟨.polynomial 54,[405, 443, 6],⟨areaIndex (0,1,7),false,(2541/5000)⟩⟩, .regular ⟨.polynomial 50,[8, 449, 3],⟨areaIndex (0,2,4),true,(299347/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 445, 120],⟨areaIndex (0,2,9),true,(416971/1000000)⟩⟩, .regular ⟨.polynomial 19,[453, 449, 12],⟨areaIndex (0,3,5),true,(172797/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(172797/500000)⟩, ⟨areaIndex (0,2,9),true,(416971/1000000)⟩, ⟨areaIndex (0,2,4),true,(299347/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(2541/5000)⟩, ⟨areaIndex (0,1,3),true,(41813/100000)⟩, ⟨areaIndex (4,7,9),true,(5227/40000)⟩,
   ⟨areaIndex (2,4,8),true,(94401/1000000)⟩, ⟨areaIndex (2,3,7),true,(4017/40000)⟩, ⟨areaIndex (0,2,7),true,(17391/100000)⟩,
   ⟨areaIndex (0,8,9),true,(95373/1000000)⟩, ⟨areaIndex (1,7,9),true,(114849/1000000)⟩, ⟨areaIndex (0,2,8),true,(55973/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[450, 9, 66],⟨areaIndex (0,5,9),true,(82763/250000)⟩⟩, .regular ⟨.polynomial 55,[438, 16, 418],⟨areaIndex (1,4,5),true,(280063/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 35, 417],⟨areaIndex (1,5,7),true,(313531/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 431, 40],⟨areaIndex (2,3,4),true,(189153/500000)⟩⟩,
   .regular ⟨.polynomial 56,[375, 11, 109],⟨areaIndex (3,5,7),false,(100457/200000)⟩⟩, .regular ⟨.polynomial 41,[12, 126, 40],⟨areaIndex (2,3,8),true,(69277/200000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 431, 423],⟨areaIndex (2,4,5),true,(280401/1000000)⟩⟩, .regular ⟨.polynomial 57,[435, 129, 12],⟨areaIndex (2,4,9),true,(46717/125000)⟩⟩,
   .regular ⟨.polynomial 23,[32],⟨areaIndex (3,4,5),false,(1703/6250)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[416, 132, 457, 18, 31, 6, 431],⟨areaIndex (3,4,7),true,(184887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[417, 133, 458, 19, 11, 35, 27],⟨areaIndex (3,5,7),true,(241121/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(241121/1000000)⟩, ⟨areaIndex (3,4,7),true,(184887/1000000)⟩, ⟨areaIndex (2,3,4),false,(719599/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(1703/6250)⟩, ⟨areaIndex (2,4,9),true,(46717/125000)⟩, ⟨areaIndex (2,4,5),true,(280401/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(69277/200000)⟩, ⟨areaIndex (3,5,7),false,(100457/200000)⟩, ⟨areaIndex (2,3,4),true,(189153/500000)⟩,
   ⟨areaIndex (1,5,7),true,(313531/1000000)⟩, ⟨areaIndex (1,4,5),true,(280063/1000000)⟩, ⟨areaIndex (0,5,9),true,(82763/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[418, 134, 459, 20, 466, 6, 46],⟨areaIndex (3,7,8),true,(127673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[419, 135, 460, 21, 12, 125],⟨areaIndex (5,7,9),true,(10341/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[419, 27, 464, 468, 461, 433, 0],⟨areaIndex (7,8,9),true,(100673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[417, 3, 12, 455, 417],⟨areaIndex (1,5,7),false,(656031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[0, 431, 49, 31, 426, 19],⟨areaIndex (0,1,8),false,(13849/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 6, 445, 24, 141, 37, 454],⟨areaIndex (1,7,8),true,(12647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[389, 6, 123, 25, 480, 22, 478],⟨areaIndex (0,1,7),true,(101039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[390, 7, 124, 26, 9, 10],⟨areaIndex (3,4,7),false,(17147/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[391, 33, 445, 14, 482, 24, 480],⟨areaIndex (0,1,8),true,(126337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[103, 436, 142, 446, 22, 425, 468],⟨areaIndex (0,8,9),false,(100957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[104, 437, 143, 447, 464, 422, 44],⟨areaIndex (1,8,9),false,(353701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[105, 438, 144, 448, 19, 445, 12],⟨areaIndex (3,4,8),true,(77573/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(77573/500000)⟩, ⟨areaIndex (1,8,9),false,(353701/500000)⟩, ⟨areaIndex (0,8,9),false,(100957/200000)⟩,
   ⟨areaIndex (0,1,8),true,(126337/1000000)⟩, ⟨areaIndex (3,4,7),false,(17147/40000)⟩, ⟨areaIndex (0,1,7),true,(101039/500000)⟩,
   ⟨areaIndex (1,7,8),true,(12647/100000)⟩, ⟨areaIndex (0,1,8),false,(13849/31250)⟩, ⟨areaIndex (1,5,7),false,(656031/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(100673/1000000)⟩, ⟨areaIndex (5,7,9),true,(10341/62500)⟩, ⟨areaIndex (3,7,8),true,(127673/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[106, 439, 145, 449, 16, 38, 29],⟨areaIndex (4,8,9),true,(76623/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 440],⟨areaIndex (1,3,5),true,(727523/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 441],⟨areaIndex (2,3,5),true,(727523/1000000)⟩⟩, .regular ⟨.polynomial 26,[442, 12],⟨areaIndex (2,5,9),true,(700523/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 480, 465],⟨areaIndex (0,1,4),true,(312337/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 476, 39],⟨areaIndex (0,1,9),true,(409927/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[484, 482, 6],⟨areaIndex (0,3,4),true,(170573/500000)⟩⟩, .regular ⟨.polynomial 58,[483, 40, 6],⟨areaIndex (0,4,9),true,(341619/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[472, 14, 19],⟨areaIndex (1,3,8),true,(347143/1000000)⟩⟩, .regular ⟨.polynomial 32,[48, 15, 448],⟨areaIndex (1,5,7),true,(313533/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 462, 23],⟨areaIndex (2,3,4),true,(47289/125000)⟩⟩, .regular ⟨.polynomial 59,[42, 156, 22],⟨areaIndex (2,3,8),true,(86597/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(86597/250000)⟩, ⟨areaIndex (2,3,4),true,(47289/125000)⟩, ⟨areaIndex (1,5,7),true,(313533/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(347143/1000000)⟩, ⟨areaIndex (0,4,9),true,(341619/1000000)⟩, ⟨areaIndex (0,3,4),true,(170573/500000)⟩,
   ⟨areaIndex (0,1,9),true,(409927/1000000)⟩, ⟨areaIndex (0,1,4),true,(312337/1000000)⟩, ⟨areaIndex (2,5,9),true,(700523/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(727523/1000000)⟩, ⟨areaIndex (1,3,5),true,(727523/1000000)⟩, ⟨areaIndex (4,8,9),true,(76623/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[5, 455, 48, 457, 16],⟨areaIndex (0,3,9),true,(100713/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 458, 467, 459, 27],⟨areaIndex (3,5,9),true,(106043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 453, 463, 26, 120],⟨areaIndex (3,5,8),true,(31919/200000)⟩⟩, .regular ⟨.polynomial 9,[12, 486, 1, 47, 469, 490, 436],⟨areaIndex (0,3,7),true,(123087/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[484, 487, 468, 10, 483, 8, 446],⟨areaIndex (1,4,7),true,(56587/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 484, 13, 481, 471, 7, 412],⟨areaIndex (1,7,9),true,(2297/20000)⟩⟩,
   .regular ⟨.polynomial 38,[502, 164, 41, 485, 12, 147, 442],⟨areaIndex (0,2,7),true,(1087/6250)⟩⟩, .regular ⟨.polynomial 47,[488, 460, 16, 480, 101, 19, 445],⟨areaIndex (2,4,8),true,(47201/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 491, 13, 166, 46, 463, 452],⟨areaIndex (4,7,9),true,(130679/1000000)⟩⟩, .regular ⟨.polynomial 17,[26, 5, 485],⟨areaIndex (0,1,3),true,(83633/200000)⟩⟩,
   .regular ⟨.polynomial 54,[455, 493, 4],⟨areaIndex (0,1,7),false,(508199/1000000)⟩⟩, .regular ⟨.polynomial 54,[28, 494, 5],⟨areaIndex (0,1,9),true,(51241/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(51241/125000)⟩, ⟨areaIndex (0,1,7),false,(508199/1000000)⟩, ⟨areaIndex (0,1,3),true,(83633/200000)⟩,
   ⟨areaIndex (4,7,9),true,(130679/1000000)⟩, ⟨areaIndex (2,4,8),true,(47201/500000)⟩, ⟨areaIndex (0,2,7),true,(1087/6250)⟩,
   ⟨areaIndex (1,7,9),true,(2297/20000)⟩, ⟨areaIndex (1,4,7),true,(56587/500000)⟩, ⟨areaIndex (0,3,7),true,(123087/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(31919/200000)⟩, ⟨areaIndex (3,5,9),true,(106043/1000000)⟩, ⟨areaIndex (0,3,9),true,(100713/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[5, 495, 170],⟨areaIndex (0,2,9),true,(416981/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 455, 496],⟨areaIndex (2,7,9),false,(10677/25000)⟩⟩,
   .regular ⟨.polynomial 19,[504, 500, 11],⟨areaIndex (0,3,5),true,(69119/200000)⟩⟩, .regular ⟨.polynomial 61,[491, 10, 40],⟨areaIndex (1,3,4),true,(391061/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 477, 469],⟨areaIndex (2,4,5),true,(140201/500000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (3,4,5),false,(272477/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (2,4,5),false,(77711/125000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(359799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[462, 178, 503, 13, 25, 21, 477],⟨areaIndex (3,4,7),true,(184889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[463, 179, 504, 14, 6, 30, 19],⟨areaIndex (3,5,7),true,(120561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,3, false⟩,[460, 0, 24, 498, 470, 7],⟨areaIndex (0,3,7),false,(441083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[461, 1, 25, 499, 461],⟨areaIndex (1,5,7),false,(65603/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(65603/100000)⟩, ⟨areaIndex (0,3,7),false,(441083/1000000)⟩, ⟨areaIndex (3,5,7),true,(120561/500000)⟩,
   ⟨areaIndex (3,4,7),true,(184889/1000000)⟩, ⟨areaIndex (2,3,4),false,(359799/500000)⟩, ⟨areaIndex (2,4,5),false,(77711/125000)⟩,
   ⟨areaIndex (3,4,5),false,(272477/1000000)⟩, ⟨areaIndex (2,4,5),true,(140201/500000)⟩, ⟨areaIndex (1,3,4),true,(391061/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(69119/200000)⟩, ⟨areaIndex (2,7,9),false,(10677/25000)⟩, ⟨areaIndex (0,2,9),true,(416981/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,8, false⟩,[37, 45, 18, 42, 43, 38],⟨areaIndex (0,7,8),false,(207031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 4, 489, 68, 185, 28, 498],⟨areaIndex (1,7,8),true,(126471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[433, 4, 167, 69, 524, 16, 522],⟨areaIndex (0,1,7),true,(202089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[434, 5, 168, 70, 7, 10],⟨areaIndex (2,4,7),false,(208787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[435, 6, 169, 71, 9, 10],⟨areaIndex (4,5,7),false,(435697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[436, 26, 490, 29, 9, 11],⟨areaIndex (3,4,8),false,(29691/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[148, 481, 187, 491, 31, 488, 9],⟨areaIndex (3,4,8),true,(38787/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[149, 482, 188, 492, 3, 2],⟨areaIndex (4,7,8),false,(180463/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(180463/500000)⟩, ⟨areaIndex (3,4,8),true,(38787/250000)⟩, ⟨areaIndex (3,4,8),false,(29691/62500)⟩,
   ⟨areaIndex (4,5,7),false,(435697/1000000)⟩, ⟨areaIndex (2,4,7),false,(208787/500000)⟩, ⟨areaIndex (0,1,7),true,(202089/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(126471/1000000)⟩, ⟨areaIndex (0,7,8),false,(207031/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(31227272711/62500000000)⟩, ⟨areaIndex (0,1,3),true,(83633/200000)⟩,
   ⟨areaIndex (0,1,3),false,(401700169529/500000000000)⟩, ⟨areaIndex (0,1,4),true,(312337/1000000)⟩, ⟨areaIndex (0,1,4),false,(356155052563/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(202089/1000000)⟩, ⟨areaIndex (0,1,7),false,(508199/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(51241/125000)⟩, ⟨areaIndex (0,1,9),false,(56209838991053/78500000000000)⟩, ⟨areaIndex (0,2,5),true,(62529/500000)⟩,
   ⟨areaIndex (0,2,5),false,(23859214239/31250000000)⟩, ⟨areaIndex (0,2,7),true,(1087/6250)⟩, ⟨areaIndex (0,2,7),false,(450939/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(146551/250000)⟩, ⟨areaIndex (0,2,9),true,(416981/1000000)⟩, ⟨areaIndex (0,3,4),true,(170573/500000)⟩,
   ⟨areaIndex (0,3,7),true,(123087/1000000)⟩, ⟨areaIndex (0,3,7),false,(441083/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(100713/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(341619/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(243467/500000)⟩,
   ⟨areaIndex (0,5,9),true,(82763/250000)⟩, ⟨areaIndex (0,5,9),false,(54887/62500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(207031/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(13829/125000)⟩, ⟨areaIndex (1,2,5),false,(95437/125000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(391061/1000000)⟩, ⟨areaIndex (1,3,5),true,(727523/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(495075743/500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(347143/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(280063/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(313533/1000000)⟩, ⟨areaIndex (1,5,7),false,(65603/100000)⟩, ⟨areaIndex (1,5,9),false,(76495827401/78500000000)⟩,
   ⟨areaIndex (1,7,8),true,(126471/1000000)⟩, ⟨areaIndex (1,7,9),true,(2297/20000)⟩, ⟨areaIndex (2,3,4),true,(47289/125000)⟩,
   ⟨areaIndex (2,3,4),false,(359799/500000)⟩, ⟨areaIndex (2,3,5),true,(727523/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,5),true,(140201/500000)⟩, ⟨areaIndex (2,5,7),true,(30429/100000)⟩, ⟨areaIndex (2,5,7),false,(564453/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(353163/1000000)⟩, ⟨areaIndex (2,5,9),true,(700523/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,7,8),true,(11829/100000)⟩, ⟨areaIndex (2,7,8),false,(378453/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(150061/1000000)⟩, ⟨areaIndex (2,7,9),false,(10677/25000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(38787/250000)⟩, ⟨areaIndex (3,4,8),false,(29691/62500)⟩, ⟨areaIndex (3,5,7),false,(100457/200000)⟩,
   ⟨areaIndex (3,7,8),true,(127673/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(180463/500000)⟩, ⟨areaIndex (4,7,9),true,(130679/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(25357/50000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(10341/62500)⟩,
   ⟨areaIndex (5,7,9),false,(113991/250000)⟩]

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage2
