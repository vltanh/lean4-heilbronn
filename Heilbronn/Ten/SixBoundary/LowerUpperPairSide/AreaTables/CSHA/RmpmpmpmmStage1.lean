module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((129939/1000000),(148281/500000)), ((106889/1000000),(421133/1000000)), ((94657/200000),(822581/1000000)), ((632423/1000000),(907/1000)), ((81423/500000),(421133/1000000)), ((823939/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((457909/1000000),(103999/125000)), ((32481/100000),(163277/250000)), ((28197/125000),(54529/100000)), ((229679/500000),(153527/200000)), ((870053/1000000),(1)), ((70691/200000),(157/250))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(22395444841/40000000000)⟩, ⟨areaIndex (2,5,9),false,(41196899/50000000)⟩, ⟨areaIndex (2,4,9),false,(180417673/250000000)⟩,
   ⟨areaIndex (2,4,5),false,(61476542041/125000000000)⟩, ⟨areaIndex (2,3,9),false,(11662418187/40000000000)⟩, ⟨areaIndex (2,3,5),false,(191196899/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(240059323/250000000)⟩, ⟨areaIndex (1,4,9),false,(174666543713/200000000000)⟩, ⟨areaIndex (1,3,8),false,(124345753709/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990059323/1000000000)⟩, ⟨areaIndex (1,3,4),false,(857722506189/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(178923/250000)⟩,
   ⟨areaIndex (0,5,9),false,(870061/1000000)⟩, ⟨areaIndex (0,4,9),false,(104207789183/125000000000)⟩, ⟨areaIndex (0,3,4),false,(98529186317/125000000000)⟩,
   ⟨areaIndex (0,1,9),false,(218070739627/500000000000)⟩, ⟨areaIndex (0,1,5),false,(366411399113/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(276818793127/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(53912993563/125000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(152994154623/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(185821323093/250000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(527377/1000000)⟩, ⟨areaIndex (0,3,4),true,(223181206873/500000000000)⟩, ⟨areaIndex (0,2,9),true,(218840586827/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(49919924689/200000000000)⟩, ⟨areaIndex (0,2,4),true,(190610294641/500000000000)⟩, ⟨areaIndex (0,1,9),true,(136945218491/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(114159996623/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (22395444841/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (41196899/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (180417673/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (61476542041/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (11662418187/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191196899/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (240059323/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (174666543713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (124345753709/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990059323/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (857722506189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (178923/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (870061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (104207789183/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98529186317/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (218070739627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (366411399113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (276818793127/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (53912993563/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (152994154623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (185821323093/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (527377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (223181206873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (218840586827/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (49919924689/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (190610294641/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (136945218491/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (114159996623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 9 1 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 4 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 5 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 0 1 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 1 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 7 0 4 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 4 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 1 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 4 3 5 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 4 5 7 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,5,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,5,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .fan (1,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 7 1 2 4 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 8 9 1 3 4 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,3,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 22],⟨areaIndex (3,7,8),false,(257873/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 51, 22],⟨areaIndex (0,4,7),false,(647663/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 52, 21],⟨areaIndex (0,5,7),false,(684061/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 31, 22],⟨areaIndex (2,5,7),false,(318969/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 44, 67, 51, 19],⟨areaIndex (1,2,5),true,(83907/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 35, 41, 40, 10],⟨areaIndex (2,4,9),true,(42531/125000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 50, 62, 52, 23],⟨areaIndex (3,4,7),true,(191557/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 51, 63, 52, 24],⟨areaIndex (3,5,7),true,(42689/200000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 34, 63, 35, 22],⟨areaIndex (3,5,9),true,(4757/50000)⟩⟩, .regular ⟨.polynomial 9,[51, 3, 50, 42, 20],⟨areaIndex (4,8,9),true,(67197/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 1, 40, 37, 15],⟨areaIndex (4,5,9),true,(95279/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 30, 41, 31, 7],⟨areaIndex (5,8,9),true,(11473/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(11473/100000)⟩, ⟨areaIndex (4,5,9),true,(95279/1000000)⟩, ⟨areaIndex (4,8,9),true,(67197/500000)⟩,
   ⟨areaIndex (3,5,9),true,(4757/50000)⟩, ⟨areaIndex (3,5,7),true,(42689/200000)⟩, ⟨areaIndex (3,4,7),true,(191557/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(42531/125000)⟩, ⟨areaIndex (1,2,5),true,(83907/500000)⟩, ⟨areaIndex (2,5,7),false,(318969/500000)⟩,
   ⟨areaIndex (0,5,7),false,(684061/1000000)⟩, ⟨areaIndex (0,4,7),false,(647663/1000000)⟩, ⟨areaIndex (3,7,8),false,(257873/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 30, 37, 32, 11],⟨areaIndex (5,7,9),true,(110517/1000000)⟩⟩, .regular ⟨.polynomial 13,[72, 0, 63, 43, 25],⟨areaIndex (2,7,9),true,(50989/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 3, 65, 40, 27],⟨areaIndex (3,5,9),true,(54653/500000)⟩⟩, .regular ⟨.polynomial 15,[62, 41, 56, 51, 17],⟨areaIndex (1,3,9),true,(50709/500000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 34, 2, 4, 16],⟨areaIndex (5,7,9),true,(68087/500000)⟩⟩, .regular ⟨.polynomial 17,[37, 69, 35, 71, 0, 70, 15],⟨areaIndex (5,8,9),true,(132561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 67, 51, 80, 60, 77, 31],⟨areaIndex (1,2,8),true,(66531/500000)⟩⟩, .regular ⟨.polynomial 19,[62, 68, 42, 81, 61, 70, 32],⟨areaIndex (1,5,8),true,(143899/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 4, 38, 66, 10, 64, 28],⟨areaIndex (4,7,9),true,(139083/1000000)⟩⟩, .regular ⟨.polynomial 21,[41, 5, 39, 66, 3, 65, 29],⟨areaIndex (5,7,9),true,(73091/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 86, 71, 65, 73, 64, 29],⟨areaIndex (0,5,8),true,(140107/1000000)⟩⟩, .regular ⟨.polynomial 23,[41, 84, 72, 57, 73, 56, 25],⟨areaIndex (0,7,8),true,(19413/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19413/200000)⟩, ⟨areaIndex (0,5,8),true,(140107/1000000)⟩, ⟨areaIndex (5,7,9),true,(73091/500000)⟩,
   ⟨areaIndex (4,7,9),true,(139083/1000000)⟩, ⟨areaIndex (1,5,8),true,(143899/1000000)⟩, ⟨areaIndex (1,2,8),true,(66531/500000)⟩,
   ⟨areaIndex (5,8,9),true,(132561/1000000)⟩, ⟨areaIndex (5,7,9),true,(68087/500000)⟩, ⟨areaIndex (1,3,9),true,(50709/500000)⟩,
   ⟨areaIndex (3,5,9),true,(54653/500000)⟩, ⟨areaIndex (2,7,9),true,(50989/500000)⟩, ⟨areaIndex (5,7,9),true,(110517/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[89, 56, 68, 84, 80, 19, 29],⟨areaIndex (0,1,7),true,(122031/1000000)⟩⟩, .regular ⟨.polynomial 25,[69, 55, 50, 20, 9, 57, 30],⟨areaIndex (1,7,9),true,(113437/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 51, 56, 70, 73, 18, 32],⟨areaIndex (2,3,7),true,(104139/1000000)⟩⟩, .regular ⟨.polynomial 27,[90, 17, 78, 69, 89, 50, 33],⟨areaIndex (0,4,8),true,(46747/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 6, 77, 52, 80, 48, 25],⟨areaIndex (4,8,9),true,(152261/1000000)⟩⟩, .regular ⟨.polynomial 29,[83, 47, 18, 5, 81, 49, 41],⟨areaIndex (4,7,8),true,(94751/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 48, 15, 59, 66, 50, 31],⟨areaIndex (3,7,8),true,(6323/62500)⟩⟩, .regular ⟨.polynomial 31,[6, 87, 75],⟨areaIndex (0,1,3),true,(308031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 82, 10],⟨areaIndex (0,5,7),false,(630879/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 83, 51],⟨areaIndex (0,8,9),true,(56613/200000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 76, 67],⟨areaIndex (1,2,4),true,(159531/500000)⟩⟩, .regular ⟨.polynomial 35,[77, 74, 5],⟨areaIndex (1,4,7),true,(280751/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(280751/1000000)⟩, ⟨areaIndex (1,2,4),true,(159531/500000)⟩, ⟨areaIndex (0,8,9),true,(56613/200000)⟩,
   ⟨areaIndex (0,5,7),false,(630879/1000000)⟩, ⟨areaIndex (0,1,3),true,(308031/1000000)⟩, ⟨areaIndex (3,7,8),true,(6323/62500)⟩,
   ⟨areaIndex (4,7,8),true,(94751/1000000)⟩, ⟨areaIndex (4,8,9),true,(152261/1000000)⟩, ⟨areaIndex (0,4,8),true,(46747/500000)⟩,
   ⟨areaIndex (2,3,7),true,(104139/1000000)⟩, ⟨areaIndex (1,7,9),true,(113437/1000000)⟩, ⟨areaIndex (0,1,7),true,(122031/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[16, 75, 56],⟨areaIndex (1,5,7),true,(329899/1000000)⟩⟩, .regular ⟨.polynomial 37,[76, 11, 55],⟨areaIndex (1,8,9),true,(299437/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [93, 55] ⟨areaIndex (1,3,9),true,(128007/1000000)⟩, .regular ⟨.polynomial 39,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[57, 84, 96, 15, 104, 50],⟨areaIndex (1,4,7),false,(275193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[58, 85, 97, 16, 104, 50],⟨areaIndex (1,5,7),false,(320909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[59, 86, 98, 17, 102, 37, 2],⟨areaIndex (2,5,7),false,(66521/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[56, 14, 9, 15, 109, 8, 90],⟨areaIndex (1,2,8),true,(169757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 64, 20, 21, 96, 33, 23],⟨areaIndex (4,8,9),true,(96633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[55, 38, 9, 89, 6, 86],⟨areaIndex (1,7,9),true,(117147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 38, 9, 90, 93, 82, 76],⟨areaIndex (2,7,9),true,(74727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[54, 2, 9, 89, 110, 101, 98],⟨areaIndex (0,5,8),true,(156999/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156999/1000000)⟩, ⟨areaIndex (2,7,9),true,(74727/500000)⟩, ⟨areaIndex (1,7,9),true,(117147/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(96633/500000)⟩, ⟨areaIndex (1,2,8),true,(169757/1000000)⟩, ⟨areaIndex (2,5,7),false,(66521/125000)⟩,
   ⟨areaIndex (1,5,7),false,(320909/500000)⟩, ⟨areaIndex (1,4,7),false,(275193/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(128007/1000000)⟩, ⟨areaIndex (1,8,9),true,(299437/1000000)⟩, ⟨areaIndex (1,5,7),true,(329899/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[55, 3, 10, 90, 55],⟨areaIndex (1,8,9),false,(587067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 69, 88, 29, 95, 76, 42],⟨areaIndex (3,4,8),true,(101091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[8, 70, 89, 30, 95, 42],⟨areaIndex (3,5,8),true,(77779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 69, 5, 90, 97, 1, 77],⟨areaIndex (3,4,7),true,(104997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 70, 6, 91, 97, 1, 37],⟨areaIndex (3,5,7),true,(218967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 0, 85, 26, 119, 21, 116],⟨areaIndex (0,1,7),true,(31829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 74, 83, 85, 91, 1],⟨areaIndex (3,5,8),true,(159547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 75, 84, 86, 85, 33],⟨areaIndex (5,8,9),true,(146827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[57, 34, 9, 88, 57],⟨areaIndex (5,7,9),false,(98871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[57, 75, 10, 86, 94, 2, 42],⟨areaIndex (3,5,7),true,(219837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[58, 76, 11, 87, 88, 2],⟨areaIndex (5,7,9),true,(15447/100000)⟩⟩, .regular ⟨.polynomial 40,[29, 77],⟨areaIndex (0,4,9),true,(694601/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(694601/1000000)⟩, ⟨areaIndex (5,7,9),true,(15447/100000)⟩, ⟨areaIndex (3,5,7),true,(219837/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(98871/250000)⟩, ⟨areaIndex (5,8,9),true,(146827/1000000)⟩, ⟨areaIndex (3,5,8),true,(159547/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31829/200000)⟩, ⟨areaIndex (3,5,7),true,(218967/1000000)⟩, ⟨areaIndex (3,4,7),true,(104997/500000)⟩,
   ⟨areaIndex (3,5,8),true,(77779/500000)⟩, ⟨areaIndex (3,4,8),true,(101091/500000)⟩, ⟨areaIndex (1,8,9),false,(587067/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[29, 30],⟨areaIndex (1,3,4),true,(702769/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 79],⟨areaIndex (1,4,9),true,(694601/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 82],⟨areaIndex (2,3,5),true,(350509/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 119, 107],⟨areaIndex (0,1,3),true,(69029/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 40, 84],⟨areaIndex (0,5,7),true,(43383/125000)⟩⟩, .regular ⟨.polynomial 45,[21, 107, 98],⟨areaIndex (1,2,4),true,(355757/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[76, 108, 16],⟨areaIndex (1,3,8),false,(562541/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 20, 8],⟨areaIndex (2,5,7),false,(260007/500000)⟩⟩,
   .regular ⟨.polynomial 47,[112, 6, 29, 32, 78],⟨areaIndex (1,7,9),true,(29303/250000)⟩⟩, .regular ⟨.polynomial 10,[104, 54, 99, 96, 29],⟨areaIndex (4,5,9),true,(104783/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 11, 100, 90, 2],⟨areaIndex (5,8,9),true,(151741/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 89, 121, 91, 14],⟨areaIndex (0,7,8),true,(103483/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(103483/1000000)⟩, ⟨areaIndex (5,8,9),true,(151741/1000000)⟩, ⟨areaIndex (4,5,9),true,(104783/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(29303/250000)⟩, ⟨areaIndex (2,5,7),false,(260007/500000)⟩, ⟨areaIndex (1,3,8),false,(562541/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(355757/1000000)⟩, ⟨areaIndex (0,5,7),true,(43383/125000)⟩, ⟨areaIndex (0,1,3),true,(69029/200000)⟩,
   ⟨areaIndex (2,3,5),true,(350509/500000)⟩, ⟨areaIndex (1,4,9),true,(694601/1000000)⟩, ⟨areaIndex (1,3,4),true,(702769/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[35, 90, 3, 92, 15],⟨areaIndex (1,7,8),true,(5257/50000)⟩⟩, .regular ⟨.polynomial 50,[105, 91, 26, 93, 16],⟨areaIndex (2,7,8),true,(100753/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 4, 125, 100, 87],⟨areaIndex (3,5,9),true,(112487/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 141, 105, 11, 79, 91, 35],⟨areaIndex (0,1,9),true,(157839/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[119, 42, 99, 0, 118, 127, 89],⟨areaIndex (1,5,8),true,(5879/40000)⟩⟩, .regular ⟨.polynomial 20,[47, 38, 95, 16, 32, 121, 10],⟨areaIndex (4,7,9),true,(84847/500000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 39, 96, 123, 7, 122, 11],⟨areaIndex (5,7,9),true,(169129/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 121, 99, 18, 48, 122, 38],⟨areaIndex (3,5,8),true,(184017/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[100, 18, 98, 123, 1, 122, 39],⟨areaIndex (5,8,9),true,(85899/500000)⟩⟩, .regular ⟨.polynomial 25,[125, 111, 106, 76, 42, 113, 41],⟨areaIndex (1,7,9),true,(63871/500000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 107, 112, 126, 129, 24, 88],⟨areaIndex (2,3,7),true,(104759/1000000)⟩⟩, .regular ⟨.polynomial 27,[146, 38, 134, 125, 7, 106, 89],⟨areaIndex (0,4,8),true,(101219/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(101219/1000000)⟩, ⟨areaIndex (2,3,7),true,(104759/1000000)⟩, ⟨areaIndex (1,7,9),true,(63871/500000)⟩,
   ⟨areaIndex (5,8,9),true,(85899/500000)⟩, ⟨areaIndex (3,5,8),true,(184017/1000000)⟩, ⟨areaIndex (5,7,9),true,(169129/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(84847/500000)⟩, ⟨areaIndex (1,5,8),true,(5879/40000)⟩, ⟨areaIndex (0,1,9),true,(157839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(112487/1000000)⟩, ⟨areaIndex (2,7,8),true,(100753/1000000)⟩, ⟨areaIndex (1,7,8),true,(5257/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[138, 102, 14, 12, 24, 104, 96],⟨areaIndex (4,7,8),true,(12081/125000)⟩⟩, .regular ⟨.polynomial 30,[22, 103, 10, 11, 121, 105, 86],⟨areaIndex (3,7,8),true,(51689/500000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 14, 106],⟨areaIndex (0,5,7),true,(176741/500000)⟩⟩, .regular ⟨.polynomial 32,[99, 137, 8],⟨areaIndex (0,5,7),false,(151983/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 138, 106],⟨areaIndex (0,8,9),true,(289483/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 16, 109],⟨areaIndex (1,5,7),true,(69023/200000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 8, 108],⟨areaIndex (1,8,9),true,(162941/500000)⟩⟩, .regular ⟨.polynomial 55,[122, 17, 111],⟨areaIndex (2,5,7),true,(286753/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 93, 45],⟨areaIndex (5,7,9),false,(387731/1000000)⟩⟩, .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [27, 96] ⟨areaIndex (1,2,5),true,(7389/40000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[107, 49, 5, 10, 160, 28, 141],⟨areaIndex (1,2,8),true,(2303/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 115, 23, 47, 35, 25, 17],⟨areaIndex (4,8,9),true,(8471/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8471/40000)⟩, ⟨areaIndex (1,2,8),true,(2303/12500)⟩, ⟨areaIndex (1,2,5),true,(7389/40000)⟩,
   ⟨areaIndex (5,7,9),false,(387731/1000000)⟩, ⟨areaIndex (2,5,7),true,(286753/1000000)⟩, ⟨areaIndex (1,8,9),true,(162941/500000)⟩,
   ⟨areaIndex (1,5,7),true,(69023/200000)⟩, ⟨areaIndex (0,8,9),true,(289483/1000000)⟩, ⟨areaIndex (0,5,7),false,(151983/250000)⟩,
   ⟨areaIndex (0,5,7),true,(176741/500000)⟩, ⟨areaIndex (3,7,8),true,(51689/500000)⟩, ⟨areaIndex (4,7,8),true,(12081/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[103, 0, 5, 138, 106, 57],⟨areaIndex (1,3,8),false,(136191/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[104, 1, 6, 139, 104],⟨areaIndex (1,8,9),false,(284279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[56, 118, 25, 21, 37, 125, 46],⟨areaIndex (3,4,8),true,(208147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 117, 17, 26, 38, 0, 125],⟨areaIndex (3,4,7),true,(218611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 118, 18, 27, 145, 20, 25],⟨areaIndex (3,5,7),true,(115869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 0, 9, 18, 167, 37, 164],⟨areaIndex (0,1,7),true,(172717/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 120],⟨areaIndex (0,4,9),true,(348249/500000)⟩⟩, .regular ⟨.polynomial 0,[17, 18],⟨areaIndex (1,3,4),true,(176719/250000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 122],⟨areaIndex (1,4,9),true,(348249/500000)⟩⟩, .regular ⟨.polynomial 42,[19, 125],⟨areaIndex (2,3,5),true,(175807/250000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 162, 150],⟨areaIndex (0,1,3),true,(358717/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 149, 140],⟨areaIndex (1,2,4),true,(1157/3125)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1157/3125)⟩, ⟨areaIndex (0,1,3),true,(358717/1000000)⟩, ⟨areaIndex (2,3,5),true,(175807/250000)⟩,
   ⟨areaIndex (1,4,9),true,(348249/500000)⟩, ⟨areaIndex (1,3,4),true,(176719/250000)⟩, ⟨areaIndex (0,4,9),true,(348249/500000)⟩,
   ⟨areaIndex (0,1,7),true,(172717/1000000)⟩, ⟨areaIndex (3,5,7),true,(115869/500000)⟩, ⟨areaIndex (3,4,7),true,(218611/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(208147/1000000)⟩, ⟨areaIndex (1,8,9),false,(284279/500000)⟩, ⟨areaIndex (1,3,8),false,(136191/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 58,[118, 152, 8],⟨areaIndex (1,4,7),false,(8533/15625)⟩⟩, .regular ⟨.polynomial 10,[144, 34, 139, 136, 69],⟨areaIndex (4,5,9),true,(105761/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 128, 160, 130, 17],⟨areaIndex (0,7,8),true,(107091/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 129, 29, 131, 18],⟨areaIndex (1,7,8),true,(56709/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 130, 65, 132, 19],⟨areaIndex (2,7,8),true,(104627/1000000)⟩⟩, .regular ⟨.polynomial 14,[168, 3, 164, 139, 126],⟨areaIndex (3,5,9),true,(56407/500000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 180, 144, 7, 118, 130, 74],⟨areaIndex (0,1,9),true,(84129/500000)⟩⟩, .regular ⟨.polynomial 19,[158, 26, 138, 0, 157, 166, 128],⟨areaIndex (1,5,8),true,(37329/250000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 77, 134, 12, 20, 160, 19],⟨areaIndex (4,7,9),true,(89769/500000)⟩⟩, .regular ⟨.polynomial 21,[137, 78, 135, 162, 36, 161, 20],⟨areaIndex (5,7,9),true,(22259/125000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 160, 138, 14, 32, 161, 9],⟨areaIndex (3,5,8),true,(94401/500000)⟩⟩, .regular ⟨.polynomial 53,[139, 14, 137, 162, 1, 161, 10],⟨areaIndex (5,8,9),true,(43747/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(43747/250000)⟩, ⟨areaIndex (3,5,8),true,(94401/500000)⟩, ⟨areaIndex (5,7,9),true,(22259/125000)⟩,
   ⟨areaIndex (4,7,9),true,(89769/500000)⟩, ⟨areaIndex (1,5,8),true,(37329/250000)⟩, ⟨areaIndex (0,1,9),true,(84129/500000)⟩,
   ⟨areaIndex (3,5,9),true,(56407/500000)⟩, ⟨areaIndex (2,7,8),true,(104627/1000000)⟩, ⟨areaIndex (1,7,8),true,(56709/500000)⟩,
   ⟨areaIndex (0,7,8),true,(107091/1000000)⟩, ⟨areaIndex (4,5,9),true,(105761/1000000)⟩, ⟨areaIndex (1,4,7),false,(8533/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[164, 150, 145, 26, 81, 28, 80],⟨areaIndex (1,7,9),true,(13057/100000)⟩⟩, .regular ⟨.polynomial 26,[27, 146, 151, 165, 168, 20, 127],⟨areaIndex (2,3,7),true,(107549/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[185, 26, 173, 164, 7, 145, 128],⟨areaIndex (0,4,8),true,(104021/1000000)⟩⟩, .regular ⟨.polynomial 29,[177, 141, 13, 12, 20, 143, 135],⟨areaIndex (4,7,8),true,(48703/500000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 142, 10, 11, 160, 144, 125],⟨areaIndex (3,7,8),true,(104197/1000000)⟩⟩, .regular ⟨.polynomial 54,[77, 14, 145],⟨areaIndex (0,5,7),true,(35709/100000)⟩⟩,
   .regular ⟨.polynomial 32,[138, 176, 8],⟨areaIndex (0,5,7),false,(598989/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 177, 145],⟨areaIndex (0,8,9),true,(293091/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 16, 148],⟨areaIndex (1,5,7),true,(177867/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 8, 147],⟨areaIndex (1,8,9),true,(84247/250000)⟩⟩,
   .regular ⟨.polynomial 59,[164, 83, 13],⟨areaIndex (2,4,9),true,(52749/125000)⟩⟩, .regular ⟨.polynomial 55,[162, 18, 151],⟨areaIndex (2,5,7),true,(290627/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(290627/1000000)⟩, ⟨areaIndex (2,4,9),true,(52749/125000)⟩, ⟨areaIndex (1,8,9),true,(84247/250000)⟩,
   ⟨areaIndex (1,5,7),true,(177867/500000)⟩, ⟨areaIndex (0,8,9),true,(293091/1000000)⟩, ⟨areaIndex (0,5,7),false,(598989/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(35709/100000)⟩, ⟨areaIndex (3,7,8),true,(104197/1000000)⟩, ⟨areaIndex (4,7,8),true,(48703/500000)⟩,
   ⟨areaIndex (0,4,8),true,(104021/1000000)⟩, ⟨areaIndex (2,3,7),true,(107549/1000000)⟩, ⟨areaIndex (1,7,9),true,(13057/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[0, 133, 85],⟨areaIndex (5,7,9),false,(383857/1000000)⟩⟩, .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [25, 136] ⟨areaIndex (1,2,5),true,(38449/200000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[147, 38, 6, 11, 200, 26, 181],⟨areaIndex (1,2,8),true,(190469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 155, 24, 87, 32, 25, 18],⟨areaIndex (4,8,9),true,(216817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[143, 0, 6, 178, 146, 97],⟨areaIndex (1,3,8),false,(134953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[144, 1, 7, 179, 144],⟨areaIndex (1,8,9),false,(140879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[96, 158, 26, 22, 34, 165, 38],⟨areaIndex (3,4,8),true,(211173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 157, 18, 27, 35, 0, 165],⟨areaIndex (3,4,7),true,(55423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 158, 19, 28, 185, 21, 26],⟨areaIndex (3,5,7),true,(23447/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[101, 0, 9, 19, 207, 34, 204],⟨areaIndex (0,1,7),true,(89071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 160],⟨areaIndex (0,4,9),true,(87157/125000)⟩⟩, .regular ⟨.polynomial 0,[18, 19],⟨areaIndex (1,3,4),true,(708453/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(708453/1000000)⟩, ⟨areaIndex (0,4,9),true,(87157/125000)⟩, ⟨areaIndex (0,1,7),true,(89071/500000)⟩,
   ⟨areaIndex (3,5,7),true,(23447/100000)⟩, ⟨areaIndex (3,4,7),true,(55423/250000)⟩, ⟨areaIndex (3,4,8),true,(211173/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(140879/250000)⟩, ⟨areaIndex (1,3,8),false,(134953/250000)⟩, ⟨areaIndex (4,8,9),true,(216817/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(190469/1000000)⟩, ⟨areaIndex (1,2,5),true,(38449/200000)⟩, ⟨areaIndex (5,7,9),false,(383857/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[20, 162],⟨areaIndex (1,4,9),true,(87157/125000)⟩⟩, .regular ⟨.polynomial 42,[20, 165],⟨areaIndex (2,3,5),true,(704047/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 202, 190],⟨areaIndex (0,1,3),true,(182071/500000)⟩⟩, .regular ⟨.polynomial 45,[12, 189, 180],⟨areaIndex (1,2,4),true,(376469/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[158, 192, 8],⟨areaIndex (1,4,7),false,(543031/1000000)⟩⟩, .regular ⟨.polynomial 10,[184, 35, 179, 176, 109],⟨areaIndex (4,5,9),true,(52931/500000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 168, 200, 170, 17],⟨areaIndex (0,7,8),true,(54523/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 169, 30, 171, 18],⟨areaIndex (1,7,8),true,(5891/50000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 170, 105, 172, 19],⟨areaIndex (2,7,8),true,(106621/1000000)⟩⟩, .regular ⟨.polynomial 14,[208, 3, 204, 179, 166],⟨areaIndex (3,5,9),true,(7053/62500)⟩⟩,
   .regular ⟨.polynomial 51,[0, 220, 184, 7, 158, 170, 114],⟨areaIndex (0,1,9),true,(43103/250000)⟩⟩, .regular ⟨.polynomial 19,[198, 27, 178, 0, 197, 206, 168],⟨areaIndex (1,5,8),true,(150441/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(150441/1000000)⟩, ⟨areaIndex (0,1,9),true,(43103/250000)⟩, ⟨areaIndex (3,5,9),true,(7053/62500)⟩,
   ⟨areaIndex (2,7,8),true,(106621/1000000)⟩, ⟨areaIndex (1,7,8),true,(5891/50000)⟩, ⟨areaIndex (0,7,8),true,(54523/500000)⟩,
   ⟨areaIndex (4,5,9),true,(52931/500000)⟩, ⟨areaIndex (1,4,7),false,(543031/1000000)⟩, ⟨areaIndex (1,2,4),true,(376469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(182071/500000)⟩, ⟨areaIndex (2,3,5),true,(704047/1000000)⟩, ⟨areaIndex (1,4,9),true,(87157/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[32, 117, 174, 12, 20, 200, 19],⟨areaIndex (4,7,9),true,(36501/200000)⟩⟩, .regular ⟨.polynomial 21,[177, 118, 175, 202, 37, 201, 20],⟨areaIndex (5,7,9),true,(36051/200000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 200, 178, 14, 33, 201, 9],⟨areaIndex (3,5,8),true,(95421/500000)⟩⟩, .regular ⟨.polynomial 53,[179, 14, 177, 202, 1, 201, 10],⟨areaIndex (5,8,9),true,(35297/200000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 190, 185, 26, 121, 28, 120],⟨areaIndex (1,7,9),true,(8243/62500)⟩⟩, .regular ⟨.polynomial 60,[13, 186, 30, 205, 208, 21, 168],⟨areaIndex (2,3,7),true,(54317/500000)⟩⟩,
   .regular ⟨.polynomial 27,[225, 26, 213, 204, 7, 185, 168],⟨areaIndex (0,4,8),true,(104911/1000000)⟩⟩, .regular ⟨.polynomial 29,[217, 181, 13, 12, 20, 183, 175],⟨areaIndex (4,7,8),true,(97737/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 182, 10, 11, 200, 184, 165],⟨areaIndex (3,7,8),true,(104567/1000000)⟩⟩, .regular ⟨.polynomial 54,[117, 14, 185],⟨areaIndex (0,5,7),true,(71809/200000)⟩⟩,
   .regular ⟨.polynomial 32,[178, 216, 8],⟨areaIndex (0,5,7),false,(298403/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 217, 185],⟨areaIndex (0,8,9),true,(147523/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(147523/500000)⟩, ⟨areaIndex (0,5,7),false,(298403/500000)⟩, ⟨areaIndex (0,5,7),true,(71809/200000)⟩,
   ⟨areaIndex (3,7,8),true,(104567/1000000)⟩, ⟨areaIndex (4,7,8),true,(97737/1000000)⟩, ⟨areaIndex (0,4,8),true,(104911/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(54317/500000)⟩, ⟨areaIndex (1,7,9),true,(8243/62500)⟩, ⟨areaIndex (5,8,9),true,(35297/200000)⟩,
   ⟨areaIndex (3,5,8),true,(95421/500000)⟩, ⟨areaIndex (5,7,9),true,(36051/200000)⟩, ⟨areaIndex (4,7,9),true,(36501/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[12, 16, 188],⟨areaIndex (1,5,7),true,(361261/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 8, 187],⟨areaIndex (1,8,9),true,(85677/250000)⟩⟩,
   .regular ⟨.polynomial 59,[204, 123, 13],⟨areaIndex (2,4,9),true,(424959/1000000)⟩⟩, .regular ⟨.polynomial 55,[202, 18, 191],⟨areaIndex (2,5,7),true,(292621/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 173, 125],⟨areaIndex (5,7,9),false,(381863/1000000)⟩⟩, .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [25, 176] ⟨areaIndex (1,2,5),true,(195479/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[187, 38, 6, 11, 240, 26, 221],⟨areaIndex (1,2,8),true,(48331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 195, 24, 127, 32, 25, 18],⟨areaIndex (4,8,9),true,(10909/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[188, 18, 226, 10, 239, 182],⟨areaIndex (1,5,7),false,(319697/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[184, 1, 7, 219, 187, 138],⟨areaIndex (1,3,8),false,(269237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[185, 2, 8, 220, 185],⟨areaIndex (1,8,9),false,(562153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 199, 27, 23, 35, 206, 39],⟨areaIndex (3,4,8),true,(212797/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(212797/1000000)⟩, ⟨areaIndex (1,8,9),false,(562153/1000000)⟩, ⟨areaIndex (1,3,8),false,(269237/500000)⟩,
   ⟨areaIndex (1,5,7),false,(319697/500000)⟩, ⟨areaIndex (4,8,9),true,(10909/50000)⟩, ⟨areaIndex (1,2,8),true,(48331/250000)⟩,
   ⟨areaIndex (1,2,5),true,(195479/1000000)⟩, ⟨areaIndex (5,7,9),false,(381863/1000000)⟩, ⟨areaIndex (2,5,7),true,(292621/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(424959/1000000)⟩, ⟨areaIndex (1,8,9),true,(85677/250000)⟩, ⟨areaIndex (1,5,7),true,(361261/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 198, 19, 28, 36, 0, 206],⟨areaIndex (3,4,7),true,(222923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 199, 20, 29, 226, 22, 27],⟨areaIndex (3,5,7),true,(117721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 0, 10, 20, 248, 35, 245],⟨areaIndex (0,1,7),true,(180477/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 201],⟨areaIndex (0,4,9),true,(697587/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 20],⟨areaIndex (1,3,4),true,(354577/500000)⟩⟩, .regular ⟨.polynomial 41,[21, 203],⟨areaIndex (1,4,9),true,(697587/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 206],⟨areaIndex (2,3,5),true,(704417/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 243, 231],⟨areaIndex (0,1,3),true,(366477/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 230, 221],⟨areaIndex (1,2,4),true,(94831/250000)⟩⟩, .regular ⟨.polynomial 58,[199, 233, 8],⟨areaIndex (1,4,7),false,(2709/5000)⟩⟩,
   .regular ⟨.polynomial 10,[225, 36, 220, 217, 150],⟨areaIndex (4,5,9),true,(6617/62500)⟩⟩, .regular ⟨.polynomial 48,[25, 209, 241, 211, 18],⟨areaIndex (0,7,8),true,(27523/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27523/250000)⟩, ⟨areaIndex (4,5,9),true,(6617/62500)⟩, ⟨areaIndex (1,4,7),false,(2709/5000)⟩,
   ⟨areaIndex (1,2,4),true,(94831/250000)⟩, ⟨areaIndex (0,1,3),true,(366477/1000000)⟩, ⟨areaIndex (2,3,5),true,(704417/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(697587/1000000)⟩, ⟨areaIndex (1,3,4),true,(354577/500000)⟩, ⟨areaIndex (0,4,9),true,(697587/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180477/1000000)⟩, ⟨areaIndex (3,5,7),true,(117721/500000)⟩, ⟨areaIndex (3,4,7),true,(222923/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[23, 210, 31, 212, 19],⟨areaIndex (1,7,8),true,(60051/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 211, 146, 213, 20],⟨areaIndex (2,7,8),true,(6729/62500)⟩⟩,
   .regular ⟨.polynomial 14,[249, 3, 245, 220, 207],⟨areaIndex (3,5,9),true,(112851/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 261, 225, 7, 199, 211, 155],⟨areaIndex (0,1,9),true,(174199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[239, 28, 219, 0, 238, 247, 209],⟨areaIndex (1,5,8),true,(150999/1000000)⟩⟩, .regular ⟨.polynomial 20,[33, 158, 215, 12, 21, 241, 19],⟨areaIndex (4,7,9),true,(91697/500000)⟩⟩,
   .regular ⟨.polynomial 21,[218, 159, 216, 243, 38, 242, 20],⟨areaIndex (5,7,9),true,(180961/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 241, 219, 14, 34, 242, 9],⟨areaIndex (3,5,8),true,(191667/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[220, 14, 218, 243, 1, 242, 10],⟨areaIndex (5,8,9),true,(22133/125000)⟩⟩, .regular ⟨.polynomial 25,[245, 231, 226, 27, 162, 29, 161],⟨areaIndex (1,7,9),true,(132501/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 227, 31, 246, 249, 21, 209],⟨areaIndex (2,3,7),true,(21877/200000)⟩⟩, .regular ⟨.polynomial 27,[266, 27, 254, 245, 7, 226, 209],⟨areaIndex (0,4,8),true,(1644/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1644/15625)⟩, ⟨areaIndex (2,3,7),true,(21877/200000)⟩, ⟨areaIndex (1,7,9),true,(132501/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(22133/125000)⟩, ⟨areaIndex (3,5,8),true,(191667/1000000)⟩, ⟨areaIndex (5,7,9),true,(180961/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(91697/500000)⟩, ⟨areaIndex (1,5,8),true,(150999/1000000)⟩, ⟨areaIndex (0,1,9),true,(174199/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(112851/1000000)⟩, ⟨areaIndex (2,7,8),true,(6729/62500)⟩, ⟨areaIndex (1,7,8),true,(60051/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[258, 222, 13, 12, 20, 224, 216],⟨areaIndex (4,7,8),true,(97901/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 223, 10, 11, 241, 225, 206],⟨areaIndex (3,7,8),true,(6547/62500)⟩⟩,
   .regular ⟨.polynomial 54,[158, 14, 226],⟨areaIndex (0,5,7),true,(360091/1000000)⟩⟩, .regular ⟨.polynomial 32,[219, 257, 8],⟨areaIndex (0,5,7),false,(5961/10000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 258, 226],⟨areaIndex (0,8,9),true,(74023/250000)⟩⟩, .regular ⟨.polynomial 36,[12, 16, 229],⟨areaIndex (1,5,7),true,(364101/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 8, 228],⟨areaIndex (1,8,9),true,(345603/1000000)⟩⟩, .regular ⟨.polynomial 59,[245, 164, 13],⟨areaIndex (2,4,9),true,(53231/125000)⟩⟩,
   .regular ⟨.polynomial 55,[243, 18, 232],⟨areaIndex (2,5,7),true,(9177/31250)⟩⟩, .regular ⟨.polynomial 56,[0, 214, 166],⟨areaIndex (5,7,9),false,(19041/50000)⟩⟩,
   .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [25, 217] ⟨areaIndex (1,2,5),true,(98481/500000)⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[228, 39, 6, 11, 281, 26, 262],⟨areaIndex (1,2,8),true,(194693/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(194693/1000000)⟩, ⟨areaIndex (1,2,5),true,(98481/500000)⟩, ⟨areaIndex (5,7,9),false,(19041/50000)⟩,
   ⟨areaIndex (2,5,7),true,(9177/31250)⟩, ⟨areaIndex (2,4,9),true,(53231/125000)⟩, ⟨areaIndex (1,8,9),true,(345603/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(364101/1000000)⟩, ⟨areaIndex (0,8,9),true,(74023/250000)⟩, ⟨areaIndex (0,5,7),false,(5961/10000)⟩,
   ⟨areaIndex (0,5,7),true,(360091/1000000)⟩, ⟨areaIndex (3,7,8),true,(6547/62500)⟩, ⟨areaIndex (4,7,8),true,(97901/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 236, 24, 168, 32, 25, 18],⟨areaIndex (4,8,9),true,(43721/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[229, 18, 267, 10, 280, 223],⟨areaIndex (1,5,7),false,(31927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[225, 1, 7, 260, 228, 179],⟨areaIndex (1,3,8),false,(67257/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[226, 2, 8, 261, 226],⟨areaIndex (1,8,9),false,(8777/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 240, 27, 23, 35, 247, 39],⟨areaIndex (3,4,8),true,(213463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 239, 19, 28, 36, 0, 247],⟨areaIndex (3,4,7),true,(8937/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 240, 20, 29, 267, 22, 27],⟨areaIndex (3,5,7),true,(235817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[183, 0, 10, 20, 289, 35, 286],⟨areaIndex (0,1,7),true,(36309/200000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 242],⟨areaIndex (0,4,9),true,(697751/1000000)⟩⟩, .regular ⟨.polynomial 0,[19, 20],⟨areaIndex (1,3,4),true,(709503/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 244],⟨areaIndex (1,4,9),true,(697751/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 247],⟨areaIndex (2,3,5),true,(352301/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352301/500000)⟩, ⟨areaIndex (1,4,9),true,(697751/1000000)⟩, ⟨areaIndex (1,3,4),true,(709503/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(697751/1000000)⟩, ⟨areaIndex (0,1,7),true,(36309/200000)⟩, ⟨areaIndex (3,5,7),true,(235817/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8937/40000)⟩, ⟨areaIndex (3,4,8),true,(213463/1000000)⟩, ⟨areaIndex (1,8,9),false,(8777/15625)⟩,
   ⟨areaIndex (1,3,8),false,(67257/125000)⟩, ⟨areaIndex (1,5,7),false,(31927/50000)⟩, ⟨areaIndex (4,8,9),true,(43721/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[4, 284, 272],⟨areaIndex (0,1,3),true,(73509/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 271, 262],⟨areaIndex (1,2,4),true,(380693/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[240, 274, 8],⟨areaIndex (1,4,7),false,(270649/500000)⟩⟩, .regular ⟨.polynomial 10,[266, 36, 261, 258, 191],⟨areaIndex (4,5,9),true,(105873/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 250, 282, 252, 18],⟨areaIndex (0,7,8),true,(110649/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 251, 31, 253, 19],⟨areaIndex (1,7,8),true,(4851/40000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 252, 187, 254, 20],⟨areaIndex (2,7,8),true,(108213/1000000)⟩⟩, .regular ⟨.polynomial 14,[290, 3, 286, 261, 248],⟨areaIndex (3,5,9),true,(28213/250000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 302, 266, 7, 240, 252, 196],⟨areaIndex (0,1,9),true,(21877/125000)⟩⟩, .regular ⟨.polynomial 19,[280, 28, 260, 0, 279, 288, 250],⟨areaIndex (1,5,8),true,(75641/500000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 199, 256, 12, 21, 282, 19],⟨areaIndex (4,7,9),true,(183709/1000000)⟩⟩, .regular ⟨.polynomial 21,[259, 200, 257, 284, 38, 283, 20],⟨areaIndex (5,7,9),true,(90601/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(90601/500000)⟩, ⟨areaIndex (4,7,9),true,(183709/1000000)⟩, ⟨areaIndex (1,5,8),true,(75641/500000)⟩,
   ⟨areaIndex (0,1,9),true,(21877/125000)⟩, ⟨areaIndex (3,5,9),true,(28213/250000)⟩, ⟨areaIndex (2,7,8),true,(108213/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4851/40000)⟩, ⟨areaIndex (0,7,8),true,(110649/1000000)⟩, ⟨areaIndex (4,5,9),true,(105873/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(270649/500000)⟩, ⟨areaIndex (1,2,4),true,(380693/1000000)⟩, ⟨areaIndex (0,1,3),true,(73509/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 52,[17, 282, 260, 14, 34, 283, 9],⟨areaIndex (3,5,8),true,(96011/500000)⟩⟩, .regular ⟨.polynomial 53,[261, 14, 259, 284, 1, 283, 10],⟨areaIndex (5,8,9),true,(88649/500000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 272, 267, 27, 203, 29, 202],⟨areaIndex (1,7,9),true,(132801/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 268, 31, 287, 290, 21, 250],⟨areaIndex (2,3,7),true,(109679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[307, 27, 295, 286, 7, 267, 250],⟨areaIndex (0,4,8),true,(105337/1000000)⟩⟩, .regular ⟨.polynomial 29,[299, 263, 13, 12, 20, 265, 257],⟨areaIndex (4,7,8),true,(48993/500000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 264, 10, 11, 282, 266, 247],⟨areaIndex (3,7,8),true,(6553/62500)⟩⟩, .regular ⟨.polynomial 61,[260, 297, 8],⟨areaIndex (0,4,7),false,(278477/500000)⟩⟩,
   .regular ⟨.polynomial 54,[200, 15, 268],⟨areaIndex (0,5,7),true,(45081/125000)⟩⟩, .regular ⟨.polynomial 32,[261, 299, 9],⟨areaIndex (0,5,7),false,(595859/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 300, 268],⟨areaIndex (0,8,9),true,(296649/1000000)⟩⟩, .regular ⟨.polynomial 35,[293, 17, 5],⟨areaIndex (1,4,7),true,(312261/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(312261/1000000)⟩, ⟨areaIndex (0,8,9),true,(296649/1000000)⟩, ⟨areaIndex (0,5,7),false,(595859/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(45081/125000)⟩, ⟨areaIndex (0,4,7),false,(278477/500000)⟩, ⟨areaIndex (3,7,8),true,(6553/62500)⟩,
   ⟨areaIndex (4,7,8),true,(48993/500000)⟩, ⟨areaIndex (0,4,8),true,(105337/1000000)⟩, ⟨areaIndex (2,3,7),true,(109679/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(132801/1000000)⟩, ⟨areaIndex (5,8,9),true,(88649/500000)⟩, ⟨areaIndex (3,5,8),true,(96011/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[14, 18, 272],⟨areaIndex (1,5,7),true,(365557/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 10, 271],⟨areaIndex (1,8,9),true,(86769/250000)⟩⟩,
   .regular ⟨.polynomial 59,[288, 207, 15],⟨areaIndex (2,4,9),true,(426163/1000000)⟩⟩, .regular ⟨.polynomial 55,[286, 20, 275],⟨areaIndex (2,5,7),true,(294213/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 257, 209],⟨areaIndex (5,7,9),false,(380271/1000000)⟩⟩, .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [27, 260] ⟨areaIndex (1,2,5),true,(24709/125000)⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 12, 25, 13, 313, 284, 283],⟨areaIndex (3,8,9),true,(125723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[272, 42, 8, 14, 325, 29, 306],⟨areaIndex (1,2,8),true,(48843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[10, 280, 27, 212, 35, 28, 21],⟨areaIndex (4,8,9),true,(5469/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[273, 21, 311, 12, 324, 267],⟨areaIndex (1,5,7),false,(79781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[269, 1, 8, 304, 272, 223],⟨areaIndex (1,3,8),false,(33619/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[270, 2, 9, 305, 270],⟨areaIndex (1,8,9),false,(561573/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(561573/1000000)⟩, ⟨areaIndex (1,3,8),false,(33619/62500)⟩, ⟨areaIndex (1,5,7),false,(79781/125000)⟩,
   ⟨areaIndex (4,8,9),true,(5469/25000)⟩, ⟨areaIndex (1,2,8),true,(48843/250000)⟩, ⟨areaIndex (3,8,9),true,(125723/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(24709/125000)⟩, ⟨areaIndex (5,7,9),false,(380271/1000000)⟩, ⟨areaIndex (2,5,7),true,(294213/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(426163/1000000)⟩, ⟨areaIndex (1,8,9),true,(86769/250000)⟩, ⟨areaIndex (1,5,7),true,(365557/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 284, 30, 26, 38, 291, 42],⟨areaIndex (3,4,8),true,(42749/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 283, 22, 31, 39, 0, 291],⟨areaIndex (3,4,7),true,(4473/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 284, 23, 32, 311, 25, 30],⟨areaIndex (3,5,7),true,(235977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[227, 0, 11, 23, 333, 38, 330],⟨areaIndex (0,1,7),true,(182057/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 286],⟨areaIndex (0,4,9),true,(174459/250000)⟩⟩, .regular ⟨.polynomial 0,[22, 23],⟨areaIndex (1,3,4),true,(177421/250000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 288],⟨areaIndex (1,4,9),true,(174459/250000)⟩⟩, .regular ⟨.polynomial 42,[24, 291],⟨areaIndex (2,3,5),true,(352349/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 328, 316],⟨areaIndex (0,1,3),true,(368057/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 315, 306],⟨areaIndex (1,2,4),true,(95343/250000)⟩⟩,
   .regular ⟨.polynomial 58,[284, 318, 8],⟨areaIndex (1,4,7),false,(541073/1000000)⟩⟩, .regular ⟨.polynomial 48,[26, 293, 325, 295, 18],⟨areaIndex (0,7,8),true,(22189/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22189/200000)⟩, ⟨areaIndex (1,4,7),false,(541073/1000000)⟩, ⟨areaIndex (1,2,4),true,(95343/250000)⟩,
   ⟨areaIndex (0,1,3),true,(368057/1000000)⟩, ⟨areaIndex (2,3,5),true,(352349/500000)⟩, ⟨areaIndex (1,4,9),true,(174459/250000)⟩,
   ⟨areaIndex (1,3,4),true,(177421/250000)⟩, ⟨areaIndex (0,4,9),true,(174459/250000)⟩, ⟨areaIndex (0,1,7),true,(182057/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(235977/1000000)⟩, ⟨areaIndex (3,4,7),true,(4473/20000)⟩, ⟨areaIndex (3,4,8),true,(42749/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[23, 294, 33, 296, 19],⟨areaIndex (1,7,8),true,(121879/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 295, 230, 297, 20],⟨areaIndex (2,7,8),true,(13563/125000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 344, 308, 5, 282, 294, 238],⟨areaIndex (0,1,9),true,(10963/62500)⟩⟩, .regular ⟨.polynomial 19,[322, 28, 302, 0, 321, 330, 292],⟨areaIndex (1,5,8),true,(37857/250000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 241, 298, 10, 19, 324, 17],⟨areaIndex (4,7,9),true,(183839/1000000)⟩⟩, .regular ⟨.polynomial 21,[301, 242, 299, 326, 39, 325, 18],⟨areaIndex (5,7,9),true,(90647/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 324, 302, 12, 35, 325, 7],⟨areaIndex (3,5,8),true,(192187/1000000)⟩⟩, .regular ⟨.polynomial 53,[303, 12, 301, 326, 1, 325, 8],⟨areaIndex (5,8,9),true,(88701/500000)⟩⟩,
   .regular ⟨.polynomial 25,[328, 314, 309, 26, 245, 28, 244],⟨areaIndex (1,7,9),true,(132951/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 310, 30, 329, 332, 19, 292],⟨areaIndex (2,3,7),true,(109809/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[349, 25, 337, 328, 7, 309, 292],⟨areaIndex (0,4,8),true,(10539/100000)⟩⟩, .regular ⟨.polynomial 29,[341, 305, 55, 11, 18, 307, 299],⟨areaIndex (4,7,8),true,(6127/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(6127/62500)⟩, ⟨areaIndex (0,4,8),true,(10539/100000)⟩, ⟨areaIndex (2,3,7),true,(109809/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(132951/1000000)⟩, ⟨areaIndex (5,8,9),true,(88701/500000)⟩, ⟨areaIndex (3,5,8),true,(192187/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(90647/500000)⟩, ⟨areaIndex (4,7,9),true,(183839/1000000)⟩, ⟨areaIndex (1,5,8),true,(37857/250000)⟩,
   ⟨areaIndex (0,1,9),true,(10963/62500)⟩, ⟨areaIndex (2,7,8),true,(13563/125000)⟩, ⟨areaIndex (1,7,8),true,(121879/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[16, 306, 52, 10, 324, 308, 289],⟨areaIndex (3,7,8),true,(104899/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 307, 37, 30, 333, 28, 25],⟨areaIndex (3,4,7),true,(13979/62500)⟩⟩,
   .regular ⟨.polynomial 61,[303, 340, 9],⟨areaIndex (0,4,7),false,(69603/125000)⟩⟩, .regular ⟨.polynomial 54,[243, 15, 311],⟨areaIndex (0,5,7),true,(22559/62500)⟩⟩,
   .regular ⟨.polynomial 32,[304, 342, 10],⟨areaIndex (0,5,7),false,(595767/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 343, 311],⟨areaIndex (0,8,9),true,(59389/200000)⟩⟩,
   .regular ⟨.polynomial 35,[336, 17, 6],⟨areaIndex (1,4,7),true,(312911/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 18, 315],⟨areaIndex (1,5,7),true,(366307/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 11, 314],⟨areaIndex (1,8,9),true,(34783/100000)⟩⟩, .regular ⟨.polynomial 59,[331, 250, 16],⟨areaIndex (2,4,9),true,(426293/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[329, 20, 318],⟨areaIndex (2,5,7),true,(36813/125000)⟩⟩, .regular ⟨.polynomial 56,[0, 300, 252],⟨areaIndex (5,7,9),false,(18999/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(18999/50000)⟩, ⟨areaIndex (2,5,7),true,(36813/125000)⟩, ⟨areaIndex (2,4,9),true,(426293/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(34783/100000)⟩, ⟨areaIndex (1,5,7),true,(366307/1000000)⟩, ⟨areaIndex (1,4,7),true,(312911/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(59389/200000)⟩, ⟨areaIndex (0,5,7),false,(595767/1000000)⟩, ⟨areaIndex (0,5,7),true,(22559/62500)⟩,
   ⟨areaIndex (0,4,7),false,(69603/125000)⟩, ⟨areaIndex (3,4,7),true,(13979/62500)⟩, ⟨areaIndex (3,7,8),true,(104899/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [26, 303] ⟨areaIndex (1,2,5),true,(7921/40000)⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 13, 25, 14, 356, 327, 326],⟨areaIndex (3,8,9),true,(62873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[315, 41, 8, 15, 368, 28, 349],⟨areaIndex (1,2,8),true,(48929/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[10, 323, 27, 255, 34, 71, 22],⟨areaIndex (4,8,9),true,(8753/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[316, 22, 354, 12, 367, 310],⟨areaIndex (1,5,7),false,(638137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[312, 1, 8, 347, 315, 266],⟨areaIndex (1,3,8),false,(6723/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[313, 2, 9, 348, 313],⟨areaIndex (1,8,9),false,(140377/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 327, 30, 27, 37, 334, 17],⟨areaIndex (3,4,8),true,(213879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 326, 23, 31, 38, 0, 334],⟨areaIndex (3,4,7),true,(223759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 327, 24, 32, 354, 26, 73],⟨areaIndex (3,5,7),true,(59013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[270, 0, 11, 24, 376, 37, 373],⟨areaIndex (0,1,7),true,(182311/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 329],⟨areaIndex (0,4,9),true,(348941/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(348941/500000)⟩, ⟨areaIndex (0,1,7),true,(182311/1000000)⟩, ⟨areaIndex (3,5,7),true,(59013/250000)⟩,
   ⟨areaIndex (3,4,7),true,(223759/1000000)⟩, ⟨areaIndex (3,4,8),true,(213879/1000000)⟩, ⟨areaIndex (1,8,9),false,(140377/250000)⟩,
   ⟨areaIndex (1,3,8),false,(6723/12500)⟩, ⟨areaIndex (1,5,7),false,(638137/1000000)⟩, ⟨areaIndex (4,8,9),true,(8753/40000)⟩,
   ⟨areaIndex (1,2,8),true,(48929/250000)⟩, ⟨areaIndex (3,8,9),true,(62873/500000)⟩, ⟨areaIndex (1,2,5),true,(7921/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[23, 24],⟨areaIndex (1,3,4),true,(709781/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 331],⟨areaIndex (1,4,9),true,(348941/500000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 334],⟨areaIndex (2,3,5),true,(704749/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 371, 359],⟨areaIndex (0,1,3),true,(368311/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 358, 349],⟨areaIndex (1,2,4),true,(95429/250000)⟩⟩, .regular ⟨.polynomial 58,[327, 361, 8],⟨areaIndex (1,4,7),false,(135241/250000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 336, 368, 338, 18],⟨areaIndex (0,7,8),true,(55551/500000)⟩⟩, .regular ⟨.polynomial 49,[23, 337, 34, 339, 19],⟨areaIndex (1,7,8),true,(122193/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 338, 273, 340, 20],⟨areaIndex (2,7,8),true,(54329/500000)⟩⟩, .regular ⟨.polynomial 51,[85, 387, 351, 5, 325, 337, 281],⟨areaIndex (0,1,9),true,(175603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[365, 28, 345, 0, 364, 373, 335],⟨areaIndex (1,5,8),true,(9469/62500)⟩⟩, .regular ⟨.polynomial 20,[35, 284, 341, 10, 19, 367, 17],⟨areaIndex (4,7,9),true,(1839/10000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1839/10000)⟩, ⟨areaIndex (1,5,8),true,(9469/62500)⟩, ⟨areaIndex (0,1,9),true,(175603/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(54329/500000)⟩, ⟨areaIndex (1,7,8),true,(122193/1000000)⟩, ⟨areaIndex (0,7,8),true,(55551/500000)⟩,
   ⟨areaIndex (1,4,7),false,(135241/250000)⟩, ⟨areaIndex (1,2,4),true,(95429/250000)⟩, ⟨areaIndex (0,1,3),true,(368311/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704749/1000000)⟩, ⟨areaIndex (1,4,9),true,(348941/500000)⟩, ⟨areaIndex (1,3,4),true,(709781/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[344, 285, 342, 369, 40, 368, 18],⟨areaIndex (5,7,9),true,(181333/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 367, 345, 12, 36, 368, 7],⟨areaIndex (3,5,8),true,(19227/100000)⟩⟩,
   .regular ⟨.polynomial 53,[346, 12, 344, 369, 1, 368, 8],⟨areaIndex (5,8,9),true,(44363/250000)⟩⟩, .regular ⟨.polynomial 25,[371, 357, 352, 26, 288, 28, 287],⟨areaIndex (1,7,9),true,(33257/250000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 353, 30, 372, 375, 19, 335],⟨areaIndex (2,3,7),true,(109871/1000000)⟩⟩, .regular ⟨.polynomial 27,[392, 25, 380, 371, 7, 352, 335],⟨areaIndex (0,4,8),true,(21083/200000)⟩⟩,
   .regular ⟨.polynomial 29,[384, 348, 98, 11, 18, 350, 342],⟨areaIndex (4,7,8),true,(12257/125000)⟩⟩, .regular ⟨.polynomial 30,[16, 349, 95, 10, 367, 351, 332],⟨areaIndex (3,7,8),true,(52463/500000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 350, 37, 30, 376, 28, 25],⟨areaIndex (3,4,7),true,(1791/8000)⟩⟩, .regular ⟨.polynomial 61,[346, 383, 9],⟨areaIndex (0,4,7),false,(556763/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[286, 15, 354],⟨areaIndex (0,5,7),true,(361101/1000000)⟩⟩, .regular ⟨.polynomial 32,[347, 385, 10],⟨areaIndex (0,5,7),false,(37233/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(37233/62500)⟩, ⟨areaIndex (0,5,7),true,(361101/1000000)⟩, ⟨areaIndex (0,4,7),false,(556763/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1791/8000)⟩, ⟨areaIndex (3,7,8),true,(52463/500000)⟩, ⟨areaIndex (4,7,8),true,(12257/125000)⟩,
   ⟨areaIndex (0,4,8),true,(21083/200000)⟩, ⟨areaIndex (2,3,7),true,(109871/1000000)⟩, ⟨areaIndex (1,7,9),true,(33257/250000)⟩,
   ⟨areaIndex (5,8,9),true,(44363/250000)⟩, ⟨areaIndex (3,5,8),true,(19227/100000)⟩, ⟨areaIndex (5,7,9),true,(181333/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[17, 386, 354],⟨areaIndex (0,8,9),true,(148551/500000)⟩⟩, .regular ⟨.polynomial 63,[347, 381, 4],⟨areaIndex (1,4,7),false,(33803/62500)⟩⟩,
   .regular ⟨.polynomial 35,[380, 18, 7],⟨areaIndex (1,4,7),true,(313249/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 19, 359],⟨areaIndex (1,5,7),true,(366697/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 12, 358],⟨areaIndex (1,8,9),true,(348221/1000000)⟩⟩, .regular ⟨.polynomial 59,[375, 294, 17],⟨areaIndex (2,4,9),true,(213177/500000)⟩⟩,
   .regular ⟨.polynomial 55,[373, 21, 362],⟨areaIndex (2,5,7),true,(147329/500000)⟩⟩, .regular ⟨.polynomial 56,[0, 344, 296],⟨areaIndex (5,7,9),false,(189913/500000)⟩⟩,
   .support 57 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [27, 347] ⟨areaIndex (1,2,5),true,(49551/250000)⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 14, 26, 15, 400, 371, 370],⟨areaIndex (3,8,9),true,(125757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[359, 42, 9, 16, 412, 29, 393],⟨areaIndex (1,2,8),true,(195893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 367, 28, 299, 35, 115, 23],⟨areaIndex (4,8,9),true,(43771/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(43771/200000)⟩, ⟨areaIndex (1,2,8),true,(195893/1000000)⟩, ⟨areaIndex (3,8,9),true,(125757/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(49551/250000)⟩, ⟨areaIndex (5,7,9),false,(189913/500000)⟩, ⟨areaIndex (2,5,7),true,(147329/500000)⟩,
   ⟨areaIndex (2,4,9),true,(213177/500000)⟩, ⟨areaIndex (1,8,9),true,(348221/1000000)⟩, ⟨areaIndex (1,5,7),true,(366697/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(313249/1000000)⟩, ⟨areaIndex (1,4,7),false,(33803/62500)⟩, ⟨areaIndex (0,8,9),true,(148551/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[355, 0, 7, 390, 358, 309],⟨areaIndex (1,3,8),false,(537811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[356, 1, 8, 391, 356],⟨areaIndex (1,8,9),false,(280739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 368, 22, 30, 395, 24, 114],⟨areaIndex (3,5,7),true,(236089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[311, 0, 8, 22, 417, 35, 414],⟨areaIndex (0,1,7),true,(4561/25000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 370],⟨areaIndex (0,4,9),true,(348953/500000)⟩⟩, .regular ⟨.polynomial 0,[21, 22],⟨areaIndex (1,3,4),true,(88729/125000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 372],⟨areaIndex (1,4,9),true,(348953/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 375],⟨areaIndex (2,3,5),true,(88097/125000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 412, 400],⟨areaIndex (0,1,3),true,(9211/25000)⟩⟩, .regular ⟨.polynomial 45,[10, 399, 390],⟨areaIndex (1,2,4),true,(381893/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 376, 408, 378, 14],⟨areaIndex (0,7,8),true,(55593/500000)⟩⟩, .regular ⟨.polynomial 49,[19, 377, 31, 379, 15],⟨areaIndex (1,7,8),true,(122357/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(122357/1000000)⟩, ⟨areaIndex (0,7,8),true,(55593/500000)⟩, ⟨areaIndex (1,2,4),true,(381893/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(9211/25000)⟩, ⟨areaIndex (2,3,5),true,(88097/125000)⟩, ⟨areaIndex (1,4,9),true,(348953/500000)⟩,
   ⟨areaIndex (1,3,4),true,(88729/125000)⟩, ⟨areaIndex (0,4,9),true,(348953/500000)⟩, ⟨areaIndex (0,1,7),true,(4561/25000)⟩,
   ⟨areaIndex (3,5,7),true,(236089/1000000)⟩, ⟨areaIndex (1,8,9),false,(280739/500000)⟩, ⟨areaIndex (1,3,8),false,(537811/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[17, 378, 313, 380, 16],⟨areaIndex (2,7,8),true,(5437/50000)⟩⟩, .regular ⟨.polynomial 51,[125, 427, 391, 4, 365, 377, 321],⟨areaIndex (0,1,9),true,(175701/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[405, 25, 385, 0, 404, 413, 375],⟨areaIndex (1,5,8),true,(18943/125000)⟩⟩, .regular ⟨.polynomial 20,[32, 324, 381, 9, 15, 407, 14],⟨areaIndex (4,7,9),true,(18393/100000)⟩⟩,
   .regular ⟨.polynomial 21,[384, 325, 382, 409, 37, 408, 15],⟨areaIndex (5,7,9),true,(22669/125000)⟩⟩, .regular ⟨.polynomial 52,[14, 407, 385, 11, 33, 408, 27],⟨areaIndex (3,5,8),true,(96167/500000)⟩⟩,
   .regular ⟨.polynomial 53,[386, 11, 384, 409, 1, 408, 28],⟨areaIndex (5,8,9),true,(88749/500000)⟩⟩, .regular ⟨.polynomial 25,[411, 397, 392, 22, 328, 24, 327],⟨areaIndex (1,7,9),true,(33267/250000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 393, 26, 412, 415, 35, 375],⟨areaIndex (2,3,7),true,(109909/1000000)⟩⟩, .regular ⟨.polynomial 27,[432, 21, 420, 411, 7, 392, 375],⟨areaIndex (0,4,8),true,(105427/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[424, 388, 138, 11, 17, 390, 382],⟨areaIndex (4,7,8),true,(24517/250000)⟩⟩, .regular ⟨.polynomial 30,[15, 389, 135, 10, 407, 391, 372],⟨areaIndex (3,7,8),true,(5247/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5247/50000)⟩, ⟨areaIndex (4,7,8),true,(24517/250000)⟩, ⟨areaIndex (0,4,8),true,(105427/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109909/1000000)⟩, ⟨areaIndex (1,7,9),true,(33267/250000)⟩, ⟨areaIndex (5,8,9),true,(88749/500000)⟩,
   ⟨areaIndex (3,5,8),true,(96167/500000)⟩, ⟨areaIndex (5,7,9),true,(22669/125000)⟩, ⟨areaIndex (4,7,9),true,(18393/100000)⟩,
   ⟨areaIndex (1,5,8),true,(18943/125000)⟩, ⟨areaIndex (0,1,9),true,(175701/1000000)⟩, ⟨areaIndex (2,7,8),true,(5437/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 62,[18, 390, 33, 26, 416, 24, 22],⟨areaIndex (3,4,7),true,(111991/500000)⟩⟩, .regular ⟨.polynomial 61,[386, 423, 9],⟨areaIndex (0,4,7),false,(556733/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[326, 15, 394],⟨areaIndex (0,5,7),true,(72237/200000)⟩⟩, .regular ⟨.polynomial 32,[387, 425, 10],⟨areaIndex (0,5,7),false,(595709/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 426, 394],⟨areaIndex (0,8,9),true,(148593/500000)⟩⟩, .regular ⟨.polynomial 63,[387, 421, 4],⟨areaIndex (1,4,7),false,(540741/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[420, 18, 7],⟨areaIndex (1,4,7),true,(12537/40000)⟩⟩, .regular ⟨.polynomial 36,[16, 19, 399],⟨areaIndex (1,5,7),true,(366901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 12, 398],⟨areaIndex (1,8,9),true,(13937/40000)⟩⟩, .regular ⟨.polynomial 55,[412, 20, 401],⟨areaIndex (2,5,7),true,(14737/50000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 383, 335],⟨areaIndex (5,7,9),false,(11867/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[9, 12, 24, 13, 438, 409, 408],⟨areaIndex (3,8,9),true,(125763/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(125763/1000000)⟩, ⟨areaIndex (5,7,9),false,(11867/31250)⟩, ⟨areaIndex (2,5,7),true,(14737/50000)⟩,
   ⟨areaIndex (1,8,9),true,(13937/40000)⟩, ⟨areaIndex (1,5,7),true,(366901/1000000)⟩, ⟨areaIndex (1,4,7),true,(12537/40000)⟩,
   ⟨areaIndex (1,4,7),false,(540741/1000000)⟩, ⟨areaIndex (0,8,9),true,(148593/500000)⟩, ⟨areaIndex (0,5,7),false,(595709/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(72237/200000)⟩, ⟨areaIndex (0,4,7),false,(556733/1000000)⟩, ⟨areaIndex (3,4,7),true,(111991/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[397, 36, 7, 14, 450, 26, 431],⟨areaIndex (1,2,8),true,(39197/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 405, 26, 337, 32, 153, 21],⟨areaIndex (4,8,9),true,(218871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[393, 0, 5, 428, 396, 347],⟨areaIndex (1,3,8),false,(107559/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[394, 1, 6, 429, 394],⟨areaIndex (1,8,9),false,(280731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 406, 20, 28, 433, 22, 152],⟨areaIndex (3,5,7),true,(236113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[349, 0, 7, 20, 455, 32, 452],⟨areaIndex (0,1,7),true,(182507/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 408],⟨areaIndex (0,4,9),true,(348959/500000)⟩⟩, .regular ⟨.polynomial 0,[19, 20],⟨areaIndex (1,3,4),true,(354929/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 410],⟨areaIndex (1,4,9),true,(348959/500000)⟩⟩, .regular ⟨.polynomial 43,[3, 449, 437],⟨areaIndex (0,1,3),true,(368507/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 436, 427],⟨areaIndex (1,2,4),true,(76397/200000)⟩⟩, .regular ⟨.polynomial 48,[20, 413, 445, 415, 12],⟨areaIndex (0,7,8),true,(11123/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11123/100000)⟩, ⟨areaIndex (1,2,4),true,(76397/200000)⟩, ⟨areaIndex (0,1,3),true,(368507/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(348959/500000)⟩, ⟨areaIndex (1,3,4),true,(354929/500000)⟩, ⟨areaIndex (0,4,9),true,(348959/500000)⟩,
   ⟨areaIndex (0,1,7),true,(182507/1000000)⟩, ⟨areaIndex (3,5,7),true,(236113/1000000)⟩, ⟨areaIndex (1,8,9),false,(280731/500000)⟩,
   ⟨areaIndex (1,3,8),false,(107559/200000)⟩, ⟨areaIndex (4,8,9),true,(218871/1000000)⟩, ⟨areaIndex (1,2,8),true,(39197/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[16, 414, 28, 416, 13],⟨areaIndex (1,7,8),true,(122443/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 415, 350, 417, 14],⟨areaIndex (2,7,8),true,(108783/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[162, 464, 428, 4, 402, 414, 358],⟨areaIndex (0,1,9),true,(175753/1000000)⟩⟩, .regular ⟨.polynomial 19,[442, 22, 422, 0, 441, 450, 412],⟨areaIndex (1,5,8),true,(30313/200000)⟩⟩,
   .regular ⟨.polynomial 21,[420, 361, 418, 445, 33, 444, 13],⟨areaIndex (5,7,9),true,(36273/200000)⟩⟩, .regular ⟨.polynomial 53,[421, 8, 419, 444, 0, 443, 23],⟨areaIndex (5,8,9),true,(177537/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 420, 23, 18, 446, 16, 14],⟨areaIndex (3,4,7),true,(112019/500000)⟩⟩, .regular ⟨.polynomial 54,[355, 7, 423],⟨areaIndex (0,5,7),true,(361229/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 454, 422],⟨areaIndex (0,8,9),true,(29723/100000)⟩⟩, .regular ⟨.polynomial 55,[436, 7, 425],⟨areaIndex (2,5,7),true,(294783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[418, 5, 456, 2, 469, 412],⟨areaIndex (1,5,7),false,(638051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[0, 427, 10, 7, 15, 434, 4],⟨areaIndex (3,4,8),true,(107019/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107019/500000)⟩, ⟨areaIndex (1,5,7),false,(638051/1000000)⟩, ⟨areaIndex (2,5,7),true,(294783/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(29723/100000)⟩, ⟨areaIndex (0,5,7),true,(361229/1000000)⟩, ⟨areaIndex (3,4,7),true,(112019/500000)⟩,
   ⟨areaIndex (5,8,9),true,(177537/1000000)⟩, ⟨areaIndex (5,7,9),true,(36273/200000)⟩, ⟨areaIndex (1,5,8),true,(30313/200000)⟩,
   ⟨areaIndex (0,1,9),true,(175753/1000000)⟩, ⟨areaIndex (2,7,8),true,(108783/1000000)⟩, ⟨areaIndex (1,7,8),true,(122443/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(368507/1000000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(348959/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(29723/100000)⟩, ⟨areaIndex (1,2,4),true,(76397/200000)⟩, ⟨areaIndex (1,3,4),true,(354929/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(294783/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(107019/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(177537/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage1
