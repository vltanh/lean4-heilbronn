module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((136843/1000000),(301711/1000000)), ((72151/500000),(25933/50000)), ((111723/250000),(822581/1000000)), ((578169/1000000),(907/1000)), ((61041/250000),(35047/50000)), ((830843/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((446649/1000000),(421417/500000)), ((309537/1000000),(171449/250000)), ((46397/250000),(283801/500000)), ((456643/1000000),(778703/1000000)), ((860243/1000000),(1)), ((31527/100000),(157/250))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(148701442731/250000000000)⟩, ⟨areaIndex (2,5,9),false,(52109761/62500000)⟩, ⟨areaIndex (2,4,9),false,(10631581/15625000)⟩,
   ⟨areaIndex (2,3,5),false,(239609761/250000000)⟩, ⟨areaIndex (1,5,9),false,(118289957/125000000)⟩, ⟨areaIndex (1,4,5),false,(35047/50000)⟩,
   ⟨areaIndex (1,3,8),false,(33845860301/50000000000)⟩, ⟨areaIndex (1,3,5),false,(493289957/500000000)⟩, ⟨areaIndex (0,8,9),false,(152186522481/250000000000)⟩,
   ⟨areaIndex (0,5,9),false,(863157/1000000)⟩, ⟨areaIndex (0,4,9),false,(204897887493/250000000000)⟩, ⟨areaIndex (0,3,5),false,(863157/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(94425134817/125000000000)⟩, ⟨areaIndex (0,2,9),false,(570110131909/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(805935280637/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(23547202637/50000000000)⟩, ⟨areaIndex (0,1,4),false,(14341397027/25000000000)⟩, ⟨areaIndex (0,1,3),false,(30782509637/50000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(17494777579/25000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(8074686603/62500000000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(132283/250000)⟩, ⟨areaIndex (0,2,9),true,(197455831733/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(48215841549/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (148701442731/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (52109761/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (10631581/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239609761/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (118289957/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (35047/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (33845860301/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493289957/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (152186522481/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (863157/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (204897887493/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (863157/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (94425134817/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (570110131909/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (805935280637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (23547202637/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14341397027/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (30782509637/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (17494777579/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (8074686603/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (132283/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (197455831733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (48215841549/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 5 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 1 3 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 9 1 3 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 1 2 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 1 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 4 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 47, 21],⟨areaIndex (0,4,7),false,(79199/125000)⟩⟩, .regular ⟨.polynomial 1,[11, 51, 47],⟨areaIndex (4,8,9),false,(55949/125000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 49, 21],⟨areaIndex (0,5,7),false,(677157/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 22],⟨areaIndex (2,5,7),false,(647757/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 53, 62, 59, 18],⟨areaIndex (0,1,9),true,(74219/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 51, 55, 53, 15],⟨areaIndex (0,5,8),true,(15341/125000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 44, 63, 51, 21],⟨areaIndex (1,2,5),true,(155413/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 50, 60, 51, 24],⟨areaIndex (3,5,7),true,(4641/25000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 48, 57, 49, 24],⟨areaIndex (4,8,9),true,(7887/50000)⟩⟩, .regular ⟨.polynomial 9,[60, 34, 58, 35, 21],⟨areaIndex (4,5,9),true,(50673/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 29, 58, 30, 7],⟨areaIndex (5,8,9),true,(14021/125000)⟩⟩, .regular ⟨.polynomial 11,[4, 0, 49, 41, 12],⟨areaIndex (1,5,8),true,(98319/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(98319/1000000)⟩, ⟨areaIndex (5,8,9),true,(14021/125000)⟩, ⟨areaIndex (4,5,9),true,(50673/500000)⟩,
   ⟨areaIndex (4,8,9),true,(7887/50000)⟩, ⟨areaIndex (3,5,7),true,(4641/25000)⟩, ⟨areaIndex (1,2,5),true,(155413/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15341/125000)⟩, ⟨areaIndex (0,1,9),true,(74219/500000)⟩, ⟨areaIndex (2,5,7),false,(647757/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(677157/1000000)⟩, ⟨areaIndex (4,8,9),false,(55949/125000)⟩, ⟨areaIndex (0,4,7),false,(79199/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 32, 42, 4, 8],⟨areaIndex (3,5,8),true,(126291/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 32, 42, 33, 9],⟨areaIndex (5,8,9),true,(112991/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 50, 60, 55, 12],⟨areaIndex (0,1,8),true,(5797/50000)⟩⟩, .regular ⟨.polynomial 15,[70, 34, 62, 44, 24],⟨areaIndex (2,7,9),true,(96049/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 6, 64, 41, 26],⟨areaIndex (3,5,9),true,(3539/31250)⟩⟩, .regular ⟨.polynomial 17,[66, 35, 64, 8, 25],⟨areaIndex (4,7,9),true,(65061/500000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 36, 2, 4, 18],⟨areaIndex (5,7,9),true,(25351/200000)⟩⟩, .regular ⟨.polynomial 19,[39, 68, 37, 70, 0, 69, 18],⟨areaIndex (5,8,9),true,(27887/200000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 62, 38, 64, 0, 63, 26],⟨areaIndex (5,7,9),true,(32019/250000)⟩⟩, .regular ⟨.polynomial 21,[39, 77, 67, 54, 68, 53, 23],⟨areaIndex (0,7,8),true,(51783/500000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 51, 46, 15, 64, 53, 25],⟨areaIndex (1,7,9),true,(109493/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 68, 62, 57, 66, 52, 30],⟨areaIndex (2,7,9),true,(109219/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(109219/1000000)⟩, ⟨areaIndex (1,7,9),true,(109493/1000000)⟩, ⟨areaIndex (0,7,8),true,(51783/500000)⟩,
   ⟨areaIndex (5,7,9),true,(32019/250000)⟩, ⟨areaIndex (5,8,9),true,(27887/200000)⟩, ⟨areaIndex (5,7,9),true,(25351/200000)⟩,
   ⟨areaIndex (4,7,9),true,(65061/500000)⟩, ⟨areaIndex (3,5,9),true,(3539/31250)⟩, ⟨areaIndex (2,7,9),true,(96049/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5797/50000)⟩, ⟨areaIndex (5,8,9),true,(112991/1000000)⟩, ⟨areaIndex (3,5,8),true,(126291/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 6, 62, 57, 69, 47, 25],⟨areaIndex (1,4,7),true,(112039/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 16, 54, 66, 70, 47, 29],⟨areaIndex (2,4,8),true,(6453/62500)⟩⟩,
   .regular ⟨.polynomial 26,[77, 44, 16, 4, 75, 46, 35],⟨areaIndex (4,7,8),true,(50427/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 77, 68],⟨areaIndex (0,1,4),true,(15097/50000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 6, 48],⟨areaIndex (0,5,7),true,(159647/500000)⟩⟩, .regular ⟨.polynomial 29,[38, 76, 8],⟨areaIndex (0,5,7),false,(642081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 77, 48],⟨areaIndex (0,8,9),true,(144783/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 8, 13],⟨areaIndex (1,4,9),true,(175827/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 69, 52],⟨areaIndex (1,5,7),true,(284319/1000000)⟩⟩, .regular ⟨.polynomial 33,[70, 10, 51],⟨areaIndex (1,8,9),true,(295493/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 64, 56],⟨areaIndex (2,4,5),true,(9039/31250)⟩⟩, .regular ⟨.polynomial 35,[63, 11, 53],⟨areaIndex (2,8,9),true,(295219/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(295219/1000000)⟩, ⟨areaIndex (2,4,5),true,(9039/31250)⟩, ⟨areaIndex (1,8,9),true,(295493/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(284319/1000000)⟩, ⟨areaIndex (1,4,9),true,(175827/500000)⟩, ⟨areaIndex (0,8,9),true,(144783/500000)⟩,
   ⟨areaIndex (0,5,7),false,(642081/1000000)⟩, ⟨areaIndex (0,5,7),true,(159647/500000)⟩, ⟨areaIndex (0,1,4),true,(15097/50000)⟩,
   ⟨areaIndex (4,7,8),true,(50427/500000)⟩, ⟨areaIndex (2,4,8),true,(6453/62500)⟩, ⟨areaIndex (1,4,7),true,(112039/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[53, 78, 87, 22, 32, 47],⟨areaIndex (0,8,9),false,(264893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[54, 79, 88, 23, 87, 6],⟨areaIndex (4,8,9),true,(169519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[49, 0, 8, 89, 11, 34],⟨areaIndex (0,1,8),true,(386/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[50, 1, 9, 90, 91, 88],⟨areaIndex (0,5,8),true,(62197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[51, 2, 10, 91, 54, 43],⟨areaIndex (2,8,9),false,(580397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[52, 3, 11, 92, 52],⟨areaIndex (4,8,9),false,(218513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 63, 21, 2, 92, 33, 25],⟨areaIndex (4,8,9),true,(192761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[53, 23, 91, 15, 103, 37, 89],⟨areaIndex (1,2,7),true,(24931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[54, 25, 14, 4, 104, 38, 90],⟨areaIndex (1,2,8),true,(113937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[8, 64, 93, 24, 100, 33, 29],⟨areaIndex (3,5,7),true,(94271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 65, 94, 25, 96, 3],⟨areaIndex (4,7,9),true,(9729/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(9729/62500)⟩, ⟨areaIndex (3,5,7),true,(94271/500000)⟩, ⟨areaIndex (1,2,8),true,(113937/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24931/250000)⟩, ⟨areaIndex (4,8,9),true,(192761/1000000)⟩, ⟨areaIndex (4,8,9),false,(218513/500000)⟩,
   ⟨areaIndex (2,8,9),false,(580397/1000000)⟩, ⟨areaIndex (0,5,8),true,(62197/500000)⟩, ⟨areaIndex (0,1,8),true,(386/3125)⟩,
   ⟨areaIndex (4,8,9),true,(169519/1000000)⟩, ⟨areaIndex (0,8,9),false,(264893/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 1, 15, 91, 93, 82, 77],⟨areaIndex (2,7,9),true,(149653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[54, 71, 37, 90, 4, 82, 80],⟨areaIndex (2,7,8),true,(11857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[52, 2, 1, 83, 4, 91, 16],⟨areaIndex (1,7,8),true,(62733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[52, 31, 15, 81, 44, 89],⟨areaIndex (1,5,8),true,(103401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[10, 70, 3, 2, 81, 32],⟨areaIndex (5,7,9),true,(29431/200000)⟩⟩, .regular ⟨.polynomial 37,[26, 71],⟨areaIndex (0,4,9),true,(21897/31250)⟩⟩,
   .regular ⟨.polynomial 38,[14, 104, 95],⟨areaIndex (0,1,4),true,(3869/12500)⟩⟩, .regular ⟨.polynomial 0,[65, 102, 7],⟨areaIndex (0,4,7),false,(35683/62500)⟩⟩,
   .regular ⟨.polynomial 39,[5, 33, 74],⟨areaIndex (1,8,9),true,(327959/1000000)⟩⟩, .regular ⟨.polynomial 40,[87, 7, 77],⟨areaIndex (2,5,7),true,(30457/100000)⟩⟩,
   .regular ⟨.polynomial 3,[59, 9, 5],⟨areaIndex (2,5,7),false,(536949/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 10, 77],⟨areaIndex (2,8,9),true,(361223/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(361223/1000000)⟩, ⟨areaIndex (2,5,7),false,(536949/1000000)⟩, ⟨areaIndex (2,5,7),true,(30457/100000)⟩,
   ⟨areaIndex (1,8,9),true,(327959/1000000)⟩, ⟨areaIndex (0,4,7),false,(35683/62500)⟩, ⟨areaIndex (0,1,4),true,(3869/12500)⟩,
   ⟨areaIndex (0,4,9),true,(21897/31250)⟩, ⟨areaIndex (5,7,9),true,(29431/200000)⟩, ⟨areaIndex (1,5,8),true,(103401/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62733/500000)⟩, ⟨areaIndex (2,7,8),true,(11857/100000)⟩, ⟨areaIndex (2,7,9),true,(149653/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[119, 6, 5, 115, 74],⟨areaIndex (0,1,9),true,(15669/100000)⟩⟩, .regular ⟨.polynomial 42,[26, 44, 90, 87, 24],⟨areaIndex (4,5,9),true,(4291/40000)⟩⟩,
   .regular ⟨.polynomial 13,[92, 9, 91, 82, 3],⟨areaIndex (5,8,9),true,(18211/125000)⟩⟩, .regular ⟨.polynomial 14,[113, 6, 32, 104, 20],⟨areaIndex (0,1,8),true,(13141/100000)⟩⟩,
   .regular ⟨.polynomial 16,[116, 2, 112, 89, 74],⟨areaIndex (3,5,9),true,(57633/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 83, 112, 21, 27],⟨areaIndex (4,7,9),true,(156841/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 84, 17, 3, 24],⟨areaIndex (5,7,9),true,(4649/31250)⟩⟩, .regular ⟨.polynomial 19,[87, 13, 85, 118, 0, 117, 11],⟨areaIndex (5,8,9),true,(159417/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[86, 124, 37, 101, 115, 42, 70],⟨areaIndex (0,7,8),true,(10641/100000)⟩⟩, .regular ⟨.polynomial 25,[62, 25, 98, 110, 114, 91, 73],⟨areaIndex (2,4,8),true,(108999/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 88, 8, 1, 16, 90, 79],⟨areaIndex (4,7,8),true,(102641/1000000)⟩⟩, .regular ⟨.polynomial 29,[80, 118, 4],⟨areaIndex (0,5,7),false,(621389/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(621389/1000000)⟩, ⟨areaIndex (4,7,8),true,(102641/1000000)⟩, ⟨areaIndex (2,4,8),true,(108999/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(10641/100000)⟩, ⟨areaIndex (5,8,9),true,(159417/1000000)⟩, ⟨areaIndex (5,7,9),true,(4649/31250)⟩,
   ⟨areaIndex (4,7,9),true,(156841/1000000)⟩, ⟨areaIndex (3,5,9),true,(57633/500000)⟩, ⟨areaIndex (0,1,8),true,(13141/100000)⟩,
   ⟨areaIndex (5,8,9),true,(18211/125000)⟩, ⟨areaIndex (4,5,9),true,(4291/40000)⟩, ⟨areaIndex (0,1,9),true,(15669/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[3, 119, 90],⟨areaIndex (0,8,9),true,(29241/100000)⟩⟩, .regular ⟨.polynomial 34,[3, 103, 95],⟨areaIndex (2,4,5),true,(294999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[90, 115, 124, 10, 13, 84],⟨areaIndex (0,8,9),false,(528449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[85, 31, 2, 125, 126, 123],⟨areaIndex (0,5,8),true,(62421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[86, 32, 3, 126, 89, 78],⟨areaIndex (2,8,9),false,(577269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 97, 8, 1, 23, 15, 11],⟨areaIndex (4,8,9),true,(6439/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 96, 125, 9, 24, 0],⟨areaIndex (4,7,9),true,(19947/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[84, 101, 27, 120, 34, 112, 21],⟨areaIndex (2,7,8),true,(121963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[81, 12, 20, 110, 73, 118],⟨areaIndex (1,5,8),true,(53563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 99, 32, 1, 110, 13],⟨areaIndex (5,7,9),true,(153133/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 100],⟨areaIndex (0,4,9),true,(702491/1000000)⟩⟩, .regular ⟨.polynomial 0,[93, 130, 4],⟨areaIndex (0,4,7),false,(70877/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(70877/125000)⟩, ⟨areaIndex (0,4,9),true,(702491/1000000)⟩, ⟨areaIndex (5,7,9),true,(153133/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53563/500000)⟩, ⟨areaIndex (2,7,8),true,(121963/1000000)⟩, ⟨areaIndex (4,7,9),true,(19947/125000)⟩,
   ⟨areaIndex (4,8,9),true,(6439/31250)⟩, ⟨areaIndex (2,8,9),false,(577269/1000000)⟩, ⟨areaIndex (0,5,8),true,(62421/500000)⟩,
   ⟨areaIndex (0,8,9),false,(528449/1000000)⟩, ⟨areaIndex (2,4,5),true,(294999/1000000)⟩, ⟨areaIndex (0,8,9),true,(29241/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[94, 134, 6],⟨areaIndex (0,8,9),false,(16267/31250)⟩⟩, .regular ⟨.polynomial 2,[94, 132, 3],⟨areaIndex (0,5,7),false,(9641/15625)⟩⟩,
   .regular ⟨.polynomial 40,[116, 6, 106],⟨areaIndex (2,5,7),true,(307963/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 38, 105],⟨areaIndex (2,8,9),true,(45577/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 23, 117, 114, 51],⟨areaIndex (4,5,9),true,(108649/1000000)⟩⟩, .regular ⟨.polynomial 16,[141, 0, 137, 114, 99],⟨areaIndex (3,5,9),true,(57867/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 108, 137, 12, 5],⟨areaIndex (4,7,9),true,(81159/500000)⟩⟩, .regular ⟨.polynomial 19,[111, 8, 109, 142, 9, 141, 7],⟨areaIndex (5,8,9),true,(80763/500000)⟩⟩,
   .regular ⟨.polynomial 21,[110, 148, 19, 125, 139, 22, 94],⟨areaIndex (0,7,8),true,(21517/200000)⟩⟩, .regular ⟨.polynomial 25,[86, 15, 122, 134, 138, 115, 97],⟨areaIndex (2,4,8),true,(111181/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 112, 5, 1, 11, 114, 103],⟨areaIndex (4,7,8),true,(103151/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 142, 113],⟨areaIndex (0,8,9),true,(58717/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(58717/200000)⟩, ⟨areaIndex (4,7,8),true,(103151/1000000)⟩, ⟨areaIndex (2,4,8),true,(111181/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21517/200000)⟩, ⟨areaIndex (5,8,9),true,(80763/500000)⟩, ⟨areaIndex (4,7,9),true,(81159/500000)⟩,
   ⟨areaIndex (3,5,9),true,(57867/500000)⟩, ⟨areaIndex (4,5,9),true,(108649/1000000)⟩, ⟨areaIndex (2,8,9),true,(45577/125000)⟩,
   ⟨areaIndex (2,5,7),true,(307963/1000000)⟩, ⟨areaIndex (0,5,7),false,(9641/15625)⟩, ⟨areaIndex (0,8,9),false,(16267/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[2, 126, 118],⟨areaIndex (2,4,5),true,(297181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[107, 19, 1, 147, 148, 145],⟨areaIndex (0,5,8),true,(125027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[108, 20, 2, 148, 111, 100],⟨areaIndex (2,8,9),false,(575481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 119, 6, 1, 16, 10, 8],⟨areaIndex (4,8,9),true,(209029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 118, 147, 7, 17, 0],⟨areaIndex (4,7,9),true,(162851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[106, 123, 20, 142, 56, 134, 14],⟨areaIndex (2,7,8),true,(122413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[103, 10, 14, 132, 95, 140],⟨areaIndex (1,5,8),true,(107519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 121, 54, 1, 132, 11],⟨areaIndex (5,7,9),true,(154157/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 122],⟨areaIndex (0,4,9),true,(703001/1000000)⟩⟩, .regular ⟨.polynomial 0,[115, 152, 4],⟨areaIndex (0,4,7),false,(563741/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[116, 156, 6],⟨areaIndex (0,8,9),false,(517563/1000000)⟩⟩, .regular ⟨.polynomial 2,[116, 154, 3],⟨areaIndex (0,5,7),false,(77/125)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(77/125)⟩, ⟨areaIndex (0,8,9),false,(517563/1000000)⟩, ⟨areaIndex (0,4,7),false,(563741/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(703001/1000000)⟩, ⟨areaIndex (5,7,9),true,(154157/1000000)⟩, ⟨areaIndex (1,5,8),true,(107519/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(122413/1000000)⟩, ⟨areaIndex (4,7,9),true,(162851/1000000)⟩, ⟨areaIndex (4,8,9),true,(209029/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(575481/1000000)⟩, ⟨areaIndex (0,5,8),true,(125027/1000000)⟩, ⟨areaIndex (2,4,5),true,(297181/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[138, 6, 128],⟨areaIndex (2,5,7),true,(308413/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 60, 127],⟨areaIndex (2,8,9),true,(182533/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 20, 139, 136, 73],⟨areaIndex (4,5,9),true,(2727/25000)⟩⟩, .regular ⟨.polynomial 16,[163, 0, 159, 136, 121],⟨areaIndex (3,5,9),true,(115881/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 130, 159, 12, 5],⟨areaIndex (4,7,9),true,(163881/1000000)⟩⟩, .regular ⟨.polynomial 19,[133, 8, 131, 164, 9, 163, 7],⟨areaIndex (5,8,9),true,(81359/500000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 170, 18, 147, 161, 20, 116],⟨areaIndex (0,7,8),true,(27011/250000)⟩⟩, .regular ⟨.polynomial 25,[108, 15, 144, 156, 160, 137, 119],⟨areaIndex (2,4,8),true,(111671/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[167, 134, 5, 1, 11, 136, 125],⟨areaIndex (4,7,8),true,(51659/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 164, 135],⟨areaIndex (0,8,9),true,(73511/250000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 148, 140],⟨areaIndex (2,4,5),true,(297671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[129, 19, 1, 169, 170, 167],⟨areaIndex (0,5,8),true,(1251/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1251/10000)⟩, ⟨areaIndex (2,4,5),true,(297671/1000000)⟩, ⟨areaIndex (0,8,9),true,(73511/250000)⟩,
   ⟨areaIndex (4,7,8),true,(51659/500000)⟩, ⟨areaIndex (2,4,8),true,(111671/1000000)⟩, ⟨areaIndex (0,7,8),true,(27011/250000)⟩,
   ⟨areaIndex (5,8,9),true,(81359/500000)⟩, ⟨areaIndex (4,7,9),true,(163881/1000000)⟩, ⟨areaIndex (3,5,9),true,(115881/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2727/25000)⟩, ⟨areaIndex (2,8,9),true,(182533/500000)⟩, ⟨areaIndex (2,5,7),true,(308413/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[130, 20, 2, 170, 133, 122],⟨areaIndex (2,8,9),false,(14377/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 141, 6, 1, 16, 10, 8],⟨areaIndex (4,8,9),true,(1679/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 140, 169, 7, 17, 0],⟨areaIndex (4,7,9),true,(164033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[128, 145, 20, 164, 78, 156, 14],⟨areaIndex (2,7,8),true,(15309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[125, 10, 14, 154, 117, 162],⟨areaIndex (1,5,8),true,(107741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 143, 76, 1, 154, 11],⟨areaIndex (5,7,9),true,(6183/40000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 144],⟨areaIndex (0,4,9),true,(10987/15625)⟩⟩, .regular ⟨.polynomial 0,[137, 174, 4],⟨areaIndex (0,4,7),false,(562559/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[138, 178, 6],⟨areaIndex (0,8,9),false,(516717/1000000)⟩⟩, .regular ⟨.polynomial 2,[138, 176, 3],⟨areaIndex (0,5,7),false,(307791/500000)⟩⟩,
   .regular ⟨.polynomial 40,[160, 6, 150],⟨areaIndex (2,5,7),true,(38559/125000)⟩⟩, .regular ⟨.polynomial 41,[7, 82, 149],⟨areaIndex (2,8,9),true,(2921/8000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2921/8000)⟩, ⟨areaIndex (2,5,7),true,(38559/125000)⟩, ⟨areaIndex (0,5,7),false,(307791/500000)⟩,
   ⟨areaIndex (0,8,9),false,(516717/1000000)⟩, ⟨areaIndex (0,4,7),false,(562559/1000000)⟩, ⟨areaIndex (0,4,9),true,(10987/15625)⟩,
   ⟨areaIndex (5,7,9),true,(6183/40000)⟩, ⟨areaIndex (1,5,8),true,(107741/1000000)⟩, ⟨areaIndex (2,7,8),true,(15309/125000)⟩,
   ⟨areaIndex (4,7,9),true,(164033/1000000)⟩, ⟨areaIndex (4,8,9),true,(1679/8000)⟩, ⟨areaIndex (2,8,9),false,(14377/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[13, 20, 161, 158, 95],⟨areaIndex (4,5,9),true,(109191/1000000)⟩⟩, .regular ⟨.polynomial 16,[185, 0, 181, 158, 143],⟨areaIndex (3,5,9),true,(115919/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 152, 181, 12, 5],⟨areaIndex (4,7,9),true,(164331/1000000)⟩⟩, .regular ⟨.polynomial 19,[155, 8, 153, 186, 9, 185, 7],⟨areaIndex (5,8,9),true,(40789/250000)⟩⟩,
   .regular ⟨.polynomial 21,[154, 192, 18, 169, 183, 20, 138],⟨areaIndex (0,7,8),true,(54087/500000)⟩⟩, .regular ⟨.polynomial 25,[130, 15, 166, 178, 182, 159, 141],⟨areaIndex (2,4,8),true,(11181/100000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 156, 5, 1, 11, 158, 147],⟨areaIndex (4,7,8),true,(51683/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 186, 157],⟨areaIndex (0,8,9),true,(147087/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 170, 162],⟨areaIndex (2,4,5),true,(29781/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[151, 19, 1, 191, 192, 189],⟨areaIndex (0,5,8),true,(391/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[152, 20, 2, 192, 155, 144],⟨areaIndex (2,8,9),false,(287483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 163, 6, 1, 16, 10, 8],⟨areaIndex (4,8,9),true,(105067/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(105067/500000)⟩, ⟨areaIndex (2,8,9),false,(287483/500000)⟩, ⟨areaIndex (0,5,8),true,(391/3125)⟩,
   ⟨areaIndex (2,4,5),true,(29781/100000)⟩, ⟨areaIndex (0,8,9),true,(147087/500000)⟩, ⟨areaIndex (4,7,8),true,(51683/500000)⟩,
   ⟨areaIndex (2,4,8),true,(11181/100000)⟩, ⟨areaIndex (0,7,8),true,(54087/500000)⟩, ⟨areaIndex (5,8,9),true,(40789/250000)⟩,
   ⟨areaIndex (4,7,9),true,(164331/1000000)⟩, ⟨areaIndex (3,5,9),true,(115919/1000000)⟩, ⟨areaIndex (4,5,9),true,(109191/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 162, 191, 7, 17, 0],⟨areaIndex (4,7,9),true,(82189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[150, 167, 20, 186, 100, 178, 14],⟨areaIndex (2,7,8),true,(1531/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[147, 10, 14, 176, 139, 184],⟨areaIndex (1,5,8),true,(107823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 165, 98, 1, 176, 11],⟨areaIndex (5,7,9),true,(967/6250)⟩⟩,
   .regular ⟨.polynomial 37,[9, 166],⟨areaIndex (0,4,9),true,(43951/62500)⟩⟩, .regular ⟨.polynomial 0,[159, 196, 4],⟨areaIndex (0,4,7),false,(281107/500000)⟩⟩,
   .regular ⟨.polynomial 1,[160, 200, 6],⟨areaIndex (0,8,9),false,(258229/500000)⟩⟩, .regular ⟨.polynomial 2,[160, 198, 3],⟨areaIndex (0,5,7),false,(615437/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[182, 6, 172],⟨areaIndex (2,5,7),true,(964/3125)⟩⟩, .regular ⟨.polynomial 42,[12, 19, 182, 179, 116],⟨areaIndex (4,5,9),true,(109221/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[206, 0, 202, 179, 164],⟨areaIndex (3,5,9),true,(115929/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 173, 202, 11, 4],⟨areaIndex (4,7,9),true,(164469/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(164469/1000000)⟩, ⟨areaIndex (3,5,9),true,(115929/1000000)⟩, ⟨areaIndex (4,5,9),true,(109221/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(964/3125)⟩, ⟨areaIndex (0,5,7),false,(615437/1000000)⟩, ⟨areaIndex (0,8,9),false,(258229/500000)⟩,
   ⟨areaIndex (0,4,7),false,(281107/500000)⟩, ⟨areaIndex (0,4,9),true,(43951/62500)⟩, ⟨areaIndex (5,7,9),true,(967/6250)⟩,
   ⟨areaIndex (1,5,8),true,(107823/1000000)⟩, ⟨areaIndex (2,7,8),true,(1531/12500)⟩, ⟨areaIndex (4,7,9),true,(82189/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[176, 7, 174, 207, 8, 206, 6],⟨areaIndex (5,8,9),true,(20411/125000)⟩⟩, .regular ⟨.polynomial 21,[175, 213, 17, 190, 204, 19, 159],⟨areaIndex (0,7,8),true,(108211/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[151, 14, 187, 199, 203, 180, 162],⟨areaIndex (2,4,8),true,(27963/250000)⟩⟩, .regular ⟨.polynomial 26,[210, 177, 5, 1, 10, 179, 168],⟨areaIndex (4,7,8),true,(103379/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 207, 178],⟨areaIndex (0,8,9),true,(294211/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 191, 183],⟨areaIndex (2,4,5),true,(74463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[172, 18, 1, 212, 213, 210],⟨areaIndex (0,5,8),true,(62563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[173, 19, 2, 213, 176, 165],⟨areaIndex (2,8,9),false,(574931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 184, 6, 1, 15, 10, 8],⟨areaIndex (4,8,9),true,(210213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[170, 187, 18, 206, 120, 198, 12],⟨areaIndex (2,7,8),true,(122481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 184, 117, 0, 195, 9],⟨areaIndex (5,7,9),true,(154763/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 185],⟨areaIndex (0,4,9),true,(703229/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(703229/1000000)⟩, ⟨areaIndex (5,7,9),true,(154763/1000000)⟩, ⟨areaIndex (2,7,8),true,(122481/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(210213/1000000)⟩, ⟨areaIndex (2,8,9),false,(574931/1000000)⟩, ⟨areaIndex (0,5,8),true,(62563/500000)⟩,
   ⟨areaIndex (2,4,5),true,(74463/250000)⟩, ⟨areaIndex (0,8,9),true,(294211/1000000)⟩, ⟨areaIndex (4,7,8),true,(103379/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27963/250000)⟩, ⟨areaIndex (0,7,8),true,(108211/1000000)⟩, ⟨areaIndex (5,8,9),true,(20411/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[178, 218, 3],⟨areaIndex (0,8,9),false,(516379/1000000)⟩⟩, .regular ⟨.polynomial 2,[178, 216, 2],⟨areaIndex (0,5,7),false,(307697/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 15, 199, 196, 133],⟨areaIndex (4,5,9),true,(10923/100000)⟩⟩, .regular ⟨.polynomial 16,[223, 0, 219, 196, 181],⟨areaIndex (3,5,9),true,(28983/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 190, 219, 7, 3],⟨areaIndex (4,7,9),true,(164511/1000000)⟩⟩, .regular ⟨.polynomial 21,[191, 229, 12, 206, 220, 14, 175],⟨areaIndex (0,7,8),true,(108221/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[167, 9, 203, 215, 219, 196, 178],⟨areaIndex (2,4,8),true,(22373/200000)⟩⟩, .regular ⟨.polynomial 26,[226, 193, 4, 1, 7, 195, 184],⟨areaIndex (4,7,8),true,(103383/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 223, 194],⟨areaIndex (0,8,9),true,(294221/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 207, 199],⟨areaIndex (2,4,5),true,(59573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[188, 13, 1, 228, 229, 226],⟨areaIndex (0,5,8),true,(15641/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 199, 5, 0, 11, 8, 6],⟨areaIndex (4,8,9),true,(210237/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(210237/1000000)⟩, ⟨areaIndex (0,5,8),true,(15641/125000)⟩, ⟨areaIndex (2,4,5),true,(59573/200000)⟩,
   ⟨areaIndex (0,8,9),true,(294221/1000000)⟩, ⟨areaIndex (4,7,8),true,(103383/1000000)⟩, ⟨areaIndex (2,4,8),true,(22373/200000)⟩,
   ⟨areaIndex (0,7,8),true,(108221/1000000)⟩, ⟨areaIndex (4,7,9),true,(164511/1000000)⟩, ⟨areaIndex (3,5,9),true,(28983/250000)⟩,
   ⟨areaIndex (4,5,9),true,(10923/100000)⟩, ⟨areaIndex (0,5,7),false,(307697/500000)⟩, ⟨areaIndex (0,8,9),false,(516379/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[4, 198],⟨areaIndex (0,4,9),true,(703233/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 9, 210, 207, 144],⟨areaIndex (4,5,9),true,(6827/62500)⟩⟩,
   .regular ⟨.polynomial 16,[234, 0, 230, 207, 192],⟨areaIndex (3,5,9),true,(115933/1000000)⟩⟩, .regular ⟨.polynomial 21,[201, 239, 6, 216, 230, 8, 185],⟨areaIndex (0,7,8),true,(4329/40000)⟩⟩,
   .regular ⟨.polynomial 25,[177, 4, 213, 225, 229, 206, 188],⟨areaIndex (2,4,8),true,(111869/1000000)⟩⟩, .regular ⟨.polynomial 26,[236, 203, 3, 1, 4, 205, 194],⟨areaIndex (4,7,8),true,(12923/125000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 233, 204],⟨areaIndex (0,8,9),true,(11769/40000)⟩⟩, .regular ⟨.polynomial 34,[2, 217, 209],⟨areaIndex (2,4,5),true,(297869/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 206],⟨areaIndex (0,4,9),true,(351617/500000)⟩⟩, .regular ⟨.polynomial 42,[1, 6, 218, 215, 152],⟨areaIndex (4,5,9),true,(109233/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[208, 246, 3, 223, 237, 5, 192],⟨areaIndex (0,7,8),true,(54113/500000)⟩⟩, .regular ⟨.polynomial 26,[242, 209, 1, 0, 2, 211, 200],⟨areaIndex (4,7,8),true,(20677/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20677/200000)⟩, ⟨areaIndex (0,7,8),true,(54113/500000)⟩, ⟨areaIndex (4,5,9),true,(109233/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(351617/500000)⟩, ⟨areaIndex (2,4,5),true,(297869/1000000)⟩, ⟨areaIndex (0,8,9),true,(11769/40000)⟩,
   ⟨areaIndex (4,7,8),true,(12923/125000)⟩, ⟨areaIndex (2,4,8),true,(111869/1000000)⟩, ⟨areaIndex (0,7,8),true,(4329/40000)⟩,
   ⟨areaIndex (3,5,9),true,(115933/1000000)⟩, ⟨areaIndex (4,5,9),true,(6827/62500)⟩, ⟨areaIndex (0,4,9),true,(703233/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[0, 210],⟨areaIndex (0,4,9),true,(140647/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(140647/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(863157/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(140647/200000)⟩, ⟨areaIndex (0,7,8),true,(54113/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage2
