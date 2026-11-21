module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((377123/1000000),(300983/500000)), ((149307/1000000),(78551/200000)), ((149363/250000),(220187/250000)), ((159283/250000),(907/1000)), ((155519/1000000),(78551/200000)), ((831551/1000000),(1)), ((17021/100000),(563789/1000000)), ((63571/500000),(482877/1000000)), ((745333/1000000),(108259/125000)), ((16437/50000),(130977/200000)), ((122811/500000),(104023/200000)), ((106733/200000),(771577/1000000)), ((2426/3125),(1)), ((63571/500000),(112163/250000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,8) false,
   Bracket.fact (3,6,8) false, Bracket.fact (0,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (0,6,9) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(147076929581/250000000000)⟩, ⟨areaIndex (3,5,9),false,(10008253/12500000)⟩, ⟨areaIndex (3,4,9),false,(339688751849/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(41912252169/62500000000)⟩, ⟨areaIndex (2,5,7),false,(32994117651/50000000000)⟩, ⟨areaIndex (2,4,5),false,(474956932857/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(236109241/250000000)⟩, ⟨areaIndex (2,3,4),false,(803381231/1000000000)⟩, ⟨areaIndex (1,5,9),false,(229419971041/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(106237899237/125000000000)⟩, ⟨areaIndex (1,4,7),false,(8934035839/12500000000)⟩, ⟨areaIndex (1,3,5),false,(986114449/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(52920946001/62500000000)⟩, ⟨areaIndex (1,2,5),false,(731441/1000000)⟩, ⟨areaIndex (1,2,4),false,(731441/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(663416987/1000000000)⟩, ⟨areaIndex (0,5,9),false,(622877/1000000)⟩, ⟨areaIndex (0,5,7),false,(67432041143/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,4),false,(582440660329/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(108828010679/125000000000)⟩,
   ⟨areaIndex (0,1,7),false,(542130099397/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(220151306503/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(107541989019/250000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(38618148703/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(151038393131/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(21847924901/200000000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(166422497423/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(20802187163/100000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(133116474267/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(1160025219/10000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(415944163763/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (147076929581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (10008253/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (339688751849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (41912252169/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (32994117651/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (474956932857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236109241/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (803381231/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (229419971041/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (106237899237/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (8934035839/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986114449/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (52920946001/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (731441/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (731441/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (663416987/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (67432041143/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (582440660329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (108828010679/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (542130099397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (220151306503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (107541989019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (38618148703/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151038393131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (21847924901/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (166422497423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (20802187163/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (133116474267/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (1160025219/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (415944163763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 2 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 6 1 2 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 6 1 2 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 1 2 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 8 1 3 5 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 3 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 5 0 3 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 3 0 4 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 3 1 5 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 6 0 1 5 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 6 1 5 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 7 0 1 3 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,6,7)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,6,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,5,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[(0,1,2),(1,2,8)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,5,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,4,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,6) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,5,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,8,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 6 1 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 8 1 3 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 4 0 1 3 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 8 1 3 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 9 0 2 3 4

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 8 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,3,6)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,5,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms69 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (0,3,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (0,4,7) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 0 1 5 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 9 1 2 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,3,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,3,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,3,4) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,5,7) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (3,4,9) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 8 0 1 3 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,4,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 54, 42],⟨areaIndex (1,2,7),false,(477417/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 52, 40],⟨areaIndex (1,2,4),true,(295239/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 53, 41],⟨areaIndex (1,2,8),false,(545441/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 45, 41],⟨areaIndex (3,5,7),false,(572437/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[83, 68, 81, 76, 25],⟨areaIndex (0,2,5),true,(44817/250000)⟩⟩, .regular ⟨.polynomial 4,[84, 54, 82, 65, 26],⟨areaIndex (1,2,5),true,(373111/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 55, 60, 58, 17],⟨areaIndex (1,4,7),true,(44193/100000)⟩⟩, .regular ⟨.polynomial 6,[2, 50, 80, 51, 27],⟨areaIndex (2,5,6),true,(131581/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 46, 50, 0, 14],⟨areaIndex (2,6,7),true,(95377/1000000)⟩⟩, .regular ⟨.polynomial 8,[87, 51, 83, 63, 24],⟨areaIndex (0,3,7),true,(132951/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 52, 64, 55, 25],⟨areaIndex (3,4,7),true,(145427/1000000)⟩⟩, .regular ⟨.polynomial 10,[67, 53, 65, 55, 26],⟨areaIndex (3,5,7),true,(12697/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12697/62500)⟩, ⟨areaIndex (3,4,7),true,(145427/1000000)⟩, ⟨areaIndex (0,3,7),true,(132951/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(95377/1000000)⟩, ⟨areaIndex (2,5,6),true,(131581/1000000)⟩, ⟨areaIndex (1,4,7),true,(44193/100000)⟩,
   ⟨areaIndex (1,2,5),true,(373111/1000000)⟩, ⟨areaIndex (0,2,5),true,(44817/250000)⟩, ⟨areaIndex (3,5,7),false,(572437/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(545441/1000000)⟩, ⟨areaIndex (1,2,4),true,(295239/1000000)⟩, ⟨areaIndex (1,2,7),false,(477417/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 44, 65, 45, 24],⟨areaIndex (3,5,9),true,(6987/25000)⟩⟩, .regular ⟨.polynomial 12,[70, 52, 64, 58, 27],⟨areaIndex (3,4,8),true,(131903/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 39, 63, 51, 18],⟨areaIndex (1,5,8),true,(18799/125000)⟩⟩, .regular ⟨.polynomial 14,[67, 3, 64, 48, 26],⟨areaIndex (4,5,7),true,(48637/500000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 54, 65, 58, 12],⟨areaIndex (1,2,7),true,(39519/250000)⟩⟩, .regular ⟨.polynomial 16,[71, 41, 66, 46, 13],⟨areaIndex (1,7,9),true,(63929/500000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 44, 0, 2, 28],⟨areaIndex (5,7,9),true,(21541/200000)⟩⟩, .regular ⟨.polynomial 18,[17, 90, 58, 97, 70, 93, 38],⟨areaIndex (1,2,8),true,(198577/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 91, 45, 94, 57, 10, 38],⟨areaIndex (2,7,8),true,(8813/62500)⟩⟩, .regular ⟨.polynomial 20,[58, 91, 44, 95, 57, 92, 39],⟨areaIndex (2,8,9),true,(81407/500000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 98, 71, 95, 5, 87, 35],⟨areaIndex (0,6,7),true,(35953/250000)⟩⟩, .regular ⟨.polynomial 22,[59, 99, 71, 96, 81, 88, 36],⟨areaIndex (0,6,9),true,(135537/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(135537/1000000)⟩, ⟨areaIndex (0,6,7),true,(35953/250000)⟩, ⟨areaIndex (2,8,9),true,(81407/500000)⟩,
   ⟨areaIndex (2,7,8),true,(8813/62500)⟩, ⟨areaIndex (1,2,8),true,(198577/1000000)⟩, ⟨areaIndex (5,7,9),true,(21541/200000)⟩,
   ⟨areaIndex (1,7,9),true,(63929/500000)⟩, ⟨areaIndex (1,2,7),true,(39519/250000)⟩, ⟨areaIndex (4,5,7),true,(48637/500000)⟩,
   ⟨areaIndex (1,5,8),true,(18799/125000)⟩, ⟨areaIndex (3,4,8),true,(131903/1000000)⟩, ⟨areaIndex (3,5,9),true,(6987/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[86, 87, 68, 99, 18, 95, 35],⟨areaIndex (0,2,8),true,(143139/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 100, 74, 96, 79, 88, 36],⟨areaIndex (0,7,8),true,(98119/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[49, 83, 54, 78, 13, 77, 35],⟨areaIndex (3,5,8),true,(73869/500000)⟩⟩, .regular ⟨.polynomial 26,[98, 75, 55, 104, 97, 12, 38],⟨areaIndex (0,8,9),true,(134313/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[96, 69, 54, 102, 94, 70, 35],⟨areaIndex (0,7,9),true,(66233/500000)⟩⟩, .regular ⟨.polynomial 28,[78, 70, 10, 91, 77, 71, 35],⟨areaIndex (1,7,9),true,(33699/200000)⟩⟩,
   .regular ⟨.polynomial 29,[107, 21, 79, 103, 94, 91, 51],⟨areaIndex (2,5,6),true,(7331/40000)⟩⟩, .regular ⟨.polynomial 30,[80, 66, 12, 92, 1, 0, 39],⟨areaIndex (2,6,7),true,(114897/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 57, 103, 81, 107, 20, 49],⟨areaIndex (1,3,8),true,(117517/500000)⟩⟩, .regular ⟨.polynomial 32,[66, 67, 73, 62, 77, 59, 40],⟨areaIndex (5,7,9),true,(617/5000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 11, 81],⟨areaIndex (0,1,7),true,(82453/250000)⟩⟩, .regular ⟨.polynomial 34,[111, 11, 81],⟨areaIndex (0,1,9),true,(321537/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(321537/1000000)⟩, ⟨areaIndex (0,1,7),true,(82453/250000)⟩, ⟨areaIndex (5,7,9),true,(617/5000)⟩,
   ⟨areaIndex (1,3,8),true,(117517/500000)⟩, ⟨areaIndex (2,6,7),true,(114897/1000000)⟩, ⟨areaIndex (2,5,6),true,(7331/40000)⟩,
   ⟨areaIndex (1,7,9),true,(33699/200000)⟩, ⟨areaIndex (0,7,9),true,(66233/500000)⟩, ⟨areaIndex (0,8,9),true,(134313/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(73869/500000)⟩, ⟨areaIndex (0,7,8),true,(98119/1000000)⟩, ⟨areaIndex (0,2,8),true,(143139/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[107, 103, 22],⟨areaIndex (0,3,4),true,(317903/1000000)⟩⟩, .regular ⟨.polynomial 36,[108, 100, 10],⟨areaIndex (0,3,5),true,(166869/500000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 9, 67],⟨areaIndex (0,3,9),true,(358417/1000000)⟩⟩, .regular ⟨.polynomial 38,[102, 13, 64],⟨areaIndex (0,5,7),true,(284119/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 94, 82],⟨areaIndex (1,2,3),true,(86019/250000)⟩⟩, .regular ⟨.polynomial 40,[21, 92, 80],⟨areaIndex (1,2,4),true,(384577/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[96, 12, 71],⟨areaIndex (1,3,9),true,(70899/200000)⟩⟩, .regular ⟨.polynomial 42,[85, 11, 74],⟨areaIndex (2,3,6),true,(300897/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[81, 23, 69],⟨areaIndex (2,5,7),true,(10219/31250)⟩⟩, .regular ⟨.polynomial 44,[82, 23, 68],⟨areaIndex (2,5,9),true,(174407/500000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 75, 72],⟨areaIndex (3,4,9),true,(331427/1000000)⟩⟩, .regular ⟨.polynomial 46,[35, 76, 13],⟨areaIndex (3,5,9),true,(13111/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13111/31250)⟩, ⟨areaIndex (3,4,9),true,(331427/1000000)⟩, ⟨areaIndex (2,5,9),true,(174407/500000)⟩,
   ⟨areaIndex (2,5,7),true,(10219/31250)⟩, ⟨areaIndex (2,3,6),true,(300897/1000000)⟩, ⟨areaIndex (1,3,9),true,(70899/200000)⟩,
   ⟨areaIndex (1,2,4),true,(384577/1000000)⟩, ⟨areaIndex (1,2,3),true,(86019/250000)⟩, ⟨areaIndex (0,5,7),true,(284119/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(358417/1000000)⟩, ⟨areaIndex (0,3,5),true,(166869/500000)⟩, ⟨areaIndex (0,3,4),true,(317903/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (0,1,2), areaIndex (1,2,8), areaIndex (0,1,8), (1023/1000)⟩ [127, 45] ⟨areaIndex (0,1,8),true,(130243/1000000)⟩, .support 48 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [2, 49] ⟨areaIndex (3,4,8),true,(140829/1000000)⟩,
   .regular ⟨.polynomial 49,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[91],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[74, 113, 125, 128, 14, 108, 96],⟨areaIndex (3,5,6),true,(9977/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[75, 114, 126, 129, 13, 102, 8],⟨areaIndex (5,6,7),true,(47469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[73, 4, 121, 125, 133, 13, 12],⟨areaIndex (1,2,8),true,(38281/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[73, 28, 118, 126, 20, 109, 104],⟨areaIndex (1,7,8),true,(119451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[74, 29, 119, 127, 20, 13, 104],⟨areaIndex (1,8,9),true,(382069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[73, 80, 29, 120, 20, 90, 10],⟨areaIndex (3,4,8),true,(81089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[73, 100, 112, 41, 9, 33, 129],⟨areaIndex (0,7,8),true,(105249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[74, 101, 113, 42, 72, 70],⟨areaIndex (1,5,7),false,(812177/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(812177/1000000)⟩, ⟨areaIndex (0,7,8),true,(105249/1000000)⟩, ⟨areaIndex (3,4,8),true,(81089/500000)⟩,
   ⟨areaIndex (1,8,9),true,(382069/1000000)⟩, ⟨areaIndex (1,7,8),true,(119451/500000)⟩, ⟨areaIndex (1,2,8),true,(38281/125000)⟩,
   ⟨areaIndex (5,6,7),true,(47469/125000)⟩, ⟨areaIndex (3,5,6),true,(9977/20000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,8),true,(140829/1000000)⟩, ⟨areaIndex (0,1,8),true,(130243/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[75, 102, 114, 43, 54, 9],⟨areaIndex (2,5,7),false,(150101/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[76, 103, 115, 44, 113, 101, 94],⟨areaIndex (4,5,7),true,(127691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[76, 101, 113, 7, 32, 96, 88],⟨areaIndex (7,8,9),true,(51299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 5, 114, 30, 140, 25, 132],⟨areaIndex (0,5,8),true,(119441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[75, 11, 114, 119, 21, 112],⟨areaIndex (1,6,9),true,(98883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[5, 11, 112, 115, 123, 19, 99],⟨areaIndex (2,6,9),true,(30573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[6, 91, 10, 51, 124, 20, 100],⟨areaIndex (2,8,9),true,(168247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[75, 90, 10, 52, 124, 100, 20],⟨areaIndex (3,4,8),true,(46047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[76, 91, 11, 53, 61, 6, 94],⟨areaIndex (4,7,8),true,(35701/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 94, 48, 106, 148, 146, 34],⟨areaIndex (0,1,8),true,(158491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[73, 93, 3, 107, 114, 22],⟨areaIndex (3,5,8),true,(15443/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[73, 97, 100, 60, 115, 111, 25],⟨areaIndex (2,5,7),true,(350753/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(350753/1000000)⟩, ⟨areaIndex (3,5,8),true,(15443/100000)⟩, ⟨areaIndex (0,1,8),true,(158491/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(35701/250000)⟩, ⟨areaIndex (3,4,8),true,(46047/250000)⟩, ⟨areaIndex (2,8,9),true,(168247/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(30573/250000)⟩, ⟨areaIndex (1,6,9),true,(98883/1000000)⟩, ⟨areaIndex (0,5,8),true,(119441/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(51299/500000)⟩, ⟨areaIndex (4,5,7),true,(127691/1000000)⟩, ⟨areaIndex (2,5,7),false,(150101/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[74, 98, 101, 61, 1, 99, 95],⟨areaIndex (5,7,8),true,(101409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[74, 39, 102, 61, 29, 42, 7],⟨areaIndex (2,6,7),true,(78451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[74, 11, 103, 104, 33, 19, 132],⟨areaIndex (1,2,7),true,(2664/15625)⟩⟩, .regular ⟨.polynomial 51,[105, 2],⟨areaIndex (2,3,5),true,(701259/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[147, 143, 8],⟨areaIndex (0,3,4),true,(92547/250000)⟩⟩, .regular ⟨.polynomial 53,[148, 13, 6],⟨areaIndex (0,3,5),true,(366871/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 19, 5],⟨areaIndex (0,5,7),true,(326099/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 133, 121],⟨areaIndex (1,2,3),true,(22281/62500)⟩⟩,
   .regular ⟨.polynomial 1,[25, 131, 119],⟨areaIndex (1,2,4),true,(61531/125000)⟩⟩, .regular ⟨.polynomial 55,[132, 25, 12],⟨areaIndex (1,4,7),true,(237353/500000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 124, 10],⟨areaIndex (3,5,7),false,(463247/1000000)⟩⟩, .regular ⟨.polynomial 56,[125, 9, 114],⟨areaIndex (2,3,6),true,(171451/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(171451/500000)⟩, ⟨areaIndex (3,5,7),false,(463247/1000000)⟩, ⟨areaIndex (1,4,7),true,(237353/500000)⟩,
   ⟨areaIndex (1,2,4),true,(61531/125000)⟩, ⟨areaIndex (1,2,3),true,(22281/62500)⟩, ⟨areaIndex (0,5,7),true,(326099/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366871/1000000)⟩, ⟨areaIndex (0,3,4),true,(92547/250000)⟩, ⟨areaIndex (2,3,5),true,(701259/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2664/15625)⟩, ⟨areaIndex (2,6,7),true,(78451/500000)⟩, ⟨areaIndex (5,7,8),true,(101409/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[121, 17, 107],⟨areaIndex (2,5,9),true,(354247/1000000)⟩⟩, .regular ⟨.polynomial 58,[115, 114, 22],⟨areaIndex (3,8,9),true,(144299/500000)⟩⟩,
   .regular ⟨.polynomial 4,[165, 135, 163, 11, 107],⟨areaIndex (1,2,5),true,(77281/200000)⟩⟩, .regular ⟨.polynomial 10,[143, 129, 141, 11, 102],⟨areaIndex (3,5,7),true,(20417/100000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 15, 137, 125, 27],⟨areaIndex (1,5,8),true,(172761/1000000)⟩⟩, .regular ⟨.polynomial 15,[143, 17, 138, 131, 6],⟨areaIndex (1,2,7),true,(209741/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 161, 17, 164, 127, 80, 108],⟨areaIndex (2,7,8),true,(158909/1000000)⟩⟩, .regular ⟨.polynomial 20,[128, 52, 114, 165, 6, 162, 109],⟨areaIndex (2,8,9),true,(92953/500000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 157, 16, 168, 148, 165, 105],⟨areaIndex (0,3,6),true,(230509/1000000)⟩⟩, .regular ⟨.polynomial 21,[21, 169, 142, 166, 3, 158, 106],⟨areaIndex (0,6,7),true,(9969/62500)⟩⟩,
   .regular ⟨.polynomial 22,[9, 170, 142, 167, 152, 159, 107],⟨areaIndex (0,6,9),true,(29021/200000)⟩⟩, .regular ⟨.polynomial 23,[15, 31, 19, 25, 8, 166, 106],⟨areaIndex (0,2,8),true,(192329/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(192329/1000000)⟩, ⟨areaIndex (0,6,9),true,(29021/200000)⟩, ⟨areaIndex (0,6,7),true,(9969/62500)⟩,
   ⟨areaIndex (0,3,6),true,(230509/1000000)⟩, ⟨areaIndex (2,8,9),true,(92953/500000)⟩, ⟨areaIndex (2,7,8),true,(158909/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(209741/1000000)⟩, ⟨areaIndex (1,5,8),true,(172761/1000000)⟩, ⟨areaIndex (3,5,7),true,(20417/100000)⟩,
   ⟨areaIndex (1,2,5),true,(77281/200000)⟩, ⟨areaIndex (3,8,9),true,(144299/500000)⟩, ⟨areaIndex (2,5,9),true,(354247/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[8, 26, 145, 167, 150, 32, 107],⟨areaIndex (0,7,8),true,(10953/100000)⟩⟩, .regular ⟨.polynomial 60,[49, 27, 145, 168, 54, 33, 108],⟨areaIndex (0,8,9),true,(175819/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[147, 139, 64, 18, 146, 140, 47],⟨areaIndex (1,7,9),true,(95411/500000)⟩⟩, .regular ⟨.polynomial 61,[177, 139, 21, 18, 176, 144, 110],⟨areaIndex (0,2,4),true,(68277/200000)⟩⟩,
   .regular ⟨.polynomial 29,[177, 26, 149, 173, 21, 161, 121],⟨areaIndex (2,5,6),true,(201909/1000000)⟩⟩, .regular ⟨.polynomial 62,[158, 124, 54, 12, 58, 128, 110],⟨areaIndex (3,5,8),true,(172607/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[176, 128, 25, 136, 2, 131, 50],⟨areaIndex (0,7,9),true,(32093/200000)⟩⟩, .regular ⟨.polynomial 32,[136, 137, 143, 132, 27, 129, 51],⟨areaIndex (5,7,9),true,(138437/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[149, 127, 137, 12, 144, 18, 53],⟨areaIndex (4,8,9),true,(18993/125000)⟩⟩, .regular ⟨.polynomial 65,[181, 12, 160],⟨areaIndex (0,1,3),true,(416509/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[182, 12, 153],⟨areaIndex (0,1,7),true,(10797/31250)⟩⟩, .regular ⟨.polynomial 34,[183, 12, 42],⟨areaIndex (0,1,9),true,(84247/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(84247/250000)⟩, ⟨areaIndex (0,1,7),true,(10797/31250)⟩, ⟨areaIndex (0,1,3),true,(416509/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18993/125000)⟩, ⟨areaIndex (5,7,9),true,(138437/1000000)⟩, ⟨areaIndex (0,7,9),true,(32093/200000)⟩,
   ⟨areaIndex (3,5,8),true,(172607/1000000)⟩, ⟨areaIndex (2,5,6),true,(201909/1000000)⟩, ⟨areaIndex (0,2,4),true,(68277/200000)⟩,
   ⟨areaIndex (1,7,9),true,(95411/500000)⟩, ⟨areaIndex (0,8,9),true,(175819/1000000)⟩, ⟨areaIndex (0,7,8),true,(10953/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[175, 10, 3],⟨areaIndex (0,4,9),true,(420763/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 12, 36],⟨areaIndex (0,5,7),true,(16519/50000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 12, 133],⟨areaIndex (0,5,9),true,(19413/50000)⟩⟩, .regular ⟨.polynomial 39,[21, 165, 153],⟨areaIndex (1,2,3),true,(395741/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[166, 13, 141],⟨areaIndex (1,3,9),true,(188411/500000)⟩⟩, .regular ⟨.polynomial 43,[150, 22, 40],⟨areaIndex (2,5,7),true,(176659/500000)⟩⟩,
   .regular ⟨.polynomial 44,[151, 22, 137],⟨areaIndex (2,5,9),true,(185953/500000)⟩⟩, .regular ⟨.polynomial 46,[27, 144, 11],⟨areaIndex (3,5,9),true,(435607/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4],⟨areaIndex (1,2,5),true,(395741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[139, 178, 190, 193, 7, 166, 3],⟨areaIndex (5,6,7),true,(103007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[137, 50, 185, 189, 197, 6, 37],⟨areaIndex (1,2,8),true,(33169/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[137, 17, 55, 190, 12, 173, 168],⟨areaIndex (1,7,8),true,(50541/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(50541/200000)⟩, ⟨areaIndex (1,2,8),true,(33169/100000)⟩, ⟨areaIndex (5,6,7),true,(103007/250000)⟩,
   ⟨areaIndex (1,2,5),true,(395741/1000000)⟩, ⟨areaIndex (3,5,9),true,(435607/1000000)⟩, ⟨areaIndex (2,5,9),true,(185953/500000)⟩,
   ⟨areaIndex (2,5,7),true,(176659/500000)⟩, ⟨areaIndex (1,3,9),true,(188411/500000)⟩, ⟨areaIndex (1,2,3),true,(395741/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(19413/50000)⟩, ⟨areaIndex (0,5,7),true,(16519/50000)⟩, ⟨areaIndex (0,4,9),true,(420763/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[138, 18, 56, 191, 12, 7, 168],⟨areaIndex (1,8,9),true,(39793/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[136, 163, 175, 31, 15, 195],⟨areaIndex (0,3,7),true,(13303/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[137, 164, 176, 32, 52, 26, 193],⟨areaIndex (0,7,8),true,(23221/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[138, 165, 177, 33, 6, 72],⟨areaIndex (2,5,7),false,(37327/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[138, 163, 175, 5, 25, 158, 150],⟨areaIndex (7,8,9),true,(105437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[134, 20, 4, 176, 202, 194, 14],⟨areaIndex (0,5,8),true,(31327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[66, 8, 173, 176, 174, 27],⟨areaIndex (1,6,9),true,(50659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[67, 9, 174, 177, 185, 12, 161],⟨areaIndex (2,6,9),true,(15617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[136, 151, 7, 39, 185, 161, 81],⟨areaIndex (3,4,8),true,(19/100)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[137, 152, 8, 40, 47, 67, 155],⟨areaIndex (4,7,8),true,(5869/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[6, 57, 39, 167, 209, 207, 23],⟨areaIndex (0,1,8),true,(81951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[133, 157, 160, 120, 55, 171, 16],⟨areaIndex (2,5,7),true,(35669/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(35669/100000)⟩, ⟨areaIndex (0,1,8),true,(81951/500000)⟩, ⟨areaIndex (4,7,8),true,(5869/40000)⟩,
   ⟨areaIndex (3,4,8),true,(19/100)⟩, ⟨areaIndex (2,6,9),true,(15617/125000)⟩, ⟨areaIndex (1,6,9),true,(50659/500000)⟩,
   ⟨areaIndex (0,5,8),true,(31327/250000)⟩, ⟨areaIndex (7,8,9),true,(105437/1000000)⟩, ⟨areaIndex (2,5,7),false,(37327/62500)⟩,
   ⟨areaIndex (0,7,8),true,(23221/200000)⟩, ⟨areaIndex (0,3,7),true,(13303/100000)⟩, ⟨areaIndex (1,8,9),true,(39793/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[134, 158, 161, 121, 30, 159, 155],⟨areaIndex (5,7,8),true,(103897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[134, 29, 162, 45, 49, 32, 5],⟨areaIndex (2,6,7),true,(171563/1000000)⟩⟩,
   .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [19, 139] ⟨areaIndex (2,4,9),true,(58757/250000)⟩, .regular ⟨.polynomial 51,[165, 2],⟨areaIndex (2,3,5),true,(703747/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 33, 165],⟨areaIndex (0,3,9),true,(77299/200000)⟩⟩, .regular ⟨.polynomial 71,[204, 14, 7],⟨areaIndex (0,4,7),true,(35583/100000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 15, 5],⟨areaIndex (0,5,7),true,(34531/100000)⟩⟩, .regular ⟨.polynomial 1,[20, 190, 178],⟨areaIndex (1,2,4),true,(51769/100000)⟩⟩,
   .regular ⟨.polynomial 55,[191, 20, 10],⟨areaIndex (1,4,7),true,(49243/100000)⟩⟩, .regular ⟨.polynomial 2,[90, 183, 9],⟨areaIndex (3,5,7),false,(45731/100000)⟩⟩,
   .regular ⟨.polynomial 56,[184, 8, 173],⟨areaIndex (2,3,6),true,(357563/1000000)⟩⟩, .regular ⟨.polynomial 58,[173, 172, 18],⟨areaIndex (3,8,9),true,(291437/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(291437/1000000)⟩, ⟨areaIndex (2,3,6),true,(357563/1000000)⟩, ⟨areaIndex (3,5,7),false,(45731/100000)⟩,
   ⟨areaIndex (1,4,7),true,(49243/100000)⟩, ⟨areaIndex (1,2,4),true,(51769/100000)⟩, ⟨areaIndex (0,5,7),true,(34531/100000)⟩,
   ⟨areaIndex (0,4,7),true,(35583/100000)⟩, ⟨areaIndex (0,3,9),true,(77299/200000)⟩, ⟨areaIndex (2,3,5),true,(703747/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(58757/250000)⟩, ⟨areaIndex (2,6,7),true,(171563/1000000)⟩, ⟨areaIndex (5,7,8),true,(103897/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 72,[4, 170, 3, 9, 153],⟨areaIndex (2,4,7),true,(192821/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 12, 194, 182, 21],⟨areaIndex (1,5,8),true,(176913/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[200, 14, 195, 188, 4],⟨areaIndex (1,2,7),true,(213671/1000000)⟩⟩, .regular ⟨.polynomial 15,[201, 15, 196, 189, 146],⟨areaIndex (3,5,7),true,(3198/15625)⟩⟩,
   .regular ⟨.polynomial 20,[185, 11, 171, 222, 33, 219, 166],⟨areaIndex (2,8,9),true,(38547/200000)⟩⟩, .regular ⟨.polynomial 59,[37, 214, 13, 225, 205, 222, 162],⟨areaIndex (0,3,6),true,(47163/200000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 226, 199, 223, 3, 215, 163],⟨areaIndex (0,6,7),true,(80379/500000)⟩⟩, .regular ⟨.polynomial 22,[36, 227, 199, 224, 209, 216, 164],⟨areaIndex (0,6,9),true,(2947/20000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 26, 16, 21, 35, 223, 163],⟨areaIndex (0,2,8),true,(204579/1000000)⟩⟩, .regular ⟨.polynomial 60,[37, 22, 201, 224, 40, 27, 164],⟨areaIndex (0,8,9),true,(23217/125000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 195, 180, 228, 45, 196, 102],⟨areaIndex (0,7,9),true,(42213/250000)⟩⟩, .regular ⟨.polynomial 28,[204, 196, 51, 43, 203, 197, 104],⟨areaIndex (1,7,9),true,(101361/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101361/500000)⟩, ⟨areaIndex (0,7,9),true,(42213/250000)⟩, ⟨areaIndex (0,8,9),true,(23217/125000)⟩,
   ⟨areaIndex (0,2,8),true,(204579/1000000)⟩, ⟨areaIndex (0,6,9),true,(2947/20000)⟩, ⟨areaIndex (0,6,7),true,(80379/500000)⟩,
   ⟨areaIndex (0,3,6),true,(47163/200000)⟩, ⟨areaIndex (2,8,9),true,(38547/200000)⟩, ⟨areaIndex (3,5,7),true,(3198/15625)⟩,
   ⟨areaIndex (1,2,7),true,(213671/1000000)⟩, ⟨areaIndex (1,5,8),true,(176913/1000000)⟩, ⟨areaIndex (2,4,7),true,(192821/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[233, 22, 205, 229, 17, 217, 177],⟨areaIndex (2,5,6),true,(207719/1000000)⟩⟩, .regular ⟨.polynomial 73,[234, 27, 18, 208, 50, 184, 97],⟨areaIndex (0,4,8),true,(2997/31250)⟩⟩,
   .regular ⟨.polynomial 62,[215, 181, 111, 12, 45, 185, 167],⟨areaIndex (3,5,8),true,(176669/1000000)⟩⟩, .regular ⟨.polynomial 74,[12, 182, 39, 44, 40, 55, 167],⟨areaIndex (2,7,8),true,(21763/125000)⟩⟩,
   .regular ⟨.polynomial 32,[193, 194, 200, 189, 24, 186, 108],⟨areaIndex (5,7,9),true,(138757/1000000)⟩⟩, .regular ⟨.polynomial 64,[206, 184, 194, 12, 201, 17, 110],⟨areaIndex (4,8,9),true,(76759/500000)⟩⟩,
   .regular ⟨.polynomial 65,[238, 12, 217],⟨areaIndex (0,1,3),true,(84363/200000)⟩⟩, .regular ⟨.polynomial 33,[239, 12, 210],⟨areaIndex (0,1,7),true,(173379/500000)⟩⟩,
   .regular ⟨.polynomial 34,[240, 12, 37],⟨areaIndex (0,1,9),true,(85417/250000)⟩⟩, .regular ⟨.polynomial 66,[7, 11, 3],⟨areaIndex (0,4,9),true,(217579/500000)⟩⟩,
   .regular ⟨.polynomial 67,[40, 12, 189],⟨areaIndex (0,5,9),true,(101011/250000)⟩⟩, .regular ⟨.polynomial 39,[20, 221, 209],⟨areaIndex (1,2,3),true,(399671/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(399671/1000000)⟩, ⟨areaIndex (0,5,9),true,(101011/250000)⟩, ⟨areaIndex (0,4,9),true,(217579/500000)⟩,
   ⟨areaIndex (0,1,9),true,(85417/250000)⟩, ⟨areaIndex (0,1,7),true,(173379/500000)⟩, ⟨areaIndex (0,1,3),true,(84363/200000)⟩,
   ⟨areaIndex (4,8,9),true,(76759/500000)⟩, ⟨areaIndex (5,7,9),true,(138757/1000000)⟩, ⟨areaIndex (2,7,8),true,(21763/125000)⟩,
   ⟨areaIndex (3,5,8),true,(176669/1000000)⟩, ⟨areaIndex (0,4,8),true,(2997/31250)⟩, ⟨areaIndex (2,5,6),true,(207719/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[222, 12, 197],⟨areaIndex (1,3,9),true,(194361/500000)⟩⟩, .regular ⟨.polynomial 75,[211, 24, 158],⟨areaIndex (2,3,4),true,(26953/62500)⟩⟩,
   .regular ⟨.polynomial 76,[212, 10, 200],⟨areaIndex (2,3,8),true,(45013/125000)⟩⟩, .regular ⟨.polynomial 43,[208, 11, 38],⟨areaIndex (2,5,7),true,(371001/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[209, 23, 195],⟨areaIndex (2,5,9),true,(75747/200000)⟩⟩, .regular ⟨.polynomial 46,[25, 202, 12],⟨areaIndex (3,5,9),true,(436429/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[6],⟨areaIndex (1,2,5),true,(399671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[197, 236, 248, 251, 36, 224, 3],⟨areaIndex (5,6,7),true,(212193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[195, 47, 18, 247, 255, 8, 36],⟨areaIndex (1,2,8),true,(336981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[195, 18, 51, 248, 13, 231, 226],⟨areaIndex (1,7,8),true,(254707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[196, 19, 52, 249, 13, 9, 226],⟨areaIndex (1,8,9),true,(403739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[194, 221, 233, 32, 16, 253],⟨areaIndex (0,3,7),true,(66887/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(66887/500000)⟩, ⟨areaIndex (1,8,9),true,(403739/1000000)⟩, ⟨areaIndex (1,7,8),true,(254707/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(336981/1000000)⟩, ⟨areaIndex (5,6,7),true,(212193/500000)⟩, ⟨areaIndex (1,2,5),true,(399671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(436429/1000000)⟩, ⟨areaIndex (2,5,9),true,(75747/200000)⟩, ⟨areaIndex (2,5,7),true,(371001/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(45013/125000)⟩, ⟨areaIndex (2,3,4),true,(26953/62500)⟩, ⟨areaIndex (1,3,9),true,(194361/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 222, 234, 33, 49, 27, 251],⟨areaIndex (0,7,8),true,(5929/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[196, 223, 235, 34, 6, 130],⟨areaIndex (2,5,7),false,(596681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[197, 224, 236, 35, 239, 12],⟨areaIndex (3,4,7),true,(145579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[197, 222, 234, 6, 27, 217, 209],⟨areaIndex (7,8,9),true,(2139/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[193, 22, 5, 235, 261, 253, 17],⟨areaIndex (0,5,8),true,(25407/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[125, 9, 232, 235, 233, 29],⟨areaIndex (1,6,9),true,(2567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[126, 10, 233, 236, 244, 13, 220],⟨areaIndex (2,6,9),true,(62859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[195, 210, 8, 41, 244, 220, 140],⟨areaIndex (3,4,8),true,(191079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[196, 211, 9, 42, 47, 126, 214],⟨areaIndex (4,7,8),true,(148741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[138, 41, 17, 231, 138],⟨areaIndex (3,5,7),false,(442999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 57, 30, 227, 269, 267, 26],⟨areaIndex (0,1,8),true,(82469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[193, 217, 220, 8, 32, 218, 214],⟨areaIndex (5,7,8),true,(104453/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(104453/1000000)⟩, ⟨areaIndex (0,1,8),true,(82469/500000)⟩, ⟨areaIndex (3,5,7),false,(442999/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(148741/1000000)⟩, ⟨areaIndex (3,4,8),true,(191079/1000000)⟩, ⟨areaIndex (2,6,9),true,(62859/500000)⟩,
   ⟨areaIndex (1,6,9),true,(2567/25000)⟩, ⟨areaIndex (0,5,8),true,(25407/200000)⟩, ⟨areaIndex (7,8,9),true,(2139/20000)⟩,
   ⟨areaIndex (3,4,7),true,(145579/1000000)⟩, ⟨areaIndex (2,5,7),false,(596681/1000000)⟩, ⟨areaIndex (0,7,8),true,(5929/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[193, 31, 221, 44, 49, 35, 5],⟨areaIndex (2,6,7),true,(87711/500000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [20, 198] ⟨areaIndex (2,4,9),true,(14959/62500)⟩,
   .regular ⟨.polynomial 51,[224, 2],⟨areaIndex (2,3,5),true,(704303/1000000)⟩⟩, .regular ⟨.polynomial 53,[266, 10, 36],⟨areaIndex (0,3,5),true,(12397/31250)⟩⟩,
   .regular ⟨.polynomial 70,[16, 41, 225],⟨areaIndex (0,3,9),true,(197813/500000)⟩⟩, .regular ⟨.polynomial 71,[39, 16, 8],⟨areaIndex (0,4,7),true,(14529/40000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(87517/250000)⟩⟩, .regular ⟨.polynomial 1,[22, 250, 238],⟨areaIndex (1,2,4),true,(522981/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[251, 22, 11],⟨areaIndex (1,4,7),true,(7757/15625)⟩⟩, .regular ⟨.polynomial 77,[243, 56, 18],⟨areaIndex (2,3,4),true,(2157/5000)⟩⟩,
   .regular ⟨.polynomial 56,[244, 9, 233],⟨areaIndex (2,3,6),true,(180711/500000)⟩⟩, .regular ⟨.polynomial 78,[240, 43, 11],⟨areaIndex (2,5,7),true,(371557/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(371557/1000000)⟩, ⟨areaIndex (2,3,6),true,(180711/500000)⟩, ⟨areaIndex (2,3,4),true,(2157/5000)⟩,
   ⟨areaIndex (1,4,7),true,(7757/15625)⟩, ⟨areaIndex (1,2,4),true,(522981/1000000)⟩, ⟨areaIndex (0,5,7),true,(87517/250000)⟩,
   ⟨areaIndex (0,4,7),true,(14529/40000)⟩, ⟨areaIndex (0,3,9),true,(197813/500000)⟩, ⟨areaIndex (0,3,5),true,(12397/31250)⟩,
   ⟨areaIndex (2,3,5),true,(704303/1000000)⟩, ⟨areaIndex (2,4,9),true,(14959/62500)⟩, ⟨areaIndex (2,6,7),true,(87711/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 79,[21, 233, 230],⟨areaIndex (3,4,9),true,(331579/1000000)⟩⟩, .regular ⟨.polynomial 58,[235, 234, 21],⟨areaIndex (3,8,9),true,(5859/20000)⟩⟩,
   .regular ⟨.polynomial 9,[263, 248, 260, 4, 221],⟨areaIndex (3,4,7),true,(91/625)⟩⟩, .regular ⟨.polynomial 72,[7, 233, 6, 13, 216],⟨areaIndex (2,4,7),true,(197033/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 16, 257, 245, 26],⟨areaIndex (1,5,8),true,(178133/1000000)⟩⟩, .regular ⟨.polynomial 15,[263, 5, 258, 251, 19],⟨areaIndex (1,2,7),true,(44739/200000)⟩⟩,
   .regular ⟨.polynomial 15,[264, 6, 259, 252, 209],⟨areaIndex (3,5,7),true,(12973/62500)⟩⟩, .regular ⟨.polynomial 20,[248, 14, 234, 285, 38, 282, 229],⟨areaIndex (2,8,9),true,(97559/500000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 277, 17, 288, 268, 285, 225],⟨areaIndex (0,3,6),true,(118193/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 289, 262, 286, 3, 278, 226],⟨areaIndex (0,6,7),true,(163923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 290, 262, 287, 272, 279, 227],⟨areaIndex (0,6,9),true,(74109/500000)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 263, 286, 46, 30, 226],⟨areaIndex (0,8,9),true,(47131/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(47131/250000)⟩, ⟨areaIndex (0,6,9),true,(74109/500000)⟩, ⟨areaIndex (0,6,7),true,(163923/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(118193/500000)⟩, ⟨areaIndex (2,8,9),true,(97559/500000)⟩, ⟨areaIndex (3,5,7),true,(12973/62500)⟩,
   ⟨areaIndex (1,2,7),true,(44739/200000)⟩, ⟨areaIndex (1,5,8),true,(178133/1000000)⟩, ⟨areaIndex (2,4,7),true,(197033/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(91/625)⟩, ⟨areaIndex (3,8,9),true,(5859/20000)⟩, ⟨areaIndex (3,4,9),true,(331579/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[18, 257, 242, 290, 50, 258, 164],⟨areaIndex (0,7,9),true,(85831/500000)⟩⟩, .regular ⟨.polynomial 28,[266, 258, 56, 49, 265, 259, 166],⟨areaIndex (1,7,9),true,(203463/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[295, 25, 267, 291, 19, 279, 239],⟨areaIndex (2,5,6),true,(104599/500000)⟩⟩, .regular ⟨.polynomial 80,[56, 256, 23, 42, 296, 48, 230],⟨areaIndex (0,2,8),true,(104653/500000)⟩⟩,
   .regular ⟨.polynomial 73,[297, 31, 21, 271, 56, 247, 160],⟨areaIndex (0,4,8),true,(96823/1000000)⟩⟩, .regular ⟨.polynomial 62,[278, 244, 16, 12, 52, 248, 230],⟨areaIndex (3,5,8),true,(178479/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 245, 44, 49, 45, 61, 230],⟨areaIndex (2,7,8),true,(89371/500000)⟩⟩, .regular ⟨.polynomial 32,[256, 257, 263, 252, 28, 249, 171],⟨areaIndex (5,7,9),true,(138829/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 247, 257, 12, 264, 18, 173],⟨areaIndex (4,8,9),true,(77177/500000)⟩⟩, .regular ⟨.polynomial 65,[301, 12, 280],⟨areaIndex (0,1,3),true,(211193/500000)⟩⟩,
   .regular ⟨.polynomial 33,[302, 12, 273],⟨areaIndex (0,1,7),true,(349923/1000000)⟩⟩, .regular ⟨.polynomial 34,[303, 12, 41],⟨areaIndex (0,1,9),true,(171949/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(171949/500000)⟩, ⟨areaIndex (0,1,7),true,(349923/1000000)⟩, ⟨areaIndex (0,1,3),true,(211193/500000)⟩,
   ⟨areaIndex (4,8,9),true,(77177/500000)⟩, ⟨areaIndex (5,7,9),true,(138829/1000000)⟩, ⟨areaIndex (2,7,8),true,(89371/500000)⟩,
   ⟨areaIndex (3,5,8),true,(178479/1000000)⟩, ⟨areaIndex (0,4,8),true,(96823/1000000)⟩, ⟨areaIndex (0,2,8),true,(104653/500000)⟩,
   ⟨areaIndex (2,5,6),true,(104599/500000)⟩, ⟨areaIndex (1,7,9),true,(203463/1000000)⟩, ⟨areaIndex (0,7,9),true,(85831/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 66,[7, 12, 3],⟨areaIndex (0,4,9),true,(439701/1000000)⟩⟩, .regular ⟨.polynomial 67,[44, 13, 252],⟨areaIndex (0,5,9),true,(408559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 284, 272],⟨areaIndex (1,2,3),true,(81939/200000)⟩⟩, .regular ⟨.polynomial 41,[285, 13, 260],⟨areaIndex (1,3,9),true,(389463/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[274, 24, 25],⟨areaIndex (2,3,4),true,(435633/1000000)⟩⟩, .regular ⟨.polynomial 76,[275, 10, 263],⟨areaIndex (2,3,8),true,(182371/500000)⟩⟩,
   .regular ⟨.polynomial 43,[271, 11, 42],⟨areaIndex (2,5,7),true,(75239/200000)⟩⟩, .regular ⟨.polynomial 44,[272, 23, 258],⟨areaIndex (2,5,9),true,(190559/500000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 265, 262],⟨areaIndex (3,4,9),true,(829/2500)⟩⟩, .regular ⟨.polynomial 46,[26, 266, 13],⟨areaIndex (3,5,9),true,(439397/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(81939/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[261, 300, 312, 315, 40, 288, 4],⟨areaIndex (5,6,7),true,(428231/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(428231/1000000)⟩, ⟨areaIndex (1,2,5),true,(81939/200000)⟩, ⟨areaIndex (3,5,9),true,(439397/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(829/2500)⟩, ⟨areaIndex (2,5,9),true,(190559/500000)⟩, ⟨areaIndex (2,5,7),true,(75239/200000)⟩,
   ⟨areaIndex (2,3,8),true,(182371/500000)⟩, ⟨areaIndex (2,3,4),true,(435633/1000000)⟩, ⟨areaIndex (1,3,9),true,(389463/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(81939/200000)⟩, ⟨areaIndex (0,5,9),true,(408559/1000000)⟩, ⟨areaIndex (0,4,9),true,(439701/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[259, 52, 19, 311, 319, 9, 40],⟨areaIndex (1,2,8),true,(339683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[259, 19, 56, 312, 14, 295, 290],⟨areaIndex (1,7,8),true,(8011/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[260, 20, 57, 313, 14, 10, 290],⟨areaIndex (1,8,9),true,(405463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[258, 285, 297, 33, 17, 317],⟨areaIndex (0,3,7),true,(66927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[259, 286, 298, 34, 53, 24, 315],⟨areaIndex (0,7,8),true,(29847/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[260, 287, 299, 35, 6, 194],⟨areaIndex (2,5,7),false,(148819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[261, 288, 300, 36, 303, 13],⟨areaIndex (3,4,7),true,(73097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[261, 286, 298, 6, 29, 281, 273],⟨areaIndex (7,8,9),true,(26761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[257, 23, 5, 299, 325, 317, 18],⟨areaIndex (0,5,8),true,(127529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[189, 9, 296, 299, 297, 31],⟨areaIndex (1,6,9),true,(20553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[190, 10, 297, 300, 308, 14, 284],⟨areaIndex (2,6,9),true,(125991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[259, 274, 8, 42, 308, 284, 14],⟨areaIndex (3,4,8),true,(19143/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19143/100000)⟩, ⟨areaIndex (2,6,9),true,(125991/1000000)⟩, ⟨areaIndex (1,6,9),true,(20553/200000)⟩,
   ⟨areaIndex (0,5,8),true,(127529/1000000)⟩, ⟨areaIndex (7,8,9),true,(26761/250000)⟩, ⟨areaIndex (3,4,7),true,(73097/500000)⟩,
   ⟨areaIndex (2,5,7),false,(148819/250000)⟩, ⟨areaIndex (0,7,8),true,(29847/250000)⟩, ⟨areaIndex (0,3,7),true,(66927/500000)⟩,
   ⟨areaIndex (1,8,9),true,(405463/1000000)⟩, ⟨areaIndex (1,7,8),true,(8011/31250)⟩, ⟨areaIndex (1,2,8),true,(339683/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[260, 275, 9, 43, 51, 190, 278],⟨areaIndex (4,7,8),true,(74607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[202, 42, 18, 295, 202],⟨areaIndex (3,5,7),false,(87561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 62, 31, 291, 333, 331, 27],⟨areaIndex (0,1,8),true,(10361/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[257, 281, 284, 8, 33, 282, 278],⟨areaIndex (5,7,8),true,(104701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[257, 32, 285, 45, 53, 37, 5],⟨areaIndex (2,6,7),true,(176477/1000000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 262] ⟨areaIndex (2,4,9),true,(4817/20000)⟩,
   .regular ⟨.polynomial 51,[288, 2],⟨areaIndex (2,3,5),true,(704551/1000000)⟩⟩, .regular ⟨.polynomial 53,[330, 10, 37],⟨areaIndex (0,3,5),true,(12469/31250)⟩⟩,
   .regular ⟨.polynomial 70,[16, 43, 289],⟨areaIndex (0,3,9),true,(99629/250000)⟩⟩, .regular ⟨.polynomial 71,[40, 16, 8],⟨areaIndex (0,4,7),true,(14617/40000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(175809/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 314, 302],⟨areaIndex (1,2,4),true,(525683/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(525683/1000000)⟩, ⟨areaIndex (0,5,7),true,(175809/500000)⟩, ⟨areaIndex (0,4,7),true,(14617/40000)⟩,
   ⟨areaIndex (0,3,9),true,(99629/250000)⟩, ⟨areaIndex (0,3,5),true,(12469/31250)⟩, ⟨areaIndex (2,3,5),true,(704551/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(4817/20000)⟩, ⟨areaIndex (2,6,7),true,(176477/1000000)⟩, ⟨areaIndex (5,7,8),true,(104701/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10361/62500)⟩, ⟨areaIndex (3,5,7),false,(87561/200000)⟩, ⟨areaIndex (4,7,8),true,(74607/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[315, 22, 11],⟨areaIndex (1,4,7),true,(249283/500000)⟩⟩, .regular ⟨.polynomial 77,[307, 57, 18],⟨areaIndex (2,3,4),true,(436227/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[308, 9, 297],⟨areaIndex (2,3,6),true,(362477/1000000)⟩⟩, .regular ⟨.polynomial 78,[304, 44, 11],⟨areaIndex (2,5,7),true,(376443/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 297, 294],⟨areaIndex (3,4,9),true,(166097/500000)⟩⟩, .regular ⟨.polynomial 58,[299, 298, 21],⟨areaIndex (3,8,9),true,(73261/250000)⟩⟩,
   .regular ⟨.polynomial 9,[327, 312, 324, 4, 285],⟨areaIndex (3,4,7),true,(146277/1000000)⟩⟩, .regular ⟨.polynomial 72,[7, 297, 6, 13, 280],⟨areaIndex (2,4,7),true,(24851/125000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 16, 321, 309, 26],⟨areaIndex (1,5,8),true,(180483/1000000)⟩⟩, .regular ⟨.polynomial 15,[327, 5, 322, 315, 19],⟨areaIndex (1,2,7),true,(227387/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[328, 6, 323, 316, 273],⟨areaIndex (3,5,7),true,(5213/25000)⟩⟩, .regular ⟨.polynomial 20,[312, 14, 298, 349, 39, 346, 293],⟨areaIndex (2,8,9),true,(39181/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(39181/200000)⟩, ⟨areaIndex (3,5,7),true,(5213/25000)⟩, ⟨areaIndex (1,2,7),true,(227387/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(180483/1000000)⟩, ⟨areaIndex (2,4,7),true,(24851/125000)⟩, ⟨areaIndex (3,4,7),true,(146277/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73261/250000)⟩, ⟨areaIndex (3,4,9),true,(166097/500000)⟩, ⟨areaIndex (2,5,7),true,(376443/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(362477/1000000)⟩, ⟨areaIndex (2,3,4),true,(436227/1000000)⟩, ⟨areaIndex (1,4,7),true,(249283/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 59,[45, 341, 17, 352, 332, 349, 289],⟨areaIndex (0,3,6),true,(59423/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 353, 326, 350, 3, 342, 290],⟨areaIndex (0,6,7),true,(82507/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 354, 326, 351, 336, 343, 291],⟨areaIndex (0,6,9),true,(148521/1000000)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 327, 350, 47, 30, 290],⟨areaIndex (0,8,9),true,(37937/200000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 321, 306, 354, 51, 322, 228],⟨areaIndex (0,7,9),true,(43133/250000)⟩⟩, .regular ⟨.polynomial 28,[330, 322, 57, 50, 329, 323, 230],⟨areaIndex (1,7,9),true,(205029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[359, 25, 331, 355, 19, 343, 303],⟨areaIndex (2,5,6),true,(52411/250000)⟩⟩, .regular ⟨.polynomial 80,[57, 320, 23, 42, 360, 49, 294],⟨areaIndex (0,2,8),true,(105839/500000)⟩⟩,
   .regular ⟨.polynomial 73,[361, 31, 21, 335, 57, 311, 224],⟨areaIndex (0,4,8),true,(97417/1000000)⟩⟩, .regular ⟨.polynomial 62,[342, 308, 16, 12, 53, 312, 294],⟨areaIndex (3,5,8),true,(179607/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 309, 44, 50, 45, 62, 294],⟨areaIndex (2,7,8),true,(5653/31250)⟩⟩, .regular ⟨.polynomial 32,[320, 321, 327, 316, 28, 313, 235],⟨areaIndex (5,7,9),true,(138861/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(138861/1000000)⟩, ⟨areaIndex (2,7,8),true,(5653/31250)⟩, ⟨areaIndex (3,5,8),true,(179607/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(97417/1000000)⟩, ⟨areaIndex (0,2,8),true,(105839/500000)⟩, ⟨areaIndex (2,5,6),true,(52411/250000)⟩,
   ⟨areaIndex (1,7,9),true,(205029/1000000)⟩, ⟨areaIndex (0,7,9),true,(43133/250000)⟩, ⟨areaIndex (0,8,9),true,(37937/200000)⟩,
   ⟨areaIndex (0,6,9),true,(148521/1000000)⟩, ⟨areaIndex (0,6,7),true,(82507/500000)⟩, ⟨areaIndex (0,3,6),true,(59423/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 64,[22, 311, 321, 12, 328, 18, 237],⟨areaIndex (4,8,9),true,(77479/500000)⟩⟩, .regular ⟨.polynomial 65,[365, 12, 344],⟨areaIndex (0,1,3),true,(105923/250000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 12, 337],⟨areaIndex (0,1,7),true,(175507/500000)⟩⟩, .regular ⟨.polynomial 34,[367, 12, 41],⟨areaIndex (0,1,9),true,(172143/500000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 12, 3],⟨areaIndex (0,4,9),true,(22103/50000)⟩⟩, .regular ⟨.polynomial 67,[44, 13, 316],⟨areaIndex (0,5,9),true,(205107/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 348, 336],⟨areaIndex (1,2,3),true,(413387/1000000)⟩⟩, .regular ⟨.polynomial 41,[349, 13, 324],⟨areaIndex (1,3,9),true,(391029/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[338, 24, 25],⟨areaIndex (2,3,4),true,(87617/200000)⟩⟩, .regular ⟨.polynomial 76,[339, 10, 327],⟨areaIndex (2,3,8),true,(22931/62500)⟩⟩,
   .regular ⟨.polynomial 43,[335, 11, 42],⟨areaIndex (2,5,7),true,(378597/1000000)⟩⟩, .regular ⟨.polynomial 44,[336, 23, 322],⟨areaIndex (2,5,9),true,(76381/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(76381/200000)⟩, ⟨areaIndex (2,5,7),true,(378597/1000000)⟩, ⟨areaIndex (2,3,8),true,(22931/62500)⟩,
   ⟨areaIndex (2,3,4),true,(87617/200000)⟩, ⟨areaIndex (1,3,9),true,(391029/1000000)⟩, ⟨areaIndex (1,2,3),true,(413387/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(205107/500000)⟩, ⟨areaIndex (0,4,9),true,(22103/50000)⟩, ⟨areaIndex (0,1,9),true,(172143/500000)⟩,
   ⟨areaIndex (0,1,7),true,(175507/500000)⟩, ⟨areaIndex (0,1,3),true,(105923/250000)⟩, ⟨areaIndex (4,8,9),true,(77479/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[29, 329, 326],⟨areaIndex (3,4,9),true,(332277/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 330, 13],⟨areaIndex (3,5,9),true,(440381/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(413387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[325, 364, 376, 379, 40, 352, 4],⟨areaIndex (5,6,7),true,(429633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[323, 52, 19, 375, 383, 9, 40],⟨areaIndex (1,2,8),true,(68173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[323, 19, 56, 376, 14, 359, 354],⟨areaIndex (1,7,8),true,(64283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[324, 20, 57, 377, 14, 10, 354],⟨areaIndex (1,8,9),true,(406071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[322, 349, 361, 33, 17, 381],⟨areaIndex (0,3,7),true,(134037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[323, 350, 362, 34, 53, 24, 379],⟨areaIndex (0,7,8),true,(59919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[324, 351, 363, 35, 6, 258],⟨areaIndex (2,5,7),false,(297379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[325, 352, 364, 36, 367, 13],⟨areaIndex (3,4,7),true,(146537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[325, 350, 362, 6, 29, 345, 337],⟨areaIndex (7,8,9),true,(26811/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(26811/250000)⟩, ⟨areaIndex (3,4,7),true,(146537/1000000)⟩, ⟨areaIndex (2,5,7),false,(297379/500000)⟩,
   ⟨areaIndex (0,7,8),true,(59919/500000)⟩, ⟨areaIndex (0,3,7),true,(134037/1000000)⟩, ⟨areaIndex (1,8,9),true,(406071/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(64283/250000)⟩, ⟨areaIndex (1,2,8),true,(68173/200000)⟩, ⟨areaIndex (5,6,7),true,(429633/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(413387/1000000)⟩, ⟨areaIndex (3,5,9),true,(440381/1000000)⟩, ⟨areaIndex (3,4,9),true,(332277/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[321, 23, 5, 363, 389, 381, 18],⟨areaIndex (0,5,8),true,(12771/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[253, 9, 360, 363, 361, 31],⟨areaIndex (1,6,9),true,(20589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[254, 10, 361, 364, 372, 14, 348],⟨areaIndex (2,6,9),true,(126081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[323, 338, 8, 42, 372, 348, 14],⟨areaIndex (3,4,8),true,(96087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[324, 339, 9, 43, 51, 254, 342],⟨areaIndex (4,7,8),true,(149451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[266, 42, 18, 359, 266],⟨areaIndex (3,5,7),false,(435403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 62, 31, 355, 397, 395, 27],⟨areaIndex (0,1,8),true,(20761/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[321, 345, 348, 8, 33, 346, 342],⟨areaIndex (5,7,8),true,(20971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[321, 32, 349, 45, 53, 37, 5],⟨areaIndex (2,6,7),true,(88393/500000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 326] ⟨areaIndex (2,4,9),true,(241347/1000000)⟩,
   .regular ⟨.polynomial 51,[352, 2],⟨areaIndex (2,3,5),true,(140941/200000)⟩⟩, .regular ⟨.polynomial 53,[394, 10, 37],⟨areaIndex (0,3,5),true,(400317/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(400317/1000000)⟩, ⟨areaIndex (2,3,5),true,(140941/200000)⟩, ⟨areaIndex (2,4,9),true,(241347/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(88393/500000)⟩, ⟨areaIndex (5,7,8),true,(20971/200000)⟩, ⟨areaIndex (0,1,8),true,(20761/125000)⟩,
   ⟨areaIndex (3,5,7),false,(435403/1000000)⟩, ⟨areaIndex (4,7,8),true,(149451/1000000)⟩, ⟨areaIndex (3,4,8),true,(96087/500000)⟩,
   ⟨areaIndex (2,6,9),true,(126081/1000000)⟩, ⟨areaIndex (1,6,9),true,(20589/200000)⟩, ⟨areaIndex (0,5,8),true,(12771/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 70,[16, 43, 353],⟨areaIndex (0,3,9),true,(399569/1000000)⟩⟩, .regular ⟨.polynomial 71,[40, 16, 8],⟨areaIndex (0,4,7),true,(183353/500000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(352403/1000000)⟩⟩, .regular ⟨.polynomial 1,[22, 378, 366],⟨areaIndex (1,2,4),true,(105373/200000)⟩⟩,
   .regular ⟨.polynomial 55,[379, 22, 11],⟨areaIndex (1,4,7),true,(499583/1000000)⟩⟩, .regular ⟨.polynomial 77,[371, 57, 18],⟨areaIndex (2,3,4),true,(87669/200000)⟩⟩,
   .regular ⟨.polynomial 56,[372, 9, 361],⟨areaIndex (2,3,6),true,(181393/500000)⟩⟩, .regular ⟨.polynomial 78,[368, 44, 11],⟨areaIndex (2,5,7),true,(378751/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 361, 358],⟨areaIndex (3,4,9),true,(332537/1000000)⟩⟩, .regular ⟨.polynomial 58,[363, 362, 21],⟨areaIndex (3,8,9),true,(73311/250000)⟩⟩,
   .regular ⟨.polynomial 9,[391, 376, 388, 4, 349],⟨areaIndex (3,4,7),true,(73287/500000)⟩⟩, .regular ⟨.polynomial 72,[7, 361, 6, 13, 344],⟨areaIndex (2,4,7),true,(99759/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(99759/500000)⟩, ⟨areaIndex (3,4,7),true,(73287/500000)⟩, ⟨areaIndex (3,8,9),true,(73311/250000)⟩,
   ⟨areaIndex (3,4,9),true,(332537/1000000)⟩, ⟨areaIndex (2,5,7),true,(378751/1000000)⟩, ⟨areaIndex (2,3,6),true,(181393/500000)⟩,
   ⟨areaIndex (2,3,4),true,(87669/200000)⟩, ⟨areaIndex (1,4,7),true,(499583/1000000)⟩, ⟨areaIndex (1,2,4),true,(105373/200000)⟩,
   ⟨areaIndex (0,5,7),true,(352403/1000000)⟩, ⟨areaIndex (0,4,7),true,(183353/500000)⟩, ⟨areaIndex (0,3,9),true,(399569/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[33, 16, 385, 373, 26],⟨areaIndex (1,5,8),true,(181397/1000000)⟩⟩, .regular ⟨.polynomial 15,[391, 5, 386, 379, 19],⟨areaIndex (1,2,7),true,(114567/500000)⟩⟩,
   .regular ⟨.polynomial 15,[392, 6, 387, 380, 337],⟨areaIndex (3,5,7),true,(20897/100000)⟩⟩, .regular ⟨.polynomial 20,[376, 14, 362, 413, 39, 410, 357],⟨areaIndex (2,8,9),true,(9809/50000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 405, 17, 416, 396, 413, 353],⟨areaIndex (0,3,6),true,(238181/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 417, 390, 414, 3, 406, 354],⟨areaIndex (0,6,7),true,(165529/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 418, 390, 415, 400, 407, 355],⟨areaIndex (0,6,9),true,(148621/1000000)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 391, 414, 47, 30, 354],⟨areaIndex (0,8,9),true,(23783/125000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 385, 370, 418, 51, 386, 292],⟨areaIndex (0,7,9),true,(86501/500000)⟩⟩, .regular ⟨.polynomial 28,[394, 386, 57, 50, 393, 387, 294],⟨areaIndex (1,7,9),true,(25701/125000)⟩⟩,
   .regular ⟨.polynomial 29,[423, 25, 395, 419, 19, 407, 367],⟨areaIndex (2,5,6),true,(26229/125000)⟩⟩, .regular ⟨.polynomial 80,[57, 384, 23, 42, 424, 49, 358],⟨areaIndex (0,2,8),true,(42587/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(42587/200000)⟩, ⟨areaIndex (2,5,6),true,(26229/125000)⟩, ⟨areaIndex (1,7,9),true,(25701/125000)⟩,
   ⟨areaIndex (0,7,9),true,(86501/500000)⟩, ⟨areaIndex (0,8,9),true,(23783/125000)⟩, ⟨areaIndex (0,6,9),true,(148621/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(165529/1000000)⟩, ⟨areaIndex (0,3,6),true,(238181/1000000)⟩, ⟨areaIndex (2,8,9),true,(9809/50000)⟩,
   ⟨areaIndex (3,5,7),true,(20897/100000)⟩, ⟨areaIndex (1,2,7),true,(114567/500000)⟩, ⟨areaIndex (1,5,8),true,(181397/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 73,[425, 31, 21, 399, 57, 375, 288],⟨areaIndex (0,4,8),true,(97659/1000000)⟩⟩, .regular ⟨.polynomial 62,[406, 372, 16, 12, 53, 376, 358],⟨areaIndex (3,5,8),true,(180209/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 373, 44, 50, 45, 62, 358],⟨areaIndex (2,7,8),true,(11363/62500)⟩⟩, .regular ⟨.polynomial 32,[384, 385, 391, 380, 28, 377, 299],⟨areaIndex (5,7,9),true,(138881/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 375, 385, 12, 392, 18, 301],⟨areaIndex (4,8,9),true,(31053/200000)⟩⟩, .regular ⟨.polynomial 65,[429, 12, 408],⟨areaIndex (0,1,3),true,(424181/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[430, 12, 401],⟨areaIndex (0,1,7),true,(351529/1000000)⟩⟩, .regular ⟨.polynomial 34,[431, 12, 41],⟨areaIndex (0,1,9),true,(172283/500000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 12, 3],⟨areaIndex (0,4,9),true,(110797/250000)⟩⟩, .regular ⟨.polynomial 67,[44, 13, 380],⟨areaIndex (0,5,9),true,(205487/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 412, 400],⟨areaIndex (1,2,3),true,(207567/500000)⟩⟩, .regular ⟨.polynomial 41,[413, 13, 388],⟨areaIndex (1,3,9),true,(48951/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(48951/125000)⟩, ⟨areaIndex (1,2,3),true,(207567/500000)⟩, ⟨areaIndex (0,5,9),true,(205487/500000)⟩,
   ⟨areaIndex (0,4,9),true,(110797/250000)⟩, ⟨areaIndex (0,1,9),true,(172283/500000)⟩, ⟨areaIndex (0,1,7),true,(351529/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(424181/1000000)⟩, ⟨areaIndex (4,8,9),true,(31053/200000)⟩, ⟨areaIndex (5,7,9),true,(138881/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(11363/62500)⟩, ⟨areaIndex (3,5,8),true,(180209/1000000)⟩, ⟨areaIndex (0,4,8),true,(97659/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 75,[402, 24, 25],⟨areaIndex (2,3,4),true,(109773/250000)⟩⟩, .regular ⟨.polynomial 76,[403, 10, 391],⟨areaIndex (2,3,8),true,(5747/15625)⟩⟩,
   .regular ⟨.polynomial 43,[399, 11, 42],⟨areaIndex (2,5,7),true,(379663/1000000)⟩⟩, .regular ⟨.polynomial 44,[400, 23, 386],⟨areaIndex (2,5,9),true,(19109/50000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 393, 390],⟨areaIndex (3,4,9),true,(166287/500000)⟩⟩, .regular ⟨.polynomial 46,[26, 394, 13],⟨areaIndex (3,5,9),true,(440851/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(207567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[389, 428, 440, 443, 40, 416, 4],⟨areaIndex (5,6,7),true,(53789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[387, 52, 19, 439, 447, 9, 40],⟨areaIndex (1,2,8),true,(341403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[387, 19, 56, 440, 14, 423, 418],⟨areaIndex (1,7,8),true,(25753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[388, 20, 57, 441, 14, 10, 418],⟨areaIndex (1,8,9),true,(25399/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[386, 413, 425, 33, 17, 445],⟨areaIndex (0,3,7),true,(26821/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(26821/200000)⟩, ⟨areaIndex (1,8,9),true,(25399/62500)⟩, ⟨areaIndex (1,7,8),true,(25753/100000)⟩,
   ⟨areaIndex (1,2,8),true,(341403/1000000)⟩, ⟨areaIndex (5,6,7),true,(53789/125000)⟩, ⟨areaIndex (1,2,5),true,(207567/500000)⟩,
   ⟨areaIndex (3,5,9),true,(440851/1000000)⟩, ⟨areaIndex (3,4,9),true,(166287/500000)⟩, ⟨areaIndex (2,5,9),true,(19109/50000)⟩,
   ⟨areaIndex (2,5,7),true,(379663/1000000)⟩, ⟨areaIndex (2,3,8),true,(5747/15625)⟩, ⟨areaIndex (2,3,4),true,(109773/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[387, 414, 426, 34, 53, 24, 443],⟨areaIndex (0,7,8),true,(60029/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[388, 415, 427, 35, 6, 322],⟨areaIndex (2,5,7),false,(594513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[389, 416, 428, 36, 431, 13],⟨areaIndex (3,4,7),true,(146679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[389, 414, 426, 6, 29, 409, 401],⟨areaIndex (7,8,9),true,(107317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[385, 23, 5, 427, 453, 445, 18],⟨areaIndex (0,5,8),true,(63897/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[317, 9, 424, 427, 425, 31],⟨areaIndex (1,6,9),true,(103011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[318, 10, 425, 428, 436, 14, 412],⟨areaIndex (2,6,9),true,(126113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[387, 402, 8, 42, 436, 412, 14],⟨areaIndex (3,4,8),true,(192471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[388, 403, 9, 43, 51, 318, 406],⟨areaIndex (4,7,8),true,(74783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[330, 42, 18, 423, 330],⟨areaIndex (3,5,7),false,(434337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 62, 31, 419, 461, 459, 27],⟨areaIndex (0,1,8),true,(83123/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[385, 409, 412, 8, 33, 410, 406],⟨areaIndex (5,7,8),true,(52469/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52469/500000)⟩, ⟨areaIndex (0,1,8),true,(83123/500000)⟩, ⟨areaIndex (3,5,7),false,(434337/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(74783/500000)⟩, ⟨areaIndex (3,4,8),true,(192471/1000000)⟩, ⟨areaIndex (2,6,9),true,(126113/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(103011/1000000)⟩, ⟨areaIndex (0,5,8),true,(63897/500000)⟩, ⟨areaIndex (7,8,9),true,(107317/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146679/1000000)⟩, ⟨areaIndex (2,5,7),false,(594513/1000000)⟩, ⟨areaIndex (0,7,8),true,(60029/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[385, 32, 413, 45, 53, 37, 5],⟨areaIndex (2,6,7),true,(17689/100000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 390] ⟨areaIndex (2,4,9),true,(241521/1000000)⟩,
   .regular ⟨.polynomial 51,[416, 2],⟨areaIndex (2,3,5),true,(176197/250000)⟩⟩, .regular ⟨.polynomial 53,[458, 10, 37],⟨areaIndex (0,3,5),true,(401003/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 43, 417],⟨areaIndex (0,3,9),true,(400107/1000000)⟩⟩, .regular ⟨.polynomial 71,[40, 16, 8],⟨areaIndex (0,4,7),true,(367283/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(35279/100000)⟩⟩, .regular ⟨.polynomial 1,[22, 442, 430],⟨areaIndex (1,2,4),true,(527403/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[443, 22, 11],⟨areaIndex (1,4,7),true,(7814/15625)⟩⟩, .regular ⟨.polynomial 77,[435, 57, 18],⟨areaIndex (2,3,4),true,(439197/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[436, 9, 425],⟨areaIndex (2,3,6),true,(36289/100000)⟩⟩, .regular ⟨.polynomial 78,[432, 44, 11],⟨areaIndex (2,5,7),true,(189873/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(189873/500000)⟩, ⟨areaIndex (2,3,6),true,(36289/100000)⟩, ⟨areaIndex (2,3,4),true,(439197/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(7814/15625)⟩, ⟨areaIndex (1,2,4),true,(527403/1000000)⟩, ⟨areaIndex (0,5,7),true,(35279/100000)⟩,
   ⟨areaIndex (0,4,7),true,(367283/1000000)⟩, ⟨areaIndex (0,3,9),true,(400107/1000000)⟩, ⟨areaIndex (0,3,5),true,(401003/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(176197/250000)⟩, ⟨areaIndex (2,4,9),true,(241521/1000000)⟩, ⟨areaIndex (2,6,7),true,(17689/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 79,[21, 425, 422],⟨areaIndex (3,4,9),true,(332679/1000000)⟩⟩, .regular ⟨.polynomial 58,[427, 426, 21],⟨areaIndex (3,8,9),true,(293317/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[455, 440, 452, 4, 413],⟨areaIndex (3,4,7),true,(146693/1000000)⟩⟩, .regular ⟨.polynomial 72,[7, 425, 6, 13, 408],⟨areaIndex (2,4,7),true,(7993/40000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 16, 449, 437, 26],⟨areaIndex (1,5,8),true,(90919/500000)⟩⟩, .regular ⟨.polynomial 15,[455, 5, 450, 443, 19],⟨areaIndex (1,2,7),true,(229909/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[456, 6, 451, 444, 401],⟨areaIndex (3,5,7),true,(209163/1000000)⟩⟩, .regular ⟨.polynomial 20,[440, 14, 426, 477, 39, 474, 421],⟨areaIndex (2,8,9),true,(98151/500000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 469, 17, 480, 460, 477, 417],⟨areaIndex (0,3,6),true,(238413/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 481, 454, 478, 3, 470, 418],⟨areaIndex (0,6,7),true,(82877/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 482, 454, 479, 464, 471, 419],⟨areaIndex (0,6,9),true,(9291/62500)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 455, 478, 47, 30, 418],⟨areaIndex (0,8,9),true,(95261/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(95261/500000)⟩, ⟨areaIndex (0,6,9),true,(9291/62500)⟩, ⟨areaIndex (0,6,7),true,(82877/500000)⟩,
   ⟨areaIndex (0,3,6),true,(238413/1000000)⟩, ⟨areaIndex (2,8,9),true,(98151/500000)⟩, ⟨areaIndex (3,5,7),true,(209163/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(229909/1000000)⟩, ⟨areaIndex (1,5,8),true,(90919/500000)⟩, ⟨areaIndex (2,4,7),true,(7993/40000)⟩,
   ⟨areaIndex (3,4,7),true,(146693/1000000)⟩, ⟨areaIndex (3,8,9),true,(293317/1000000)⟩, ⟨areaIndex (3,4,9),true,(332679/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 27,[18, 449, 434, 482, 51, 450, 356],⟨areaIndex (0,7,9),true,(86611/500000)⟩⟩, .regular ⟨.polynomial 28,[458, 450, 57, 50, 457, 451, 358],⟨areaIndex (1,7,9),true,(41177/200000)⟩⟩,
   .regular ⟨.polynomial 29,[487, 25, 459, 483, 19, 471, 431],⟨areaIndex (2,5,6),true,(52479/250000)⟩⟩, .regular ⟨.polynomial 80,[57, 448, 23, 42, 488, 49, 422],⟨areaIndex (0,2,8),true,(213523/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[489, 31, 21, 463, 57, 439, 352],⟨areaIndex (0,4,8),true,(3911/40000)⟩⟩, .regular ⟨.polynomial 62,[470, 436, 16, 12, 53, 440, 422],⟨areaIndex (3,5,8),true,(7219/40000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 437, 44, 50, 45, 62, 422],⟨areaIndex (2,7,8),true,(182219/1000000)⟩⟩, .regular ⟨.polynomial 32,[448, 449, 455, 444, 28, 441, 363],⟨areaIndex (5,7,9),true,(34723/250000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 439, 449, 12, 456, 18, 365],⟨areaIndex (4,8,9),true,(155387/1000000)⟩⟩, .regular ⟨.polynomial 65,[493, 12, 472],⟨areaIndex (0,1,3),true,(424413/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[494, 12, 465],⟨areaIndex (0,1,7),true,(175877/500000)⟩⟩, .regular ⟨.polynomial 34,[495, 12, 41],⟨areaIndex (0,1,9),true,(344667/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(344667/1000000)⟩, ⟨areaIndex (0,1,7),true,(175877/500000)⟩, ⟨areaIndex (0,1,3),true,(424413/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(155387/1000000)⟩, ⟨areaIndex (5,7,9),true,(34723/250000)⟩, ⟨areaIndex (2,7,8),true,(182219/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(7219/40000)⟩, ⟨areaIndex (0,4,8),true,(3911/40000)⟩, ⟨areaIndex (0,2,8),true,(213523/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(52479/250000)⟩, ⟨areaIndex (1,7,9),true,(41177/200000)⟩, ⟨areaIndex (0,7,9),true,(86611/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 66,[7, 12, 3],⟨areaIndex (0,4,9),true,(110921/250000)⟩⟩, .regular ⟨.polynomial 67,[44, 13, 444],⟨areaIndex (0,5,9),true,(102829/250000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 476, 464],⟨areaIndex (1,2,3),true,(415909/1000000)⟩⟩, .regular ⟨.polynomial 41,[477, 13, 452],⟨areaIndex (1,3,9),true,(78377/200000)⟩⟩,
   .regular ⟨.polynomial 75,[466, 24, 25],⟨areaIndex (2,3,4),true,(219759/500000)⟩⟩, .regular ⟨.polynomial 76,[467, 10, 455],⟨areaIndex (2,3,8),true,(368219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[463, 11, 42],⟨areaIndex (2,5,7),true,(380157/1000000)⟩⟩, .regular ⟨.polynomial 44,[464, 23, 450],⟨areaIndex (2,5,9),true,(191151/500000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 457, 454],⟨areaIndex (3,4,9),true,(332693/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 458, 13],⟨areaIndex (3,5,9),true,(88211/200000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(415909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[453, 492, 504, 507, 40, 480, 4],⟨areaIndex (5,6,7),true,(5383/12500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(5383/12500)⟩, ⟨areaIndex (1,2,5),true,(415909/1000000)⟩, ⟨areaIndex (3,5,9),true,(88211/200000)⟩,
   ⟨areaIndex (3,4,9),true,(332693/1000000)⟩, ⟨areaIndex (2,5,9),true,(191151/500000)⟩, ⟨areaIndex (2,5,7),true,(380157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(368219/1000000)⟩, ⟨areaIndex (2,3,4),true,(219759/500000)⟩, ⟨areaIndex (1,3,9),true,(78377/200000)⟩,
   ⟨areaIndex (1,2,3),true,(415909/1000000)⟩, ⟨areaIndex (0,5,9),true,(102829/250000)⟩, ⟨areaIndex (0,4,9),true,(110921/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[451, 52, 19, 503, 511, 9, 40],⟨areaIndex (1,2,8),true,(170823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[451, 19, 56, 504, 14, 487, 482],⟨areaIndex (1,7,8),true,(128853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[452, 20, 57, 505, 14, 10, 482],⟨areaIndex (1,8,9),true,(25407/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[450, 477, 489, 33, 17, 509],⟨areaIndex (0,3,7),true,(67069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[451, 478, 490, 34, 53, 24, 507],⟨areaIndex (0,7,8),true,(120163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[452, 479, 491, 35, 6, 386],⟨areaIndex (2,5,7),false,(148601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[453, 480, 492, 36, 495, 13],⟨areaIndex (3,4,7),true,(73369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[453, 478, 490, 6, 29, 473, 465],⟨areaIndex (7,8,9),true,(13419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[449, 23, 5, 491, 517, 509, 18],⟨areaIndex (0,5,8),true,(127831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[381, 9, 488, 491, 489, 31],⟨areaIndex (1,6,9),true,(103043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[382, 10, 489, 492, 500, 14, 476],⟨areaIndex (2,6,9),true,(126127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[451, 466, 8, 42, 500, 476, 14],⟨areaIndex (3,4,8),true,(192609/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(192609/1000000)⟩, ⟨areaIndex (2,6,9),true,(126127/1000000)⟩, ⟨areaIndex (1,6,9),true,(103043/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127831/1000000)⟩, ⟨areaIndex (7,8,9),true,(13419/125000)⟩, ⟨areaIndex (3,4,7),true,(73369/500000)⟩,
   ⟨areaIndex (2,5,7),false,(148601/250000)⟩, ⟨areaIndex (0,7,8),true,(120163/1000000)⟩, ⟨areaIndex (0,3,7),true,(67069/500000)⟩,
   ⟨areaIndex (1,8,9),true,(25407/62500)⟩, ⟨areaIndex (1,7,8),true,(128853/500000)⟩, ⟨areaIndex (1,2,8),true,(170823/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[452, 467, 9, 43, 51, 382, 470],⟨areaIndex (4,7,8),true,(149623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[394, 42, 18, 487, 394],⟨areaIndex (3,5,7),false,(433843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 62, 31, 483, 525, 523, 27],⟨areaIndex (0,1,8),true,(166321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[449, 473, 476, 8, 33, 474, 470],⟨areaIndex (5,7,8),true,(52487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[449, 32, 477, 45, 53, 37, 5],⟨areaIndex (2,6,7),true,(176931/1000000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 454] ⟨areaIndex (2,4,9),true,(120799/500000)⟩,
   .regular ⟨.polynomial 51,[480, 2],⟨areaIndex (2,3,5),true,(88103/125000)⟩⟩, .regular ⟨.polynomial 53,[522, 10, 37],⟨areaIndex (0,3,5),true,(200653/500000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 43, 481],⟨areaIndex (0,3,9),true,(10009/25000)⟩⟩, .regular ⟨.polynomial 71,[40, 16, 8],⟨areaIndex (0,4,7),true,(367561/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(44121/125000)⟩⟩, .regular ⟨.polynomial 1,[22, 506, 494],⟨areaIndex (1,2,4),true,(263823/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(263823/500000)⟩, ⟨areaIndex (0,5,7),true,(44121/125000)⟩, ⟨areaIndex (0,4,7),true,(367561/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(10009/25000)⟩, ⟨areaIndex (0,3,5),true,(200653/500000)⟩, ⟨areaIndex (2,3,5),true,(88103/125000)⟩,
   ⟨areaIndex (2,4,9),true,(120799/500000)⟩, ⟨areaIndex (2,6,7),true,(176931/1000000)⟩, ⟨areaIndex (5,7,8),true,(52487/500000)⟩,
   ⟨areaIndex (0,1,8),true,(166321/1000000)⟩, ⟨areaIndex (3,5,7),false,(433843/1000000)⟩, ⟨areaIndex (4,7,8),true,(149623/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 55,[507, 22, 11],⟨areaIndex (1,4,7),true,(500329/1000000)⟩⟩, .regular ⟨.polynomial 77,[499, 57, 18],⟨areaIndex (2,3,4),true,(439563/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[500, 9, 489],⟨areaIndex (2,3,6),true,(362931/1000000)⟩⟩, .regular ⟨.polynomial 78,[496, 44, 11],⟨areaIndex (2,5,7),true,(380193/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 489, 486],⟨areaIndex (3,4,9),true,(166369/500000)⟩⟩, .regular ⟨.polynomial 58,[491, 490, 21],⟨areaIndex (3,8,9),true,(36669/125000)⟩⟩,
   .regular ⟨.polynomial 9,[519, 504, 516, 4, 477],⟨areaIndex (3,4,7),true,(29349/200000)⟩⟩, .regular ⟨.polynomial 72,[7, 489, 6, 13, 472],⟨areaIndex (2,4,7),true,(199963/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 16, 513, 501, 26],⟨areaIndex (1,5,8),true,(182033/1000000)⟩⟩, .regular ⟨.polynomial 15,[519, 5, 514, 507, 19],⟨areaIndex (1,2,7),true,(230267/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[520, 6, 515, 508, 465],⟨areaIndex (3,5,7),true,(837/4000)⟩⟩, .regular ⟨.polynomial 20,[504, 14, 490, 541, 39, 538, 485],⟨areaIndex (2,8,9),true,(98179/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(98179/500000)⟩, ⟨areaIndex (3,5,7),true,(837/4000)⟩, ⟨areaIndex (1,2,7),true,(230267/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(182033/1000000)⟩, ⟨areaIndex (2,4,7),true,(199963/1000000)⟩, ⟨areaIndex (3,4,7),true,(29349/200000)⟩,
   ⟨areaIndex (3,8,9),true,(36669/125000)⟩, ⟨areaIndex (3,4,9),true,(166369/500000)⟩, ⟨areaIndex (2,5,7),true,(380193/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(362931/1000000)⟩, ⟨areaIndex (2,3,4),true,(439563/1000000)⟩, ⟨areaIndex (1,4,7),true,(500329/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[45, 533, 17, 544, 524, 541, 481],⟨areaIndex (0,3,6),true,(59629/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 545, 518, 542, 3, 534, 482],⟨areaIndex (0,6,7),true,(165857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 546, 518, 543, 528, 535, 483],⟨areaIndex (0,6,9),true,(2323/15625)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 519, 542, 47, 30, 482],⟨areaIndex (0,8,9),true,(2383/12500)⟩⟩,
   .regular ⟨.polynomial 27,[18, 513, 498, 546, 51, 514, 420],⟨areaIndex (0,7,9),true,(173321/1000000)⟩⟩, .regular ⟨.polynomial 28,[522, 514, 57, 50, 521, 515, 422],⟨areaIndex (1,7,9),true,(206009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[551, 25, 523, 547, 19, 535, 495],⟨areaIndex (2,5,6),true,(104977/500000)⟩⟩, .regular ⟨.polynomial 80,[57, 512, 23, 42, 552, 49, 486],⟨areaIndex (0,2,8),true,(213787/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[553, 31, 21, 527, 57, 503, 416],⟨areaIndex (0,4,8),true,(24457/250000)⟩⟩, .regular ⟨.polynomial 62,[534, 500, 16, 12, 53, 504, 486],⟨areaIndex (3,5,8),true,(36119/200000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 501, 44, 50, 45, 62, 486],⟨areaIndex (2,7,8),true,(182403/1000000)⟩⟩, .regular ⟨.polynomial 32,[512, 513, 519, 508, 28, 505, 427],⟨areaIndex (5,7,9),true,(8681/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8681/62500)⟩, ⟨areaIndex (2,7,8),true,(182403/1000000)⟩, ⟨areaIndex (3,5,8),true,(36119/200000)⟩,
   ⟨areaIndex (0,4,8),true,(24457/250000)⟩, ⟨areaIndex (0,2,8),true,(213787/1000000)⟩, ⟨areaIndex (2,5,6),true,(104977/500000)⟩,
   ⟨areaIndex (1,7,9),true,(206009/1000000)⟩, ⟨areaIndex (0,7,9),true,(173321/1000000)⟩, ⟨areaIndex (0,8,9),true,(2383/12500)⟩,
   ⟨areaIndex (0,6,9),true,(2323/15625)⟩, ⟨areaIndex (0,6,7),true,(165857/1000000)⟩, ⟨areaIndex (0,3,6),true,(59629/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 64,[22, 503, 513, 12, 520, 18, 429],⟨areaIndex (4,8,9),true,(155441/1000000)⟩⟩, .regular ⟨.polynomial 65,[557, 12, 536],⟨areaIndex (0,1,3),true,(106129/250000)⟩⟩,
   .regular ⟨.polynomial 33,[558, 12, 529],⟨areaIndex (0,1,7),true,(351857/1000000)⟩⟩, .regular ⟨.polynomial 34,[559, 12, 41],⟨areaIndex (0,1,9),true,(68943/200000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 12, 3],⟨areaIndex (0,4,9),true,(443909/1000000)⟩⟩, .regular ⟨.polynomial 67,[44, 13, 508],⟨areaIndex (0,5,9),true,(411471/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 540, 528],⟨areaIndex (1,2,3),true,(416267/1000000)⟩⟩, .regular ⟨.polynomial 41,[541, 13, 516],⟨areaIndex (1,3,9),true,(392009/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[530, 24, 25],⟨areaIndex (2,3,4),true,(109927/250000)⟩⟩, .regular ⟨.polynomial 76,[531, 10, 519],⟨areaIndex (2,3,8),true,(368403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[527, 11, 42],⟨areaIndex (2,5,7),true,(380377/1000000)⟩⟩, .regular ⟨.polynomial 44,[528, 23, 514],⟨areaIndex (2,5,9),true,(191179/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(191179/500000)⟩, ⟨areaIndex (2,5,7),true,(380377/1000000)⟩, ⟨areaIndex (2,3,8),true,(368403/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(109927/250000)⟩, ⟨areaIndex (1,3,9),true,(392009/1000000)⟩, ⟨areaIndex (1,2,3),true,(416267/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(411471/1000000)⟩, ⟨areaIndex (0,4,9),true,(443909/1000000)⟩, ⟨areaIndex (0,1,9),true,(68943/200000)⟩,
   ⟨areaIndex (0,1,7),true,(351857/1000000)⟩, ⟨areaIndex (0,1,3),true,(106129/250000)⟩, ⟨areaIndex (4,8,9),true,(155441/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[29, 521, 518],⟨areaIndex (3,4,9),true,(66549/200000)⟩⟩, .regular ⟨.polynomial 46,[26, 522, 13],⟨areaIndex (3,5,9),true,(220573/500000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(416267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[517, 556, 568, 571, 40, 544, 4],⟨areaIndex (5,6,7),true,(430789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[515, 52, 19, 567, 575, 9, 40],⟨areaIndex (1,2,8),true,(341757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[515, 19, 56, 568, 14, 551, 546],⟨areaIndex (1,7,8),true,(51557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[516, 20, 57, 569, 14, 10, 546],⟨areaIndex (1,8,9),true,(406571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[514, 541, 553, 33, 17, 573],⟨areaIndex (0,3,7),true,(16769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[515, 542, 554, 34, 53, 24, 571],⟨areaIndex (0,7,8),true,(12021/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[516, 543, 555, 35, 6, 450],⟨areaIndex (2,5,7),false,(297177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[517, 544, 556, 36, 559, 13],⟨areaIndex (3,4,7),true,(29353/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[517, 542, 554, 6, 29, 537, 529],⟨areaIndex (7,8,9),true,(13421/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13421/125000)⟩, ⟨areaIndex (3,4,7),true,(29353/200000)⟩, ⟨areaIndex (2,5,7),false,(297177/500000)⟩,
   ⟨areaIndex (0,7,8),true,(12021/100000)⟩, ⟨areaIndex (0,3,7),true,(16769/125000)⟩, ⟨areaIndex (1,8,9),true,(406571/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(51557/200000)⟩, ⟨areaIndex (1,2,8),true,(341757/1000000)⟩, ⟨areaIndex (5,6,7),true,(430789/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(416267/1000000)⟩, ⟨areaIndex (3,5,9),true,(220573/500000)⟩, ⟨areaIndex (3,4,9),true,(66549/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[513, 23, 5, 555, 581, 573, 18],⟨areaIndex (0,5,8),true,(15981/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[445, 9, 552, 555, 553, 31],⟨areaIndex (1,6,9),true,(103057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[446, 10, 553, 556, 564, 14, 540],⟨areaIndex (2,6,9),true,(126133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[515, 530, 8, 42, 564, 540, 14],⟨areaIndex (3,4,8),true,(192671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[516, 531, 9, 43, 51, 446, 534],⟨areaIndex (4,7,8),true,(149649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[458, 42, 18, 551, 458],⟨areaIndex (3,5,7),false,(433623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 62, 31, 547, 589, 587, 27],⟨areaIndex (0,1,8),true,(33271/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[513, 537, 540, 8, 33, 538, 534],⟨areaIndex (5,7,8),true,(10499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[513, 32, 541, 45, 53, 37, 5],⟨areaIndex (2,6,7),true,(44237/250000)⟩⟩, .support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 518] ⟨areaIndex (2,4,9),true,(120817/500000)⟩,
   .regular ⟨.polynomial 51,[544, 2],⟨areaIndex (2,3,5),true,(17621/25000)⟩⟩, .regular ⟨.polynomial 53,[586, 10, 37],⟨areaIndex (0,3,5),true,(401443/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(401443/1000000)⟩, ⟨areaIndex (2,3,5),true,(17621/25000)⟩, ⟨areaIndex (2,4,9),true,(120817/500000)⟩,
   ⟨areaIndex (2,6,7),true,(44237/250000)⟩, ⟨areaIndex (5,7,8),true,(10499/100000)⟩, ⟨areaIndex (0,1,8),true,(33271/200000)⟩,
   ⟨areaIndex (3,5,7),false,(433623/1000000)⟩, ⟨areaIndex (4,7,8),true,(149649/1000000)⟩, ⟨areaIndex (3,4,8),true,(192671/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(126133/1000000)⟩, ⟨areaIndex (1,6,9),true,(103057/1000000)⟩, ⟨areaIndex (0,5,8),true,(15981/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 70,[16, 43, 545],⟨areaIndex (0,3,9),true,(400473/1000000)⟩⟩, .regular ⟨.polynomial 71,[40, 16, 8],⟨areaIndex (0,4,7),true,(367687/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(44131/125000)⟩⟩, .regular ⟨.polynomial 1,[22, 570, 558],⟨areaIndex (1,2,4),true,(527757/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[571, 22, 11],⟨areaIndex (1,4,7),true,(250217/500000)⟩⟩, .regular ⟨.polynomial 77,[563, 57, 18],⟨areaIndex (2,3,4),true,(27483/62500)⟩⟩,
   .regular ⟨.polynomial 56,[564, 9, 553],⟨areaIndex (2,3,6),true,(90737/250000)⟩⟩, .regular ⟨.polynomial 78,[560, 44, 11],⟨areaIndex (2,5,7),true,(380393/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[21, 553, 550],⟨areaIndex (3,4,9),true,(66553/200000)⟩⟩, .regular ⟨.polynomial 58,[555, 554, 21],⟨areaIndex (3,8,9),true,(36671/125000)⟩⟩,
   .regular ⟨.polynomial 9,[583, 568, 580, 4, 541],⟨areaIndex (3,4,7),true,(9173/62500)⟩⟩, .regular ⟨.polynomial 72,[7, 553, 6, 13, 536],⟨areaIndex (2,4,7),true,(100013/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(100013/500000)⟩, ⟨areaIndex (3,4,7),true,(9173/62500)⟩, ⟨areaIndex (3,8,9),true,(36671/125000)⟩,
   ⟨areaIndex (3,4,9),true,(66553/200000)⟩, ⟨areaIndex (2,5,7),true,(380393/1000000)⟩, ⟨areaIndex (2,3,6),true,(90737/250000)⟩,
   ⟨areaIndex (2,3,4),true,(27483/62500)⟩, ⟨areaIndex (1,4,7),true,(250217/500000)⟩, ⟨areaIndex (1,2,4),true,(527757/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(44131/125000)⟩, ⟨areaIndex (0,4,7),true,(367687/1000000)⟩, ⟨areaIndex (0,3,9),true,(400473/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 13,[33, 16, 577, 565, 26],⟨areaIndex (1,5,8),true,(182123/1000000)⟩⟩, .regular ⟨.polynomial 15,[583, 5, 578, 571, 19],⟨areaIndex (1,2,7),true,(230427/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[584, 6, 579, 572, 529],⟨areaIndex (3,5,7),true,(209289/1000000)⟩⟩, .regular ⟨.polynomial 20,[568, 14, 554, 605, 39, 602, 549],⟨areaIndex (2,8,9),true,(196383/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 597, 17, 608, 588, 605, 545],⟨areaIndex (0,3,6),true,(59641/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 609, 582, 606, 3, 598, 546],⟨areaIndex (0,6,7),true,(165903/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 610, 582, 607, 592, 599, 547],⟨areaIndex (0,6,9),true,(148679/1000000)⟩⟩, .regular ⟨.polynomial 60,[41, 24, 583, 606, 47, 30, 546],⟨areaIndex (0,8,9),true,(95347/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 577, 562, 610, 51, 578, 484],⟨areaIndex (0,7,9),true,(173367/1000000)⟩⟩, .regular ⟨.polynomial 28,[586, 578, 57, 50, 585, 579, 486],⟨areaIndex (1,7,9),true,(41213/200000)⟩⟩,
   .regular ⟨.polynomial 29,[615, 25, 587, 611, 19, 599, 559],⟨areaIndex (2,5,6),true,(209971/1000000)⟩⟩, .regular ⟨.polynomial 80,[57, 576, 23, 42, 616, 49, 550],⟨areaIndex (0,2,8),true,(213907/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(213907/1000000)⟩, ⟨areaIndex (2,5,6),true,(209971/1000000)⟩, ⟨areaIndex (1,7,9),true,(41213/200000)⟩,
   ⟨areaIndex (0,7,9),true,(173367/1000000)⟩, ⟨areaIndex (0,8,9),true,(95347/500000)⟩, ⟨areaIndex (0,6,9),true,(148679/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(165903/1000000)⟩, ⟨areaIndex (0,3,6),true,(59641/250000)⟩, ⟨areaIndex (2,8,9),true,(196383/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(209289/1000000)⟩, ⟨areaIndex (1,2,7),true,(230427/1000000)⟩, ⟨areaIndex (1,5,8),true,(182123/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 73,[617, 31, 21, 591, 57, 567, 480],⟨areaIndex (0,4,8),true,(24463/250000)⟩⟩, .regular ⟨.polynomial 62,[598, 564, 16, 12, 53, 568, 550],⟨areaIndex (3,5,8),true,(180649/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 565, 44, 50, 45, 62, 550],⟨areaIndex (2,7,8),true,(91243/500000)⟩⟩, .regular ⟨.polynomial 32,[576, 577, 583, 572, 28, 569, 491],⟨areaIndex (5,7,9),true,(69449/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 567, 577, 12, 584, 18, 493],⟨areaIndex (4,8,9),true,(77733/500000)⟩⟩, .regular ⟨.polynomial 65,[621, 12, 600],⟨areaIndex (0,1,3),true,(106141/250000)⟩⟩,
   .regular ⟨.polynomial 33,[622, 12, 593],⟨areaIndex (0,1,7),true,(351903/1000000)⟩⟩, .regular ⟨.polynomial 34,[623, 12, 41],⟨areaIndex (0,1,9),true,(10773/31250)⟩⟩,
   .regular ⟨.polynomial 67,[43, 12, 571],⟨areaIndex (0,5,9),true,(205771/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 603, 591],⟨areaIndex (1,2,3),true,(416427/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[604, 12, 579],⟨areaIndex (1,3,9),true,(78413/200000)⟩⟩, .regular ⟨.polynomial 75,[593, 23, 24],⟨areaIndex (2,3,4),true,(219897/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(219897/500000)⟩, ⟨areaIndex (1,3,9),true,(78413/200000)⟩, ⟨areaIndex (1,2,3),true,(416427/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(205771/500000)⟩, ⟨areaIndex (0,1,9),true,(10773/31250)⟩, ⟨areaIndex (0,1,7),true,(351903/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(106141/250000)⟩, ⟨areaIndex (4,8,9),true,(77733/500000)⟩, ⟨areaIndex (5,7,9),true,(69449/500000)⟩,
   ⟨areaIndex (2,7,8),true,(91243/500000)⟩, ⟨areaIndex (3,5,8),true,(180649/1000000)⟩, ⟨areaIndex (0,4,8),true,(24463/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 76,[594, 9, 582],⟨areaIndex (2,3,8),true,(184243/500000)⟩⟩, .regular ⟨.polynomial 43,[590, 10, 41],⟨areaIndex (2,5,7),true,(95119/250000)⟩⟩,
   .regular ⟨.polynomial 44,[591, 22, 577],⟨areaIndex (2,5,9),true,(382383/1000000)⟩⟩, .regular ⟨.polynomial 45,[28, 584, 581],⟨areaIndex (3,4,9),true,(10399/31250)⟩⟩,
   .regular ⟨.polynomial 46,[25, 585, 12],⟨areaIndex (3,5,9),true,(441187/1000000)⟩⟩, .regular ⟨.polynomial 68,[7],⟨areaIndex (1,2,5),true,(416427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[580, 619, 631, 634, 39, 607, 4],⟨areaIndex (5,6,7),true,(53857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[578, 51, 18, 630, 638, 9, 39],⟨areaIndex (1,2,8),true,(341807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[578, 18, 55, 631, 13, 614, 609],⟨areaIndex (1,7,8),true,(257821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[579, 19, 56, 632, 13, 10, 609],⟨areaIndex (1,8,9),true,(203299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[577, 604, 616, 32, 16, 636],⟨areaIndex (0,3,7),true,(134159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[578, 605, 617, 33, 52, 23, 634],⟨areaIndex (0,7,8),true,(15029/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15029/125000)⟩, ⟨areaIndex (0,3,7),true,(134159/1000000)⟩, ⟨areaIndex (1,8,9),true,(203299/500000)⟩,
   ⟨areaIndex (1,7,8),true,(257821/1000000)⟩, ⟨areaIndex (1,2,8),true,(341807/1000000)⟩, ⟨areaIndex (5,6,7),true,(53857/125000)⟩,
   ⟨areaIndex (1,2,5),true,(416427/1000000)⟩, ⟨areaIndex (3,5,9),true,(441187/1000000)⟩, ⟨areaIndex (3,4,9),true,(10399/31250)⟩,
   ⟨areaIndex (2,5,9),true,(382383/1000000)⟩, ⟨areaIndex (2,5,7),true,(95119/250000)⟩, ⟨areaIndex (2,3,8),true,(184243/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[579, 606, 618, 34, 6, 513],⟨areaIndex (2,5,7),false,(148583/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[580, 607, 619, 35, 622, 13],⟨areaIndex (3,4,7),true,(146777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[580, 605, 617, 6, 28, 600, 592],⟨areaIndex (7,8,9),true,(859/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[576, 22, 5, 618, 644, 636, 18],⟨areaIndex (0,5,8),true,(7991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[508, 9, 615, 618, 616, 30],⟨areaIndex (1,6,9),true,(103063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[509, 10, 616, 619, 627, 14, 603],⟨areaIndex (2,6,9),true,(15767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[578, 593, 8, 41, 627, 603, 14],⟨areaIndex (3,4,8),true,(192699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[579, 594, 9, 42, 50, 509, 597],⟨areaIndex (4,7,8),true,(7483/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[521, 41, 18, 614, 521],⟨areaIndex (3,5,7),false,(108381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 61, 30, 610, 652, 650, 26],⟨areaIndex (0,1,8),true,(166369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[576, 600, 603, 8, 32, 601, 597],⟨areaIndex (5,7,8),true,(52499/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[576, 31, 604, 44, 52, 36, 5],⟨areaIndex (2,6,7),true,(35391/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(35391/200000)⟩, ⟨areaIndex (5,7,8),true,(52499/500000)⟩, ⟨areaIndex (0,1,8),true,(166369/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(108381/250000)⟩, ⟨areaIndex (4,7,8),true,(7483/50000)⟩, ⟨areaIndex (3,4,8),true,(192699/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(15767/125000)⟩, ⟨areaIndex (1,6,9),true,(103063/1000000)⟩, ⟨areaIndex (0,5,8),true,(7991/62500)⟩,
   ⟨areaIndex (7,8,9),true,(859/8000)⟩, ⟨areaIndex (3,4,7),true,(146777/1000000)⟩, ⟨areaIndex (2,5,7),false,(148583/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 69 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 581] ⟨areaIndex (2,4,9),true,(241649/1000000)⟩, .regular ⟨.polynomial 53,[648, 9, 35],⟨areaIndex (0,3,5),true,(80301/200000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 41, 607],⟨areaIndex (0,3,9),true,(200263/500000)⟩⟩, .regular ⟨.polynomial 54,[11, 15, 4],⟨areaIndex (0,5,7),true,(176543/500000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 631, 619],⟨areaIndex (1,2,4),true,(527807/1000000)⟩⟩, .regular ⟨.polynomial 55,[632, 20, 9],⟨areaIndex (1,4,7),true,(500481/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[624, 54, 16],⟨areaIndex (2,3,4),true,(439803/1000000)⟩⟩, .regular ⟨.polynomial 56,[625, 7, 614],⟨areaIndex (2,3,6),true,(72591/200000)⟩⟩,
   .regular ⟨.polynomial 78,[621, 41, 9],⟨areaIndex (2,5,7),true,(95121/250000)⟩⟩, .regular ⟨.polynomial 79,[19, 614, 611],⟨areaIndex (3,4,9),true,(332777/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[616, 615, 19],⟨areaIndex (3,8,9),true,(2347/8000)⟩⟩, .regular ⟨.polynomial 9,[644, 629, 641, 4, 602],⟨areaIndex (3,4,7),true,(73389/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73389/500000)⟩, ⟨areaIndex (3,8,9),true,(2347/8000)⟩, ⟨areaIndex (3,4,9),true,(332777/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(95121/250000)⟩, ⟨areaIndex (2,3,6),true,(72591/200000)⟩, ⟨areaIndex (2,3,4),true,(439803/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(500481/1000000)⟩, ⟨areaIndex (1,2,4),true,(527807/1000000)⟩, ⟨areaIndex (0,5,7),true,(176543/500000)⟩,
   ⟨areaIndex (0,3,9),true,(200263/500000)⟩, ⟨areaIndex (0,3,5),true,(80301/200000)⟩, ⟨areaIndex (2,4,9),true,(241649/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 72,[7, 614, 6, 11, 597],⟨areaIndex (2,4,7),true,(100027/500000)⟩⟩, .regular ⟨.polynomial 13,[31, 14, 638, 626, 24],⟨areaIndex (1,5,8),true,(45541/250000)⟩⟩,
   .regular ⟨.polynomial 15,[644, 5, 639, 632, 17],⟨areaIndex (1,2,7),true,(230499/1000000)⟩⟩, .regular ⟨.polynomial 20,[628, 12, 614, 665, 36, 662, 609],⟨areaIndex (2,8,9),true,(98197/500000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 668, 640, 665, 650, 657, 605],⟨areaIndex (0,6,9),true,(74341/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 19, 641, 664, 42, 25, 604],⟨areaIndex (0,8,9),true,(190717/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[643, 635, 50, 44, 642, 636, 543],⟨areaIndex (1,7,9),true,(206091/1000000)⟩⟩, .regular ⟨.polynomial 29,[672, 19, 644, 668, 15, 656, 616],⟨areaIndex (2,5,6),true,(104989/500000)⟩⟩,
   .regular ⟨.polynomial 80,[50, 633, 18, 36, 673, 43, 607],⟨areaIndex (0,2,8),true,(213961/1000000)⟩⟩, .regular ⟨.polynomial 73,[674, 25, 17, 648, 50, 624, 537],⟨areaIndex (0,4,8),true,(97863/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[655, 621, 12, 8, 47, 625, 607],⟨areaIndex (3,5,8),true,(90337/500000)⟩⟩, .regular ⟨.polynomial 64,[16, 622, 632, 7, 639, 12, 548],⟨areaIndex (4,8,9),true,(155477/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(155477/1000000)⟩, ⟨areaIndex (3,5,8),true,(90337/500000)⟩, ⟨areaIndex (0,4,8),true,(97863/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(213961/1000000)⟩, ⟨areaIndex (2,5,6),true,(104989/500000)⟩, ⟨areaIndex (1,7,9),true,(206091/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(190717/1000000)⟩, ⟨areaIndex (0,6,9),true,(74341/500000)⟩, ⟨areaIndex (2,8,9),true,(98197/500000)⟩,
   ⟨areaIndex (1,2,7),true,(230499/1000000)⟩, ⟨areaIndex (1,5,8),true,(45541/250000)⟩, ⟨areaIndex (2,4,7),true,(100027/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[676, 7, 31],⟨areaIndex (0,1,9),true,(68949/200000)⟩⟩, .regular ⟨.polynomial 35,[672, 3, 30],⟨areaIndex (0,3,4),true,(191781/500000)⟩⟩,
   .regular ⟨.polynomial 67,[34, 8, 625],⟨areaIndex (0,5,9),true,(411573/1000000)⟩⟩, .regular ⟨.polynomial 41,[657, 8, 632],⟨areaIndex (1,3,9),true,(392091/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[655, 42, 4],⟨areaIndex (1,4,9),true,(26203/40000)⟩⟩, .regular ⟨.polynomial 75,[647, 16, 17],⟨areaIndex (2,3,4),true,(54979/125000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 635, 632],⟨areaIndex (3,4,9),true,(166389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[629, 668, 680, 683, 5, 664, 1],⟨areaIndex (3,4,6),true,(442693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[626, 9, 40, 679, 7, 4, 656],⟨areaIndex (1,8,9),true,(406609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[624, 651, 663, 18, 35, 12, 680],⟨areaIndex (0,7,8),true,(120241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[625, 652, 664, 19, 667, 4],⟨areaIndex (3,4,7),true,(73391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[619, 634, 2, 21, 668, 644, 4],⟨areaIndex (3,4,8),true,(24089/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(24089/125000)⟩, ⟨areaIndex (3,4,7),true,(73391/500000)⟩, ⟨areaIndex (0,7,8),true,(120241/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(406609/1000000)⟩, ⟨areaIndex (3,4,6),true,(442693/1000000)⟩, ⟨areaIndex (3,4,9),true,(166389/500000)⟩,
   ⟨areaIndex (2,3,4),true,(54979/125000)⟩, ⟨areaIndex (1,4,9),true,(26203/40000)⟩, ⟨areaIndex (1,3,9),true,(392091/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(411573/1000000)⟩, ⟨areaIndex (0,3,4),true,(191781/500000)⟩, ⟨areaIndex (0,1,9),true,(68949/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[614, 638, 641, 1, 13, 639, 635],⟨areaIndex (5,7,8),true,(105001/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105001/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(411573/1000000)⟩, ⟨areaIndex (0,7,8),true,(120241/1000000)⟩, ⟨areaIndex (1,2,4),true,(527807/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(392091/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(26203/40000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(206091/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(72591/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(104989/500000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(442693/1000000)⟩, ⟨areaIndex (3,4,8),true,(24089/125000)⟩, ⟨areaIndex (5,7,8),true,(105001/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmStage0
