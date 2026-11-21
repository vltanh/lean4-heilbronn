module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhpStage0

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (3,6,8) false, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,7) true, Bracket.fact (0,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(147076929581/250000000000)⟩, ⟨areaIndex (3,4,9),false,(339688751849/500000000000)⟩, ⟨areaIndex (2,5,9),false,(41912252169/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(474956932857/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(167017845601/250000000000)⟩, ⟨areaIndex (2,3,5),false,(236109241/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(803381231/1000000000)⟩, ⟨areaIndex (1,5,9),false,(229419971041/250000000000)⟩, ⟨areaIndex (1,4,9),false,(106237899237/125000000000)⟩,
   ⟨areaIndex (1,4,7),false,(8934035839/12500000000)⟩, ⟨areaIndex (1,3,5),false,(986114449/1000000000)⟩, ⟨areaIndex (1,3,4),false,(52920946001/62500000000)⟩,
   ⟨areaIndex (1,2,4),false,(731441/1000000)⟩, ⟨areaIndex (1,2,3),false,(663416987/1000000000)⟩, ⟨areaIndex (0,5,9),false,(622877/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(67432041143/125000000000)⟩, ⟨areaIndex (0,4,9),false,(144211657531/200000000000)⟩, ⟨areaIndex (0,4,7),false,(558458994309/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,4),false,(582440660329/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(63796030509/125000000000)⟩,
   ⟨areaIndex (0,2,7),false,(17851687401/31250000000)⟩, ⟨areaIndex (0,2,5),false,(137149417999/250000000000)⟩, ⟨areaIndex (0,2,4),false,(696714615861/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(108828010679/125000000000)⟩, ⟨areaIndex (0,1,9),false,(289537573301/500000000000)⟩, ⟨areaIndex (0,1,7),false,(542130099397/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(72176962867/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(107541989019/250000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(38618148703/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(151038393131/200000000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(21847924901/200000000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(166422497423/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(1160025219/10000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(37912422019/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(415944163763/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (474956932857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (167017845601/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (144211657531/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (558458994309/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (63796030509/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (17851687401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (137149417999/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (696714615861/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (289537573301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (72176962867/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (166422497423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (1160025219/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (37912422019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (415944163763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,9) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 1 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 2 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 6 1 5 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 8 1 3 5 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 0 2 6 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 3 1 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 6 1 5 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 0 2 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 6 9 0 2 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 0 2 3 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,1,6,7)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,4,5)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,4,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,2,6,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,4,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,5,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-105741/100000),[(0,2,4)]), ((105741/100000),[(0,2,7)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 2 9 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[(0,2,4),(0,2,9)]), ((-1156/625),[(0,2,4)]), ((-1156/625),[(0,4,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 0) (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-20164/15625),[(0,2,8)]), ((-20164/15625),[(0,8,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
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
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,6,7)]), ((-1),[(3,6,7)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,4,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,5,9) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,4,7) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,3,6) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,5,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (3,6,9) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,8,9) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (5,6,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,2,3,6,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,0,3,6,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨3,0,2,6,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 2 1 3 6 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 5 0 3 8 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 3 8 0 2 4 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 7 8 0 2 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 8 9 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,6,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,2,3,6)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,5,6)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,3,4,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,1,7) 6

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (0,2,5) 6

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,4) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (2,3,8) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (3,4,9) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (5,6,9) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨0,2,3,4,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,2,6,7,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨6,0,2,3,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 0 4 2 3 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 5 9 2 3 6 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (3,7,8,9)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 2 3 5 6 7 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 5 8 1 3 4 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (3,6,7,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (1,4,8,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 79, 70],⟨areaIndex (2,6,9),false,(324369/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 63, 53],⟨areaIndex (1,2,7),false,(477417/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 61, 51],⟨areaIndex (1,2,4),true,(295239/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 55, 50],⟨areaIndex (3,5,7),false,(572437/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 74, 83, 77, 24],⟨areaIndex (0,4,6),true,(187113/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 63, 67, 65, 15],⟨areaIndex (1,4,7),true,(44193/100000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 57, 83, 60, 30],⟨areaIndex (2,4,9),true,(13249/62500)⟩⟩, .regular ⟨.polynomial 7,[87, 55, 86, 57, 29],⟨areaIndex (2,4,6),true,(82473/500000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 60, 89, 70, 21],⟨areaIndex (0,3,7),true,(31119/200000)⟩⟩, .regular ⟨.polynomial 9,[90, 46, 84, 60, 13],⟨areaIndex (0,3,9),true,(151387/500000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 62, 72, 64, 23],⟨areaIndex (3,4,7),true,(145427/1000000)⟩⟩, .regular ⟨.polynomial 11,[75, 63, 73, 64, 24],⟨areaIndex (3,5,7),true,(12697/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12697/62500)⟩, ⟨areaIndex (3,4,7),true,(145427/1000000)⟩, ⟨areaIndex (0,3,9),true,(151387/500000)⟩,
   ⟨areaIndex (0,3,7),true,(31119/200000)⟩, ⟨areaIndex (2,4,6),true,(82473/500000)⟩, ⟨areaIndex (2,4,9),true,(13249/62500)⟩,
   ⟨areaIndex (1,4,7),true,(44193/100000)⟩, ⟨areaIndex (0,4,6),true,(187113/1000000)⟩, ⟨areaIndex (3,5,7),false,(572437/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(295239/1000000)⟩, ⟨areaIndex (1,2,7),false,(477417/1000000)⟩, ⟨areaIndex (2,6,9),false,(324369/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[98, 61, 92, 71, 24],⟨areaIndex (0,4,8),true,(107521/1000000)⟩⟩, .regular ⟨.polynomial 13,[78, 62, 72, 67, 25],⟨areaIndex (3,4,8),true,(131903/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 56, 7, 57, 20],⟨areaIndex (4,5,9),true,(121431/1000000)⟩⟩, .regular ⟨.polynomial 15,[75, 3, 73, 58, 25],⟨areaIndex (4,5,7),true,(48637/500000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 47, 86, 64, 15],⟨areaIndex (0,5,6),true,(3333/31250)⟩⟩, .regular ⟨.polynomial 17,[79, 64, 75, 69, 13],⟨areaIndex (1,2,7),true,(39519/250000)⟩⟩,
   .regular ⟨.polynomial 18,[80, 47, 76, 56, 14],⟨areaIndex (1,7,9),true,(63929/500000)⟩⟩, .regular ⟨.polynomial 19,[77, 53, 0, 3, 28],⟨areaIndex (5,7,9),true,(21541/200000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 95, 69, 107, 79, 101, 39],⟨areaIndex (1,2,8),true,(224369/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 96, 51, 102, 67, 12, 39],⟨areaIndex (2,7,8),true,(168507/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 12, 50, 103, 67, 97, 40],⟨areaIndex (2,8,9),true,(95241/500000)⟩⟩, .regular ⟨.polynomial 23,[81, 93, 3, 107, 4, 6, 30],⟨areaIndex (0,6,7),true,(48053/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(48053/500000)⟩, ⟨areaIndex (2,8,9),true,(95241/500000)⟩, ⟨areaIndex (2,7,8),true,(168507/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(224369/1000000)⟩, ⟨areaIndex (5,7,9),true,(21541/200000)⟩, ⟨areaIndex (1,7,9),true,(63929/500000)⟩,
   ⟨areaIndex (1,2,7),true,(39519/250000)⟩, ⟨areaIndex (0,5,6),true,(3333/31250)⟩, ⟨areaIndex (4,5,7),true,(48637/500000)⟩,
   ⟨areaIndex (4,5,9),true,(121431/1000000)⟩, ⟨areaIndex (3,4,8),true,(131903/1000000)⟩, ⟨areaIndex (0,4,8),true,(107521/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[12, 107, 82, 99, 86, 96, 34],⟨areaIndex (0,7,8),true,(98119/1000000)⟩⟩, .regular ⟨.polynomial 25,[104, 86, 95, 94, 102, 88, 52],⟨areaIndex (2,6,9),true,(107847/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[84, 77, 6, 95, 83, 78, 31],⟨areaIndex (1,7,9),true,(33699/200000)⟩⟩, .regular ⟨.polynomial 27,[85, 1, 7, 95, 0, 75, 34],⟨areaIndex (2,6,7),true,(2191/20000)⟩⟩,
   .regular ⟨.polynomial 28,[109, 58, 80, 100, 19, 74, 49],⟨areaIndex (3,5,8),true,(76727/500000)⟩⟩, .regular ⟨.polynomial 29,[83, 99, 105, 3, 109, 69, 53],⟨areaIndex (4,6,9),true,(30291/100000)⟩⟩,
   .regular ⟨.polynomial 30,[111, 64, 106, 74, 110, 68, 36],⟨areaIndex (0,7,9),true,(192973/1000000)⟩⟩, .regular ⟨.polynomial 31,[74, 75, 81, 69, 84, 65, 37],⟨areaIndex (5,7,9),true,(617/5000)⟩⟩,
   .regular ⟨.polynomial 32,[116, 8, 88],⟨areaIndex (0,1,7),true,(141053/500000)⟩⟩, .regular ⟨.polynomial 33,[113, 107, 36],⟨areaIndex (0,2,5),true,(312043/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[114, 54, 27],⟨areaIndex (0,4,9),true,(79123/200000)⟩⟩, .regular ⟨.polynomial 35,[114, 105, 9],⟨areaIndex (0,2,9),true,(293847/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(293847/1000000)⟩, ⟨areaIndex (0,4,9),true,(79123/200000)⟩, ⟨areaIndex (0,2,5),true,(312043/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(141053/500000)⟩, ⟨areaIndex (5,7,9),true,(617/5000)⟩, ⟨areaIndex (0,7,9),true,(192973/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(30291/100000)⟩, ⟨areaIndex (3,5,8),true,(76727/500000)⟩, ⟨areaIndex (2,6,7),true,(2191/20000)⟩,
   ⟨areaIndex (1,7,9),true,(33699/200000)⟩, ⟨areaIndex (2,6,9),true,(107847/1000000)⟩, ⟨areaIndex (0,7,8),true,(98119/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[111, 23, 22],⟨areaIndex (0,3,4),true,(41553/125000)⟩⟩, .regular ⟨.polynomial 37,[28, 6, 75],⟨areaIndex (0,3,9),true,(13799/31250)⟩⟩,
   .regular ⟨.polynomial 38,[25, 13, 73],⟨areaIndex (0,4,7),true,(3733/12500)⟩⟩, .regular ⟨.polynomial 39,[21, 101, 91],⟨areaIndex (1,2,3),true,(86019/250000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 99, 89],⟨areaIndex (1,2,4),true,(410369/1000000)⟩⟩, .regular ⟨.polynomial 41,[103, 14, 79],⟨areaIndex (1,3,9),true,(70899/200000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 14, 83],⟨areaIndex (2,3,6),true,(5911/20000)⟩⟩, .regular ⟨.polynomial 43,[95, 21, 82],⟨areaIndex (2,3,8),true,(354507/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[90, 22, 74],⟨areaIndex (2,5,7),true,(354507/1000000)⟩⟩, .regular ⟨.polynomial 45,[91, 22, 73],⟨areaIndex (2,5,9),true,(188241/500000)⟩⟩,
   .regular ⟨.polynomial 46,[35, 84, 80],⟨areaIndex (3,4,9),true,(331427/1000000)⟩⟩, .regular ⟨.polynomial 47,[35, 85, 15],⟨areaIndex (3,5,9),true,(13111/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13111/31250)⟩, ⟨areaIndex (3,4,9),true,(331427/1000000)⟩, ⟨areaIndex (2,5,9),true,(188241/500000)⟩,
   ⟨areaIndex (2,5,7),true,(354507/1000000)⟩, ⟨areaIndex (2,3,8),true,(354507/1000000)⟩, ⟨areaIndex (2,3,6),true,(5911/20000)⟩,
   ⟨areaIndex (1,3,9),true,(70899/200000)⟩, ⟨areaIndex (1,2,4),true,(410369/1000000)⟩, ⟨areaIndex (1,2,3),true,(86019/250000)⟩,
   ⟨areaIndex (0,4,7),true,(3733/12500)⟩, ⟨areaIndex (0,3,9),true,(13799/31250)⟩, ⟨areaIndex (0,3,4),true,(41553/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 48 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (105741/100000)⟩ [128, 65] ⟨areaIndex (0,2,7),true,(327471/1000000)⟩, .support 49 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [2, 49] ⟨areaIndex (3,4,8),true,(140829/1000000)⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (1,2,5),true,(86019/250000)⟩⟩, .regular ⟨.polynomial 51,[94],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 52,[102],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[79, 109, 29, 137, 17, 119, 97],⟨areaIndex (2,6,9),true,(63727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,4, false⟩,[79, 109, 124, 138, 17, 119, 7],⟨areaIndex (3,4,6),true,(375883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[79, 107, 46, 6, 129, 105, 98],⟨areaIndex (4,5,7),true,(126241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,7,9, true⟩,[79, 48, 51, 135, 25, 100, 90],⟨areaIndex (6,7,9),true,(29167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[80, 106, 44, 135, 26, 101, 91],⟨areaIndex (7,8,9),true,(13293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,2,7, false⟩,[80, 106, 41, 137, 9, 13],⟨areaIndex (2,6,7),true,(115611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, true⟩,[81, 107, 42, 138, 77, 7],⟨areaIndex (3,5,6),false,(352539/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(352539/500000)⟩, ⟨areaIndex (2,6,7),true,(115611/1000000)⟩, ⟨areaIndex (7,8,9),true,(13293/125000)⟩,
   ⟨areaIndex (6,7,9),true,(29167/250000)⟩, ⟨areaIndex (4,5,7),true,(126241/1000000)⟩, ⟨areaIndex (3,4,6),true,(375883/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(63727/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(86019/250000)⟩, ⟨areaIndex (3,4,8),true,(140829/1000000)⟩, ⟨areaIndex (0,2,7),true,(327471/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,7), 6,5,9, false⟩,[81, 1, 36, 139, 74, 62, 28],⟨areaIndex (5,6,9),false,(531677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[81, 7, 131, 140, 142, 23],⟨areaIndex (0,3,6),true,(51731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[82, 8, 132, 141, 142, 27],⟨areaIndex (0,4,6),true,(198551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[83, 9, 133, 142, 87, 114],⟨areaIndex (2,3,6),false,(107277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[84, 10, 134, 143, 139, 20, 101],⟨areaIndex (3,6,8),true,(34909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,5, false⟩,[85, 11, 135, 144, 139, 115, 50],⟨areaIndex (4,5,6),true,(132073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[85, 16, 53, 141, 28, 31],⟨areaIndex (0,8,9),true,(36171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,9, false⟩,[86, 17, 54, 142, 137, 107, 37],⟨areaIndex (6,8,9),true,(160853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[86, 39, 140, 143, 35, 130, 126],⟨areaIndex (1,7,8),true,(114661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[87, 40, 141, 144, 151, 27, 126],⟨areaIndex (1,8,9),true,(176117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[88, 41, 142, 145, 46, 111, 103],⟨areaIndex (6,7,8),true,(1899/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[85, 99, 4, 143, 32, 15, 105],⟨areaIndex (4,7,8),true,(4107/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4107/31250)⟩, ⟨areaIndex (6,7,8),true,(1899/15625)⟩, ⟨areaIndex (1,8,9),true,(176117/500000)⟩,
   ⟨areaIndex (1,7,8),true,(114661/500000)⟩, ⟨areaIndex (6,8,9),true,(160853/1000000)⟩, ⟨areaIndex (0,8,9),true,(36171/250000)⟩,
   ⟨areaIndex (4,5,6),true,(132073/1000000)⟩, ⟨areaIndex (3,6,8),true,(34909/200000)⟩, ⟨areaIndex (2,3,6),false,(107277/200000)⟩,
   ⟨areaIndex (0,4,6),true,(198551/1000000)⟩, ⟨areaIndex (0,3,6),true,(51731/250000)⟩, ⟨areaIndex (5,6,9),false,(531677/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[85, 124, 134, 54, 84, 83],⟨areaIndex (1,4,7),false,(1139/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[86, 125, 135, 55, 133, 123, 116],⟨areaIndex (4,5,7),true,(127691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[86, 123, 133, 53, 159, 40, 148],⟨areaIndex (0,5,8),true,(2417/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, true⟩,[2, 3, 6, 134, 135, 133],⟨areaIndex (1,5,8),true,(70213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[83, 104, 6, 0, 70, 2, 110],⟨areaIndex (4,7,8),true,(35419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[25, 65, 32, 129, 34, 125],⟨areaIndex (2,6,7),true,(125053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[14, 119, 0, 130, 159, 16],⟨areaIndex (0,3,7),true,(39051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[15, 120, 1, 131, 157, 154, 150],⟨areaIndex (0,7,8),true,(125249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[16, 121, 2, 132, 28, 128],⟨areaIndex (2,5,7),false,(576359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[17, 122, 3, 133, 131, 124, 15],⟨areaIndex (4,5,7),true,(132023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[84, 110, 59, 128, 135, 34],⟨areaIndex (3,5,8),true,(15443/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[84, 117, 121, 72, 21, 20, 153],⟨areaIndex (0,6,7),true,(123043/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(123043/1000000)⟩, ⟨areaIndex (3,5,8),true,(15443/100000)⟩, ⟨areaIndex (4,5,7),true,(132023/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(576359/1000000)⟩, ⟨areaIndex (0,7,8),true,(125249/1000000)⟩, ⟨areaIndex (0,3,7),true,(39051/250000)⟩,
   ⟨areaIndex (2,6,7),true,(125053/1000000)⟩, ⟨areaIndex (4,7,8),true,(35419/250000)⟩, ⟨areaIndex (1,5,8),true,(70213/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2417/20000)⟩, ⟨areaIndex (4,5,7),true,(127691/1000000)⟩, ⟨areaIndex (1,4,7),false,(1139/1600)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[85, 118, 122, 73, 44, 43, 150],⟨areaIndex (1,2,7),true,(85407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[86, 119, 123, 74, 138, 135, 39],⟨areaIndex (2,5,7),true,(89169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[87, 120, 124, 75, 43, 78, 32],⟨areaIndex (2,6,7),true,(38899/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[88, 121, 125, 76, 4, 123, 115],⟨areaIndex (5,7,8),true,(101409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[28, 120, 23, 5, 150, 146, 144],⟨areaIndex (1,7,8),true,(12089/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,3,4, false⟩,[28, 21, 117, 121, 132, 34, 42],⟨areaIndex (3,4,8),true,(92093/500000)⟩⟩,
   .support 53 ⟨areaIndex (0,2,4), areaIndex (0,2,9), areaIndex (0,4,9), (1156/625)⟩ [170, 110] ⟨areaIndex (0,4,9),true,(502501/1000000)⟩, .support 54 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (20164/15625)⟩ [169, 111] ⟨areaIndex (0,8,9),true,(8433/50000)⟩,
   .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [46, 95] ⟨areaIndex (2,4,9),true,(1487/6250)⟩, .regular ⟨.polynomial 56,[9, 134],⟨areaIndex (0,2,3),true,(722893/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[133, 6],⟨areaIndex (2,3,5),true,(701259/1000000)⟩⟩, .regular ⟨.polynomial 0,[174, 165, 41],⟨areaIndex (0,2,9),true,(156727/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(156727/500000)⟩, ⟨areaIndex (2,3,5),true,(701259/1000000)⟩, ⟨areaIndex (0,2,3),true,(722893/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(1487/6250)⟩, ⟨areaIndex (0,8,9),true,(8433/50000)⟩, ⟨areaIndex (0,4,9),true,(502501/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(92093/500000)⟩, ⟨areaIndex (1,7,8),true,(12089/50000)⟩, ⟨areaIndex (5,7,8),true,(101409/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(38899/250000)⟩, ⟨areaIndex (2,5,7),true,(89169/250000)⟩, ⟨areaIndex (1,2,7),true,(85407/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[171, 83, 6],⟨areaIndex (0,3,4),true,(384707/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 66, 135],⟨areaIndex (0,3,9),true,(442177/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[85, 18, 21],⟨areaIndex (0,4,7),true,(187223/500000)⟩⟩, .regular ⟨.polynomial 61,[24, 7, 127],⟨areaIndex (0,5,9),true,(38251/100000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 162, 152],⟨areaIndex (1,2,3),true,(178407/500000)⟩⟩, .regular ⟨.polynomial 62,[160, 12, 24],⟨areaIndex (1,4,7),true,(59557/125000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 154, 16],⟨areaIndex (3,5,7),false,(114331/250000)⟩⟩, .regular ⟨.polynomial 63,[155, 16, 144],⟨areaIndex (2,3,6),true,(85399/250000)⟩⟩,
   .regular ⟨.polynomial 64,[150, 82, 16],⟨areaIndex (2,5,7),true,(90729/250000)⟩⟩, .regular ⟨.polynomial 65,[146, 143, 48],⟨areaIndex (3,6,9),true,(75667/250000)⟩⟩,
   .regular ⟨.polynomial 66,[145, 144, 48],⟨areaIndex (3,8,9),true,(36543/125000)⟩⟩, .regular ⟨.polynomial 67,[139, 19, 36],⟨areaIndex (5,6,7),true,(63189/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(63189/200000)⟩, ⟨areaIndex (3,8,9),true,(36543/125000)⟩, ⟨areaIndex (3,6,9),true,(75667/250000)⟩,
   ⟨areaIndex (2,5,7),true,(90729/250000)⟩, ⟨areaIndex (2,3,6),true,(85399/250000)⟩, ⟨areaIndex (3,5,7),false,(114331/250000)⟩,
   ⟨areaIndex (1,4,7),true,(59557/125000)⟩, ⟨areaIndex (1,2,3),true,(178407/500000)⟩, ⟨areaIndex (0,5,9),true,(38251/100000)⟩,
   ⟨areaIndex (0,4,7),true,(187223/500000)⟩, ⟨areaIndex (0,3,9),true,(442177/1000000)⟩, ⟨areaIndex (0,3,4),true,(384707/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 68,[14, 178, 187, 10, 128],⟨areaIndex (0,3,6),true,(2123/10000)⟩⟩, .regular ⟨.polynomial 4,[189, 179, 188, 18, 129],⟨areaIndex (0,4,6),true,(54507/250000)⟩⟩,
   .regular ⟨.polynomial 69,[76, 180, 189, 10, 130],⟨areaIndex (0,5,6),true,(63281/500000)⟩⟩, .regular ⟨.polynomial 70,[190, 162, 15, 7, 135],⟨areaIndex (2,6,9),true,(3323/25000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 153, 3, 164, 48],⟨areaIndex (0,3,7),true,(81073/500000)⟩⟩, .regular ⟨.polynomial 72,[193, 66, 16, 20, 129],⟨areaIndex (2,3,4),true,(445927/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[130, 61, 17, 21, 194],⟨areaIndex (3,4,9),false,(24689/40000)⟩⟩, .regular ⟨.polynomial 73,[195, 149, 16, 22, 131],⟨areaIndex (2,4,7),true,(106531/500000)⟩⟩,
   .regular ⟨.polynomial 74,[65, 28, 174, 162, 35],⟨areaIndex (1,5,8),true,(172521/1000000)⟩⟩, .regular ⟨.polynomial 75,[167, 69, 71, 160, 65],⟨areaIndex (4,5,9),true,(8383/50000)⟩⟩,
   .regular ⟨.polynomial 17,[180, 13, 176, 170, 15],⟨areaIndex (1,2,7),true,(214931/1000000)⟩⟩, .regular ⟨.polynomial 17,[181, 14, 177, 171, 117],⟨areaIndex (3,5,7),true,(41177/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(41177/200000)⟩, ⟨areaIndex (1,2,7),true,(214931/1000000)⟩, ⟨areaIndex (4,5,9),true,(8383/50000)⟩,
   ⟨areaIndex (1,5,8),true,(172521/1000000)⟩, ⟨areaIndex (2,4,7),true,(106531/500000)⟩, ⟨areaIndex (3,4,9),false,(24689/40000)⟩,
   ⟨areaIndex (2,3,4),true,(445927/1000000)⟩, ⟨areaIndex (0,3,7),true,(81073/500000)⟩, ⟨areaIndex (2,6,9),true,(3323/25000)⟩,
   ⟨areaIndex (0,5,6),true,(63281/500000)⟩, ⟨areaIndex (0,4,6),true,(54507/250000)⟩, ⟨areaIndex (0,3,6),true,(2123/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 76,[183, 24, 14, 208, 78, 199, 144],⟨areaIndex (1,6,9),true,(103681/1000000)⟩⟩, .regular ⟨.polynomial 22,[167, 23, 149, 27, 75, 196, 139],⟨areaIndex (2,8,9),true,(57541/250000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 173, 90, 21, 179, 174, 70],⟨areaIndex (1,7,9),true,(38173/200000)⟩⟩, .regular ⟨.polynomial 77,[198, 77, 16, 89, 25, 169, 71],⟨areaIndex (0,8,9),true,(184519/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[204, 17, 31, 199, 28, 34, 140],⟨areaIndex (2,3,8),true,(392127/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 37, 177, 50, 12, 171, 146],⟨areaIndex (3,5,8),true,(174399/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 196, 29, 14, 206, 20, 150],⟨areaIndex (4,6,9),true,(347633/1000000)⟩⟩, .regular ⟨.polynomial 79,[207, 69, 34, 47, 31, 50, 143],⟨areaIndex (2,7,8),true,(51317/250000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 162, 31, 172, 208, 166, 75],⟨areaIndex (0,7,9),true,(232383/1000000)⟩⟩, .regular ⟨.polynomial 31,[172, 173, 179, 167, 34, 163, 76],⟨areaIndex (5,7,9),true,(138437/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 158, 173, 8, 180, 23, 78],⟨areaIndex (4,8,9),true,(637/4000)⟩⟩, .regular ⟨.polynomial 81,[215, 201, 10],⟨areaIndex (0,1,9),true,(289681/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(289681/1000000)⟩, ⟨areaIndex (4,8,9),true,(637/4000)⟩, ⟨areaIndex (5,7,9),true,(138437/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(232383/1000000)⟩, ⟨areaIndex (2,7,8),true,(51317/250000)⟩, ⟨areaIndex (4,6,9),true,(347633/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(174399/1000000)⟩, ⟨areaIndex (2,3,8),true,(392127/1000000)⟩, ⟨areaIndex (0,8,9),true,(184519/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(38173/200000)⟩, ⟨areaIndex (2,8,9),true,(57541/250000)⟩, ⟨areaIndex (1,6,9),true,(103681/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 82,[156, 211, 28],⟨areaIndex (0,3,6),false,(436029/1000000)⟩⟩, .regular ⟨.polynomial 83,[212, 22, 181],⟨areaIndex (0,2,5),true,(156281/500000)⟩⟩,
   .regular ⟨.polynomial 35,[213, 204, 22],⟨areaIndex (0,2,9),true,(7973/25000)⟩⟩, .regular ⟨.polynomial 37,[22, 6, 173],⟨areaIndex (0,3,9),true,(487529/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[61, 12, 164],⟨areaIndex (0,5,9),true,(398369/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 199, 189],⟨areaIndex (1,2,3),true,(400931/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[200, 15, 176],⟨areaIndex (1,3,9),true,(75373/200000)⟩⟩, .regular ⟨.polynomial 85,[191, 23, 128],⟨areaIndex (2,3,4),true,(451489/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[186, 12, 52],⟨areaIndex (2,5,7),true,(399677/1000000)⟩⟩, .regular ⟨.polynomial 45,[187, 19, 169],⟨areaIndex (2,5,9),true,(104041/250000)⟩⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (1,2,5),true,(400931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,9, false⟩,[167, 39, 34, 222, 8, 194],⟨areaIndex (2,6,9),true,(16883/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(16883/125000)⟩, ⟨areaIndex (1,2,5),true,(400931/1000000)⟩, ⟨areaIndex (2,5,9),true,(104041/250000)⟩,
   ⟨areaIndex (2,5,7),true,(399677/1000000)⟩, ⟨areaIndex (2,3,4),true,(451489/1000000)⟩, ⟨areaIndex (1,3,9),true,(75373/200000)⟩,
   ⟨areaIndex (1,2,3),true,(400931/1000000)⟩, ⟨areaIndex (0,5,9),true,(398369/1000000)⟩, ⟨areaIndex (0,3,9),true,(487529/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(7973/25000)⟩, ⟨areaIndex (0,2,5),true,(156281/500000)⟩, ⟨areaIndex (0,3,6),false,(436029/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[168, 40, 35, 223, 162, 92],⟨areaIndex (3,5,6),false,(698637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,7,9, true⟩,[168, 137, 35, 224, 16, 189, 179],⟨areaIndex (6,7,9),true,(62999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[169, 195, 133, 224, 17, 190, 180],⟨areaIndex (7,8,9),true,(22321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[167, 3, 217, 226, 53, 11],⟨areaIndex (0,3,6),true,(55141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[168, 4, 218, 227, 14, 11],⟨areaIndex (0,5,6),true,(64773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[169, 5, 219, 228, 224, 24, 42],⟨areaIndex (3,6,8),true,(22979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,5, false⟩,[170, 6, 220, 229, 224, 200, 32],⟨areaIndex (4,5,6),true,(140497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,9, false⟩,[170, 61, 138, 226, 221, 45, 24],⟨areaIndex (6,8,9),true,(172363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[170, 26, 77, 227, 20, 13, 209],⟨areaIndex (1,8,9),true,(91741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[171, 27, 78, 228, 69, 194, 45],⟨areaIndex (6,7,8),true,(134699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[167, 206, 216, 35, 219, 14],⟨areaIndex (3,4,7),true,(2319/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[163, 24, 2, 214, 240, 229, 18],⟨areaIndex (0,5,8),true,(63207/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63207/500000)⟩, ⟨areaIndex (3,4,7),true,(2319/15625)⟩, ⟨areaIndex (6,7,8),true,(134699/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(91741/250000)⟩, ⟨areaIndex (6,8,9),true,(172363/1000000)⟩, ⟨areaIndex (4,5,6),true,(140497/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(22979/125000)⟩, ⟨areaIndex (0,5,6),true,(64773/500000)⟩, ⟨areaIndex (0,3,6),true,(55141/250000)⟩,
   ⟨areaIndex (7,8,9),true,(22321/200000)⟩, ⟨areaIndex (6,7,9),true,(62999/500000)⟩, ⟨areaIndex (3,5,6),false,(698637/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[163, 184, 3, 39, 221, 199, 109],⟨areaIndex (3,4,8),true,(94969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[164, 185, 4, 40, 55, 75, 191],⟨areaIndex (4,7,8),true,(29493/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[106, 38, 17, 210, 20, 15],⟨areaIndex (1,2,7),true,(217783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[107, 39, 18, 211, 55, 207],⟨areaIndex (2,6,7),true,(80031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[108, 40, 19, 212, 108],⟨areaIndex (3,5,7),false,(414323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[97, 202, 1, 213, 67, 13],⟨areaIndex (0,3,7),true,(163579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[98, 203, 2, 214, 37, 12],⟨areaIndex (3,7,8),true,(99861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[99, 204, 3, 215, 213, 206, 12],⟨areaIndex (4,5,7),true,(33371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[49, 198, 202, 9, 16, 54, 234],⟨areaIndex (0,6,7),true,(131059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[50, 199, 203, 10, 61, 157, 21],⟨areaIndex (2,6,7),true,(34137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[51, 200, 204, 11, 40, 202, 194],⟨areaIndex (5,7,8),true,(6579/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[22, 199, 17, 41, 229, 225, 223],⟨areaIndex (1,7,8),true,(12557/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12557/50000)⟩, ⟨areaIndex (5,7,8),true,(6579/62500)⟩, ⟨areaIndex (2,6,7),true,(34137/200000)⟩,
   ⟨areaIndex (0,6,7),true,(131059/1000000)⟩, ⟨areaIndex (4,5,7),true,(33371/250000)⟩, ⟨areaIndex (3,7,8),true,(99861/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(163579/1000000)⟩, ⟨areaIndex (3,5,7),false,(414323/1000000)⟩, ⟨areaIndex (2,6,7),true,(80031/500000)⟩,
   ⟨areaIndex (1,2,7),true,(217783/1000000)⟩, ⟨areaIndex (4,7,8),true,(29493/200000)⟩, ⟨areaIndex (3,4,8),true,(94969/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [26, 171] ⟨areaIndex (2,4,9),true,(131499/500000)⟩, .regular ⟨.polynomial 56,[4, 210],⟨areaIndex (0,2,3),true,(730909/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 3],⟨areaIndex (2,3,5),true,(28479/40000)⟩⟩, .regular ⟨.polynomial 86,[255, 6, 227],⟨areaIndex (0,1,7),true,(317059/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[251, 23, 220],⟨areaIndex (0,2,5),true,(157773/500000)⟩⟩, .regular ⟨.polynomial 0,[252, 243, 29],⟨areaIndex (0,2,9),true,(40133/125000)⟩⟩,
   .regular ⟨.polynomial 58,[249, 161, 17],⟨areaIndex (0,3,4),true,(390459/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 46, 213],⟨areaIndex (0,3,9),true,(244481/500000)⟩⟩,
   .regular ⟨.polynomial 60,[163, 96, 18],⟨areaIndex (0,4,7),true,(76047/200000)⟩⟩, .regular ⟨.polynomial 61,[21, 53, 205],⟨areaIndex (0,5,9),true,(403933/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 240, 230],⟨areaIndex (1,2,3),true,(403783/1000000)⟩⟩, .regular ⟨.polynomial 62,[238, 11, 21],⟨areaIndex (1,4,7),true,(98321/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(98321/200000)⟩, ⟨areaIndex (1,2,3),true,(403783/1000000)⟩, ⟨areaIndex (0,5,9),true,(403933/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(76047/200000)⟩, ⟨areaIndex (0,3,9),true,(244481/500000)⟩, ⟨areaIndex (0,3,4),true,(390459/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(40133/125000)⟩, ⟨areaIndex (0,2,5),true,(157773/500000)⟩, ⟨areaIndex (0,1,7),true,(317059/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(28479/40000)⟩, ⟨areaIndex (0,2,3),true,(730909/1000000)⟩, ⟨areaIndex (2,4,9),true,(131499/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 88,[232, 64, 25],⟨areaIndex (2,3,4),true,(227239/500000)⟩⟩, .regular ⟨.polynomial 63,[233, 15, 222],⟨areaIndex (2,3,6),true,(71337/200000)⟩⟩,
   .regular ⟨.polynomial 89,[234, 54, 19],⟨areaIndex (2,3,8),true,(398129/1000000)⟩⟩, .regular ⟨.polynomial 64,[229, 55, 16],⟨areaIndex (2,5,7),true,(100883/250000)⟩⟩,
   .regular ⟨.polynomial 90,[29, 222, 218],⟨areaIndex (3,4,9),true,(20901/62500)⟩⟩, .regular ⟨.polynomial 65,[226, 223, 39],⟨areaIndex (3,6,9),true,(155999/500000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 224, 39],⟨areaIndex (3,8,9),true,(152233/500000)⟩⟩, .regular ⟨.polynomial 67,[219, 20, 33],⟨areaIndex (5,6,7),true,(332963/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[220, 216, 36],⟨areaIndex (5,6,9),true,(358363/1000000)⟩⟩, .regular ⟨.polynomial 92,[269, 13, 15, 14, 213],⟨areaIndex (0,4,9),true,(533757/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 260, 269, 14, 210],⟨areaIndex (0,3,6),true,(111143/500000)⟩⟩, .regular ⟨.polynomial 4,[271, 261, 270, 1, 211],⟨areaIndex (0,4,6),true,(223723/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(223723/1000000)⟩, ⟨areaIndex (0,3,6),true,(111143/500000)⟩, ⟨areaIndex (0,4,9),true,(533757/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(358363/1000000)⟩, ⟨areaIndex (5,6,7),true,(332963/1000000)⟩, ⟨areaIndex (3,8,9),true,(152233/500000)⟩,
   ⟨areaIndex (3,6,9),true,(155999/500000)⟩, ⟨areaIndex (3,4,9),true,(20901/62500)⟩, ⟨areaIndex (2,5,7),true,(100883/250000)⟩,
   ⟨areaIndex (2,3,8),true,(398129/1000000)⟩, ⟨areaIndex (2,3,6),true,(71337/200000)⟩, ⟨areaIndex (2,3,4),true,(227239/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 69,[19, 262, 271, 14, 212],⟨areaIndex (0,5,6),true,(4097/31250)⟩⟩, .regular ⟨.polynomial 71,[23, 234, 2, 245, 129],⟨areaIndex (0,3,7),true,(165267/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[259, 246, 256, 13, 207],⟨areaIndex (3,4,7),true,(29767/200000)⟩⟩, .regular ⟨.polynomial 93,[247, 45, 12, 236, 131],⟨areaIndex (3,7,8),true,(50451/500000)⟩⟩,
   .regular ⟨.polynomial 72,[276, 11, 21, 27, 212],⟨areaIndex (2,3,4),true,(232141/500000)⟩⟩, .regular ⟨.polynomial 72,[213, 144, 22, 28, 277],⟨areaIndex (3,4,9),false,(601143/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[278, 232, 21, 29, 214],⟨areaIndex (2,4,7),true,(57049/250000)⟩⟩, .regular ⟨.polynomial 74,[56, 32, 257, 245, 118],⟨areaIndex (1,5,8),true,(92603/500000)⟩⟩,
   .regular ⟨.polynomial 94,[279, 14, 270, 18, 67],⟨areaIndex (2,6,9),true,(71311/500000)⟩⟩, .regular ⟨.polynomial 17,[263, 17, 259, 253, 40],⟨areaIndex (1,2,7),true,(123177/500000)⟩⟩,
   .regular ⟨.polynomial 17,[264, 18, 260, 254, 200],⟨areaIndex (3,5,7),true,(213797/1000000)⟩⟩, .regular ⟨.polynomial 76,[266, 29, 17, 291, 64, 282, 227],⟨areaIndex (1,6,9),true,(2697/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(2697/25000)⟩, ⟨areaIndex (3,5,7),true,(213797/1000000)⟩, ⟨areaIndex (1,2,7),true,(123177/500000)⟩,
   ⟨areaIndex (2,6,9),true,(71311/500000)⟩, ⟨areaIndex (1,5,8),true,(92603/500000)⟩, ⟨areaIndex (2,4,7),true,(57049/250000)⟩,
   ⟨areaIndex (3,4,9),false,(601143/1000000)⟩, ⟨areaIndex (2,3,4),true,(232141/500000)⟩, ⟨areaIndex (3,7,8),true,(50451/500000)⟩,
   ⟨areaIndex (3,4,7),true,(29767/200000)⟩, ⟨areaIndex (0,3,7),true,(165267/1000000)⟩, ⟨areaIndex (0,5,6),true,(4097/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[250, 28, 232, 34, 62, 279, 222],⟨areaIndex (2,8,9),true,(244271/1000000)⟩⟩, .regular ⟨.polynomial 95,[153, 221, 63, 30, 256, 279, 285],⟨areaIndex (3,5,9),false,(347879/500000)⟩⟩,
   .regular ⟨.polynomial 26,[264, 257, 76, 27, 263, 258, 154],⟨areaIndex (1,7,9),true,(203949/1000000)⟩⟩, .regular ⟨.polynomial 77,[282, 65, 20, 34, 31, 253, 155],⟨areaIndex (0,8,9),true,(198731/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 41, 260, 52, 14, 254, 229],⟨areaIndex (3,5,8),true,(22771/125000)⟩⟩, .regular ⟨.polynomial 96,[27, 79, 250, 67, 261, 20, 3],⟨areaIndex (2,6,7),true,(174499/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[290, 63, 41, 130, 36, 52, 226],⟨areaIndex (2,7,8),true,(218761/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 245, 36, 255, 291, 249, 158],⟨areaIndex (0,7,9),true,(234159/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[255, 256, 262, 250, 41, 246, 159],⟨areaIndex (5,7,9),true,(139819/1000000)⟩⟩, .regular ⟨.polynomial 80,[16, 241, 256, 8, 263, 26, 161],⟨areaIndex (4,8,9),true,(41577/250000)⟩⟩,
   .regular ⟨.polynomial 81,[298, 284, 10],⟨areaIndex (0,1,9),true,(7347/25000)⟩⟩, .regular ⟨.polynomial 83,[294, 22, 263],⟨areaIndex (0,2,5),true,(19819/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(19819/62500)⟩, ⟨areaIndex (0,1,9),true,(7347/25000)⟩, ⟨areaIndex (4,8,9),true,(41577/250000)⟩,
   ⟨areaIndex (5,7,9),true,(139819/1000000)⟩, ⟨areaIndex (0,7,9),true,(234159/1000000)⟩, ⟨areaIndex (2,7,8),true,(218761/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(174499/1000000)⟩, ⟨areaIndex (3,5,8),true,(22771/125000)⟩, ⟨areaIndex (0,8,9),true,(198731/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(203949/1000000)⟩, ⟨areaIndex (3,5,9),false,(347879/500000)⟩, ⟨areaIndex (2,8,9),true,(244271/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[295, 286, 15],⟨areaIndex (0,2,9),true,(164311/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 5, 255],⟨areaIndex (0,3,9),true,(246213/500000)⟩⟩,
   .regular ⟨.polynomial 84,[62, 10, 246],⟨areaIndex (0,5,9),true,(83629/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 281, 271],⟨areaIndex (1,2,3),true,(216177/500000)⟩⟩,
   .regular ⟨.polynomial 41,[282, 13, 258],⟨areaIndex (1,3,9),true,(389949/1000000)⟩⟩, .regular ⟨.polynomial 85,[273, 22, 26],⟨areaIndex (2,3,4),true,(470031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[274, 12, 263],⟨areaIndex (2,3,6),true,(360499/1000000)⟩⟩, .regular ⟨.polynomial 43,[275, 12, 27],⟨areaIndex (2,3,8),true,(412663/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[270, 13, 57],⟨areaIndex (2,5,7),true,(16681/40000)⟩⟩, .regular ⟨.polynomial 45,[271, 20, 253],⟨areaIndex (2,5,9),true,(430271/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 264, 260],⟨areaIndex (3,4,9),true,(66967/200000)⟩⟩, .regular ⟨.polynomial 97,[31, 265, 80],⟨areaIndex (3,8,9),true,(305507/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(305507/1000000)⟩, ⟨areaIndex (3,4,9),true,(66967/200000)⟩, ⟨areaIndex (2,5,9),true,(430271/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(16681/40000)⟩, ⟨areaIndex (2,3,8),true,(412663/1000000)⟩, ⟨areaIndex (2,3,6),true,(360499/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(470031/1000000)⟩, ⟨areaIndex (1,3,9),true,(389949/1000000)⟩, ⟨areaIndex (1,2,3),true,(216177/500000)⟩,
   ⟨areaIndex (0,5,9),true,(83629/200000)⟩, ⟨areaIndex (0,3,9),true,(246213/500000)⟩, ⟨areaIndex (0,2,9),true,(164311/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[8],⟨areaIndex (1,2,5),true,(216177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,3, false⟩,[253, 6, 38, 308, 253],⟨areaIndex (0,3,6),false,(208563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,9, false⟩,[254, 7, 39, 309, 13, 281],⟨areaIndex (2,6,9),true,(73003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[255, 8, 40, 310, 249, 179],⟨areaIndex (3,5,6),false,(173117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,7,9, true⟩,[255, 224, 40, 311, 20, 276, 266],⟨areaIndex (6,7,9),true,(126419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[256, 282, 220, 311, 21, 277, 267],⟨areaIndex (7,8,9),true,(55921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[255, 24, 69, 313, 308, 284, 70],⟨areaIndex (4,5,6),true,(142263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,5,7, false⟩,[256, 25, 70, 314, 250, 154],⟨areaIndex (5,6,7),false,(58907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[256, 5, 306, 315, 66, 18],⟨areaIndex (0,3,6),true,(222917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[257, 6, 307, 316, 21, 18],⟨areaIndex (0,5,6),true,(66989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[258, 7, 308, 317, 313, 14, 10],⟨areaIndex (3,6,8),true,(47493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[257, 30, 83, 314, 24, 18, 296],⟨areaIndex (1,8,9),true,(186559/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(186559/500000)⟩, ⟨areaIndex (3,6,8),true,(47493/250000)⟩, ⟨areaIndex (0,5,6),true,(66989/500000)⟩,
   ⟨areaIndex (0,3,6),true,(222917/1000000)⟩, ⟨areaIndex (5,6,7),false,(58907/125000)⟩, ⟨areaIndex (4,5,6),true,(142263/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(55921/500000)⟩, ⟨areaIndex (6,7,9),true,(126419/1000000)⟩, ⟨areaIndex (3,5,6),false,(173117/250000)⟩,
   ⟨areaIndex (2,6,9),true,(73003/500000)⟩, ⟨areaIndex (0,3,6),false,(208563/500000)⟩, ⟨areaIndex (1,2,5),true,(216177/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[258, 31, 84, 315, 75, 281, 52],⟨areaIndex (6,7,8),true,(139959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[259, 32, 85, 316, 311, 55, 52],⟨areaIndex (6,8,9),true,(88533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[255, 294, 304, 40, 307, 20],⟨areaIndex (3,4,7),true,(18877/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[251, 29, 3, 302, 328, 317, 24],⟨areaIndex (0,5,8),true,(64289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[251, 272, 4, 44, 309, 287, 17],⟨areaIndex (3,4,8),true,(193921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[252, 273, 5, 45, 65, 81, 279],⟨areaIndex (4,7,8),true,(29971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[194, 43, 21, 298, 23, 294],⟨areaIndex (2,6,7),true,(175287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[195, 44, 22, 299, 195],⟨areaIndex (3,5,7),false,(15879/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[184, 289, 1, 300, 78, 11],⟨areaIndex (0,3,7),true,(165377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[185, 290, 2, 301, 25, 10],⟨areaIndex (3,7,8),true,(52243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[186, 291, 3, 302, 300, 293, 15],⟨areaIndex (4,5,7),true,(13379/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[53, 285, 289, 8, 14, 59, 321],⟨areaIndex (0,6,7),true,(66661/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(66661/500000)⟩, ⟨areaIndex (4,5,7),true,(13379/100000)⟩, ⟨areaIndex (3,7,8),true,(52243/500000)⟩,
   ⟨areaIndex (0,3,7),true,(165377/1000000)⟩, ⟨areaIndex (3,5,7),false,(15879/40000)⟩, ⟨areaIndex (2,6,7),true,(175287/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29971/200000)⟩, ⟨areaIndex (3,4,8),true,(193921/1000000)⟩, ⟨areaIndex (0,5,8),true,(64289/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18877/125000)⟩, ⟨areaIndex (6,8,9),true,(88533/500000)⟩, ⟨areaIndex (6,7,8),true,(139959/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[54, 286, 290, 9, 29, 244, 21],⟨areaIndex (2,6,7),true,(182119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 287, 291, 10, 44, 289, 281],⟨areaIndex (5,7,8),true,(53397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[22, 286, 15, 45, 316, 312, 310],⟨areaIndex (1,7,8),true,(128939/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,0,1, false⟩,[19, 14, 1, 287, 340, 339, 83],⟨areaIndex (0,1,8),true,(2144/15625)⟩⟩,
   .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [30, 259] ⟨areaIndex (2,4,9),true,(271913/1000000)⟩, .regular ⟨.polynomial 56,[5, 298],⟨areaIndex (0,2,3),true,(183293/250000)⟩⟩,
   .regular ⟨.polynomial 86,[342, 6, 314],⟨areaIndex (0,1,7),true,(159661/500000)⟩⟩, .regular ⟨.polynomial 87,[338, 21, 307],⟨areaIndex (0,2,5),true,(159989/500000)⟩⟩,
   .regular ⟨.polynomial 0,[339, 330, 29],⟨areaIndex (0,2,9),true,(166003/500000)⟩⟩, .regular ⟨.polynomial 58,[336, 248, 16],⟨areaIndex (0,3,4),true,(197221/500000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 50, 300],⟨areaIndex (0,3,9),true,(61567/125000)⟩⟩, .regular ⟨.polynomial 60,[250, 183, 17],⟨areaIndex (0,4,7),true,(3061/8000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3061/8000)⟩, ⟨areaIndex (0,3,9),true,(61567/125000)⟩, ⟨areaIndex (0,3,4),true,(197221/500000)⟩,
   ⟨areaIndex (0,2,9),true,(166003/500000)⟩, ⟨areaIndex (0,2,5),true,(159989/500000)⟩, ⟨areaIndex (0,1,7),true,(159661/500000)⟩,
   ⟨areaIndex (0,2,3),true,(183293/250000)⟩, ⟨areaIndex (2,4,9),true,(271913/1000000)⟩, ⟨areaIndex (0,1,8),true,(2144/15625)⟩,
   ⟨areaIndex (1,7,8),true,(128939/500000)⟩, ⟨areaIndex (5,7,8),true,(53397/500000)⟩, ⟨areaIndex (2,6,7),true,(182119/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[20, 56, 292],⟨areaIndex (0,5,9),true,(420309/1000000)⟩⟩, .regular ⟨.polynomial 62,[324, 10, 19],⟨areaIndex (1,4,7),true,(500733/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[318, 67, 23],⟨areaIndex (2,3,4),true,(118053/250000)⟩⟩, .regular ⟨.polynomial 3,[319, 42, 64],⟨areaIndex (2,3,5),true,(361911/500000)⟩⟩,
   .regular ⟨.polynomial 63,[320, 15, 309],⟨areaIndex (2,3,6),true,(368119/1000000)⟩⟩, .regular ⟨.polynomial 89,[321, 58, 19],⟨areaIndex (2,3,8),true,(416247/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[316, 59, 16],⟨areaIndex (2,5,7),true,(83711/200000)⟩⟩, .regular ⟨.polynomial 90,[28, 309, 305],⟨areaIndex (3,4,9),true,(42127/125000)⟩⟩,
   .regular ⟨.polynomial 65,[313, 310, 39],⟨areaIndex (3,6,9),true,(312419/1000000)⟩⟩, .regular ⟨.polynomial 66,[23, 311, 39],⟨areaIndex (3,8,9),true,(19333/62500)⟩⟩,
   .regular ⟨.polynomial 67,[306, 20, 33],⟨areaIndex (5,6,7),true,(339753/1000000)⟩⟩, .regular ⟨.polynomial 91,[307, 303, 33],⟨areaIndex (5,6,9),true,(181533/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(181533/500000)⟩, ⟨areaIndex (5,6,7),true,(339753/1000000)⟩, ⟨areaIndex (3,8,9),true,(19333/62500)⟩,
   ⟨areaIndex (3,6,9),true,(312419/1000000)⟩, ⟨areaIndex (3,4,9),true,(42127/125000)⟩, ⟨areaIndex (2,5,7),true,(83711/200000)⟩,
   ⟨areaIndex (2,3,8),true,(416247/1000000)⟩, ⟨areaIndex (2,3,6),true,(368119/1000000)⟩, ⟨areaIndex (2,3,5),true,(361911/500000)⟩,
   ⟨areaIndex (2,3,4),true,(118053/250000)⟩, ⟨areaIndex (1,4,7),true,(500733/1000000)⟩, ⟨areaIndex (0,5,9),true,(420309/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 92,[356, 13, 15, 14, 300],⟨areaIndex (0,4,9),true,(67879/125000)⟩⟩, .regular ⟨.polynomial 68,[19, 347, 356, 14, 297],⟨areaIndex (0,3,6),true,(4467/20000)⟩⟩,
   .regular ⟨.polynomial 4,[358, 348, 357, 1, 298],⟨areaIndex (0,4,6),true,(225413/1000000)⟩⟩, .regular ⟨.polynomial 69,[19, 349, 358, 14, 299],⟨areaIndex (0,5,6),true,(8431/62500)⟩⟩,
   .regular ⟨.polynomial 71,[22, 321, 2, 332, 216],⟨areaIndex (0,3,7),true,(41461/250000)⟩⟩, .regular ⟨.polynomial 10,[346, 333, 343, 14, 294],⟨areaIndex (3,4,7),true,(151321/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[334, 43, 12, 323, 218],⟨areaIndex (3,7,8),true,(26277/250000)⟩⟩, .regular ⟨.polynomial 72,[363, 11, 21, 26, 299],⟨areaIndex (2,3,4),true,(236557/500000)⟩⟩,
   .regular ⟨.polynomial 72,[300, 231, 22, 27, 364],⟨areaIndex (3,4,9),false,(594567/1000000)⟩⟩, .regular ⟨.polynomial 73,[365, 319, 21, 28, 301],⟨areaIndex (2,4,7),true,(233799/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[57, 32, 344, 332, 205],⟨areaIndex (1,5,8),true,(192093/1000000)⟩⟩, .regular ⟨.polynomial 94,[366, 14, 357, 18, 57],⟨areaIndex (2,6,9),true,(9483/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(9483/62500)⟩, ⟨areaIndex (1,5,8),true,(192093/1000000)⟩, ⟨areaIndex (2,4,7),true,(233799/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(594567/1000000)⟩, ⟨areaIndex (2,3,4),true,(236557/500000)⟩, ⟨areaIndex (3,7,8),true,(26277/250000)⟩,
   ⟨areaIndex (3,4,7),true,(151321/1000000)⟩, ⟨areaIndex (0,3,7),true,(41461/250000)⟩, ⟨areaIndex (0,5,6),true,(8431/62500)⟩,
   ⟨areaIndex (0,4,6),true,(225413/1000000)⟩, ⟨areaIndex (0,3,6),true,(4467/20000)⟩, ⟨areaIndex (0,4,9),true,(67879/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[350, 17, 346, 340, 40],⟨areaIndex (1,2,7),true,(1629/6250)⟩⟩, .regular ⟨.polynomial 17,[351, 18, 347, 341, 287],⟨areaIndex (3,5,7),true,(216723/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[353, 29, 17, 378, 69, 369, 314],⟨areaIndex (1,6,9),true,(110491/1000000)⟩⟩, .regular ⟨.polynomial 22,[337, 28, 319, 33, 65, 366, 309],⟨areaIndex (2,8,9),true,(247249/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[240, 308, 66, 30, 343, 366, 372],⟨areaIndex (3,5,9),false,(85669/125000)⟩⟩, .regular ⟨.polynomial 26,[351, 344, 80, 73, 350, 345, 241],⟨areaIndex (1,7,9),true,(208969/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[19, 345, 81, 25, 18, 346, 242],⟨areaIndex (6,7,9),true,(128811/1000000)⟩⟩, .regular ⟨.polynomial 77,[370, 69, 21, 35, 32, 341, 243],⟨areaIndex (0,8,9),true,(203747/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[376, 22, 39, 371, 35, 51, 312],⟨areaIndex (2,3,8),true,(1319/3125)⟩⟩, .regular ⟨.polynomial 99,[362, 325, 25, 10, 76, 333, 305],⟨areaIndex (3,5,8),true,(23161/125000)⟩⟩,
   .regular ⟨.polynomial 96,[29, 85, 339, 72, 350, 22, 5],⟨areaIndex (2,6,7),true,(182753/1000000)⟩⟩, .regular ⟨.polynomial 79,[379, 65, 42, 219, 38, 53, 315],⟨areaIndex (2,7,8),true,(55969/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(55969/250000)⟩, ⟨areaIndex (2,6,7),true,(182753/1000000)⟩, ⟨areaIndex (3,5,8),true,(23161/125000)⟩,
   ⟨areaIndex (2,3,8),true,(1319/3125)⟩, ⟨areaIndex (0,8,9),true,(203747/1000000)⟩, ⟨areaIndex (6,7,9),true,(128811/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(208969/1000000)⟩, ⟨areaIndex (3,5,9),false,(85669/125000)⟩, ⟨areaIndex (2,8,9),true,(247249/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(110491/1000000)⟩, ⟨areaIndex (3,5,7),true,(216723/1000000)⟩, ⟨areaIndex (1,2,7),true,(1629/6250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[42, 334, 38, 344, 380, 338, 247],⟨areaIndex (0,7,9),true,(46993/200000)⟩⟩, .regular ⟨.polynomial 31,[344, 345, 351, 339, 33, 335, 248],⟨areaIndex (5,7,9),true,(141347/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 330, 345, 10, 352, 28, 250],⟨areaIndex (4,8,9),true,(84507/500000)⟩⟩, .regular ⟨.polynomial 81,[387, 373, 12],⟨areaIndex (0,1,9),true,(296491/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[383, 24, 352],⟨areaIndex (0,2,5),true,(5014/15625)⟩⟩, .regular ⟨.polynomial 35,[384, 375, 17],⟨areaIndex (0,2,9),true,(5277/15625)⟩⟩,
   .regular ⟨.polynomial 37,[25, 5, 344],⟨areaIndex (0,3,9),true,(493809/1000000)⟩⟩, .regular ⟨.polynomial 84,[63, 11, 335],⟨areaIndex (0,5,9),true,(17013/40000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 370, 360],⟨areaIndex (1,2,3),true,(5583/12500)⟩⟩, .regular ⟨.polynomial 41,[371, 15, 347],⟨areaIndex (1,3,9),true,(394969/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[362, 24, 28],⟨areaIndex (2,3,4),true,(11953/25000)⟩⟩, .regular ⟨.polynomial 42,[363, 12, 352],⟨areaIndex (2,3,6),true,(368753/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(368753/1000000)⟩, ⟨areaIndex (2,3,4),true,(11953/25000)⟩, ⟨areaIndex (1,3,9),true,(394969/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(5583/12500)⟩, ⟨areaIndex (0,5,9),true,(17013/40000)⟩, ⟨areaIndex (0,3,9),true,(493809/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(5277/15625)⟩, ⟨areaIndex (0,2,5),true,(5014/15625)⟩, ⟨areaIndex (0,1,9),true,(296491/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(84507/500000)⟩, ⟨areaIndex (5,7,9),true,(141347/1000000)⟩, ⟨areaIndex (0,7,9),true,(46993/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[358, 12, 58],⟨areaIndex (2,5,7),true,(42367/100000)⟩⟩, .regular ⟨.polynomial 45,[359, 21, 341],⟨areaIndex (2,5,9),true,(433249/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 352, 348],⟨areaIndex (3,4,9),true,(337321/1000000)⟩⟩, .regular ⟨.polynomial 100,[356, 353, 20],⟨areaIndex (3,6,9),true,(314811/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[33, 354, 82],⟨areaIndex (3,8,9),true,(6199/20000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (1,2,5),true,(5583/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,3, false⟩,[342, 6, 40, 397, 342],⟨areaIndex (0,3,6),false,(51109/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,9, false⟩,[343, 7, 41, 398, 13, 370],⟨areaIndex (2,6,9),true,(152979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[344, 8, 42, 399, 338, 268],⟨areaIndex (3,5,6),false,(344887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[344, 370, 308, 399, 20, 365, 355],⟨areaIndex (7,8,9),true,(2239/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[343, 23, 70, 401, 396, 372, 71],⟨areaIndex (4,5,6),true,(2861/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,5,7, false⟩,[344, 24, 71, 402, 338, 242],⟨areaIndex (5,6,7),false,(470723/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,6,7),false,(470723/1000000)⟩, ⟨areaIndex (4,5,6),true,(2861/20000)⟩, ⟨areaIndex (7,8,9),true,(2239/20000)⟩,
   ⟨areaIndex (3,5,6),false,(344887/500000)⟩, ⟨areaIndex (2,6,9),true,(152979/1000000)⟩, ⟨areaIndex (0,3,6),false,(51109/125000)⟩,
   ⟨areaIndex (1,2,5),true,(5583/12500)⟩, ⟨areaIndex (3,8,9),true,(6199/20000)⟩, ⟨areaIndex (3,6,9),true,(314811/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(337321/1000000)⟩, ⟨areaIndex (2,5,9),true,(433249/1000000)⟩, ⟨areaIndex (2,5,7),true,(42367/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[344, 4, 394, 403, 66, 17],⟨areaIndex (0,3,6),true,(111791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[345, 5, 395, 404, 20, 17],⟨areaIndex (0,5,6),true,(135977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[346, 6, 396, 405, 401, 29, 9],⟨areaIndex (3,6,8),true,(96249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[345, 29, 83, 402, 23, 17, 384],⟨areaIndex (1,8,9),true,(37617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[346, 30, 84, 403, 76, 369, 53],⟨areaIndex (6,7,8),true,(35459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[347, 31, 85, 404, 399, 13, 53],⟨areaIndex (6,8,9),true,(17911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[343, 382, 392, 41, 74, 408, 405],⟨areaIndex (0,7,8),true,(15659/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[344, 383, 393, 42, 396, 20],⟨areaIndex (3,4,7),true,(3043/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[340, 29, 4, 391, 417, 406, 24],⟨areaIndex (0,5,8),true,(32341/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[340, 361, 5, 46, 398, 376, 18],⟨areaIndex (3,4,8),true,(196257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[341, 362, 6, 47, 68, 83, 368],⟨areaIndex (4,7,8),true,(151041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[283, 45, 22, 387, 283],⟨areaIndex (3,5,7),false,(39033/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(39033/100000)⟩, ⟨areaIndex (4,7,8),true,(151041/1000000)⟩, ⟨areaIndex (3,4,8),true,(196257/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(32341/250000)⟩, ⟨areaIndex (3,4,7),true,(3043/20000)⟩, ⟨areaIndex (0,7,8),true,(15659/125000)⟩,
   ⟨areaIndex (6,8,9),true,(17911/100000)⟩, ⟨areaIndex (6,7,8),true,(35459/250000)⟩, ⟨areaIndex (1,8,9),true,(37617/100000)⟩,
   ⟨areaIndex (3,6,8),true,(96249/500000)⟩, ⟨areaIndex (0,5,6),true,(135977/1000000)⟩, ⟨areaIndex (0,3,6),true,(111791/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[272, 377, 37, 388, 78, 11],⟨areaIndex (0,3,7),true,(41471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[273, 378, 38, 389, 40, 10],⟨areaIndex (3,7,8),true,(106557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[274, 379, 39, 390, 388, 381, 15],⟨areaIndex (4,5,7),true,(133927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[54, 373, 377, 7, 14, 60, 409],⟨areaIndex (0,6,7),true,(16767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[55, 374, 378, 8, 28, 332, 20],⟨areaIndex (2,6,7),true,(188601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[56, 375, 379, 9, 43, 377, 369],⟨areaIndex (5,7,8),true,(21487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[21, 374, 15, 44, 404, 400, 398],⟨areaIndex (1,7,8),true,(260723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,5, false⟩,[50, 41, 381, 53, 361, 357],⟨areaIndex (0,5,7),false,(107671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,0,1, false⟩,[20, 15, 2, 376, 429, 428, 85],⟨areaIndex (0,1,8),true,(68857/500000)⟩⟩, .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [31, 348] ⟨areaIndex (2,4,9),true,(54759/200000)⟩,
   .regular ⟨.polynomial 56,[6, 387],⟨areaIndex (0,2,3),true,(366993/500000)⟩⟩, .regular ⟨.polynomial 86,[431, 7, 403],⟨areaIndex (0,1,7),true,(40017/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(40017/125000)⟩, ⟨areaIndex (0,2,3),true,(366993/500000)⟩, ⟨areaIndex (2,4,9),true,(54759/200000)⟩,
   ⟨areaIndex (0,1,8),true,(68857/500000)⟩, ⟨areaIndex (0,5,7),false,(107671/200000)⟩, ⟨areaIndex (1,7,8),true,(260723/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(21487/200000)⟩, ⟨areaIndex (2,6,7),true,(188601/1000000)⟩, ⟨areaIndex (0,6,7),true,(16767/125000)⟩,
   ⟨areaIndex (4,5,7),true,(133927/1000000)⟩, ⟨areaIndex (3,7,8),true,(106557/1000000)⟩, ⟨areaIndex (0,3,7),true,(41471/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 87,[427, 22, 396],⟨areaIndex (0,2,5),true,(321977/1000000)⟩⟩, .regular ⟨.polynomial 0,[428, 419, 29],⟨areaIndex (0,2,9),true,(338979/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[425, 337, 16],⟨areaIndex (0,3,4),true,(198389/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 50, 389],⟨areaIndex (0,3,9),true,(493849/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[339, 21, 17],⟨areaIndex (0,4,7),true,(191917/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 57, 381],⟨areaIndex (0,5,9),true,(426111/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[413, 11, 19],⟨areaIndex (1,4,7),true,(126191/250000)⟩⟩, .regular ⟨.polynomial 88,[407, 69, 23],⟨areaIndex (2,3,4),true,(478949/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[408, 43, 66],⟨areaIndex (2,3,5),true,(733393/1000000)⟩⟩, .regular ⟨.polynomial 63,[409, 16, 398],⟨areaIndex (2,3,6),true,(374601/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[410, 58, 20],⟨areaIndex (2,3,8),true,(423433/1000000)⟩⟩, .regular ⟨.polynomial 64,[405, 59, 17],⟨areaIndex (2,5,7),true,(424311/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(424311/1000000)⟩, ⟨areaIndex (2,3,8),true,(423433/1000000)⟩, ⟨areaIndex (2,3,6),true,(374601/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(733393/1000000)⟩, ⟨areaIndex (2,3,4),true,(478949/1000000)⟩, ⟨areaIndex (1,4,7),true,(126191/250000)⟩,
   ⟨areaIndex (0,5,9),true,(426111/1000000)⟩, ⟨areaIndex (0,4,7),true,(191917/500000)⟩, ⟨areaIndex (0,3,9),true,(493849/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(198389/500000)⟩, ⟨areaIndex (0,2,9),true,(338979/1000000)⟩, ⟨areaIndex (0,2,5),true,(321977/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 90,[28, 398, 394],⟨areaIndex (3,4,9),true,(6763/20000)⟩⟩, .regular ⟨.polynomial 66,[23, 399, 39],⟨areaIndex (3,8,9),true,(311507/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[394, 20, 33],⟨areaIndex (5,6,7),true,(342271/1000000)⟩⟩, .regular ⟨.polynomial 91,[395, 391, 33],⟨areaIndex (5,6,9),true,(36511/100000)⟩⟩,
   .regular ⟨.polynomial 92,[444, 12, 14, 13, 388],⟨areaIndex (0,4,9),true,(548147/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 435, 444, 13, 385],⟨areaIndex (0,3,6),true,(223737/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[446, 436, 445, 1, 386],⟨areaIndex (0,4,6),true,(45269/200000)⟩⟩, .regular ⟨.polynomial 69,[18, 437, 446, 13, 387],⟨areaIndex (0,5,6),true,(136317/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 409, 2, 420, 304],⟨areaIndex (0,3,7),true,(41513/250000)⟩⟩, .regular ⟨.polynomial 10,[434, 421, 431, 13, 382],⟨areaIndex (3,4,7),true,(76133/500000)⟩⟩,
   .regular ⟨.polynomial 93,[422, 43, 11, 411, 306],⟨areaIndex (3,7,8),true,(106791/1000000)⟩⟩, .regular ⟨.polynomial 72,[387, 318, 20, 25, 451],⟨areaIndex (3,4,9),false,(9259/15625)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(9259/15625)⟩, ⟨areaIndex (3,7,8),true,(106791/1000000)⟩, ⟨areaIndex (3,4,7),true,(76133/500000)⟩,
   ⟨areaIndex (0,3,7),true,(41513/250000)⟩, ⟨areaIndex (0,5,6),true,(136317/1000000)⟩, ⟨areaIndex (0,4,6),true,(45269/200000)⟩,
   ⟨areaIndex (0,3,6),true,(223737/1000000)⟩, ⟨areaIndex (0,4,9),true,(548147/1000000)⟩, ⟨areaIndex (5,6,9),true,(36511/100000)⟩,
   ⟨areaIndex (5,6,7),true,(342271/1000000)⟩, ⟨areaIndex (3,8,9),true,(311507/1000000)⟩, ⟨areaIndex (3,4,9),true,(6763/20000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 73,[452, 406, 19, 26, 388],⟨areaIndex (2,4,7),true,(29407/125000)⟩⟩, .regular ⟨.polynomial 74,[55, 31, 431, 419, 292],⟨areaIndex (1,5,8),true,(195237/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[453, 58, 444, 16, 55],⟨areaIndex (2,6,9),true,(15681/100000)⟩⟩, .regular ⟨.polynomial 17,[437, 15, 433, 427, 39],⟨areaIndex (1,2,7),true,(16653/62500)⟩⟩,
   .regular ⟨.polynomial 17,[438, 16, 434, 428, 374],⟨areaIndex (3,5,7),true,(43569/200000)⟩⟩, .regular ⟨.polynomial 76,[440, 27, 61, 465, 67, 456, 401],⟨areaIndex (1,6,9),true,(28007/250000)⟩⟩,
   .regular ⟨.polynomial 22,[424, 26, 406, 31, 64, 453, 396],⟨areaIndex (2,8,9),true,(248011/1000000)⟩⟩, .regular ⟨.polynomial 95,[327, 395, 65, 28, 430, 453, 459],⟨areaIndex (3,5,9),false,(682201/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[438, 431, 78, 71, 437, 432, 328],⟨areaIndex (1,7,9),true,(52981/250000)⟩⟩, .regular ⟨.polynomial 98,[18, 432, 79, 23, 17, 433, 329],⟨areaIndex (6,7,9),true,(130909/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[457, 68, 20, 33, 30, 428, 330],⟨areaIndex (0,8,9),true,(205643/1000000)⟩⟩, .regular ⟨.polynomial 78,[463, 21, 37, 458, 33, 49, 399],⟨areaIndex (2,3,8),true,(427393/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(427393/1000000)⟩, ⟨areaIndex (0,8,9),true,(205643/1000000)⟩, ⟨areaIndex (6,7,9),true,(130909/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(52981/250000)⟩, ⟨areaIndex (3,5,9),false,(682201/1000000)⟩, ⟨areaIndex (2,8,9),true,(248011/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(28007/250000)⟩, ⟨areaIndex (3,5,7),true,(43569/200000)⟩, ⟨areaIndex (1,2,7),true,(16653/62500)⟩,
   ⟨areaIndex (2,6,9),true,(15681/100000)⟩, ⟨areaIndex (1,5,8),true,(195237/1000000)⟩, ⟨areaIndex (2,4,7),true,(29407/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 99,[449, 412, 23, 10, 74, 420, 392],⟨areaIndex (3,5,8),true,(37469/200000)⟩⟩, .regular ⟨.polynomial 79,[465, 63, 39, 54, 35, 50, 401],⟨areaIndex (2,7,8),true,(113161/500000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 420, 35, 430, 466, 424, 333],⟨areaIndex (0,7,9),true,(235371/1000000)⟩⟩, .regular ⟨.polynomial 31,[430, 431, 437, 425, 30, 421, 334],⟨areaIndex (5,7,9),true,(142581/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[32, 416, 431, 9, 438, 26, 336],⟨areaIndex (4,8,9),true,(170361/1000000)⟩⟩, .regular ⟨.polynomial 81,[473, 459, 11],⟨areaIndex (0,1,9),true,(74507/250000)⟩⟩,
   .regular ⟨.polynomial 82,[414, 469, 32],⟨areaIndex (0,3,6),false,(25189/62500)⟩⟩, .regular ⟨.polynomial 83,[470, 23, 439],⟨areaIndex (0,2,5),true,(322317/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[471, 462, 17],⟨areaIndex (0,2,9),true,(34281/100000)⟩⟩, .regular ⟨.polynomial 37,[24, 6, 431],⟨areaIndex (0,3,9),true,(494423/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[61, 11, 422],⟨areaIndex (0,5,9),true,(428007/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 457, 447],⟨areaIndex (1,2,3),true,(14139/31250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14139/31250)⟩, ⟨areaIndex (0,5,9),true,(428007/1000000)⟩, ⟨areaIndex (0,3,9),true,(494423/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(34281/100000)⟩, ⟨areaIndex (0,2,5),true,(322317/1000000)⟩, ⟨areaIndex (0,3,6),false,(25189/62500)⟩,
   ⟨areaIndex (0,1,9),true,(74507/250000)⟩, ⟨areaIndex (4,8,9),true,(170361/1000000)⟩, ⟨areaIndex (5,7,9),true,(142581/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(235371/1000000)⟩, ⟨areaIndex (2,7,8),true,(113161/500000)⟩, ⟨areaIndex (3,5,8),true,(37469/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 41,[458, 15, 434],⟨areaIndex (1,3,9),true,(99481/250000)⟩⟩, .regular ⟨.polynomial 85,[449, 24, 27],⟨areaIndex (2,3,4),true,(240261/500000)⟩⟩,
   .regular ⟨.polynomial 44,[444, 12, 56],⟨areaIndex (2,5,7),true,(426757/1000000)⟩⟩, .regular ⟨.polynomial 45,[445, 20, 427],⟨areaIndex (2,5,9),true,(434011/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 438, 434],⟨areaIndex (3,4,9),true,(169133/500000)⟩⟩, .regular ⟨.polynomial 47,[24, 439, 13],⟨areaIndex (3,5,9),true,(226713/500000)⟩⟩,
   .regular ⟨.polynomial 100,[443, 440, 20],⟨areaIndex (3,6,9),true,(316909/1000000)⟩⟩, .regular ⟨.polynomial 97,[32, 441, 81],⟨areaIndex (3,8,9),true,(311741/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8],⟨areaIndex (1,2,5),true,(14139/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,9, false⟩,[429, 47, 39, 484, 12, 456],⟨areaIndex (2,6,9),true,(78717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[430, 48, 40, 485, 424, 354],⟨areaIndex (3,5,6),false,(343933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[430, 456, 394, 485, 20, 451, 441],⟨areaIndex (7,8,9),true,(28001/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28001/250000)⟩, ⟨areaIndex (3,5,6),false,(343933/500000)⟩, ⟨areaIndex (2,6,9),true,(78717/500000)⟩,
   ⟨areaIndex (1,2,5),true,(14139/31250)⟩, ⟨areaIndex (3,8,9),true,(311741/1000000)⟩, ⟨areaIndex (3,6,9),true,(316909/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(226713/500000)⟩, ⟨areaIndex (3,4,9),true,(169133/500000)⟩, ⟨areaIndex (2,5,9),true,(434011/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(426757/1000000)⟩, ⟨areaIndex (2,3,4),true,(240261/500000)⟩, ⟨areaIndex (1,3,9),true,(99481/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[429, 67, 68, 487, 482, 458, 69],⟨areaIndex (4,5,6),true,(143337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,5,7, false⟩,[430, 68, 69, 488, 65, 328],⟨areaIndex (5,6,7),false,(469981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[430, 4, 480, 489, 63, 16],⟨areaIndex (0,3,6),true,(111921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[431, 5, 481, 490, 19, 16],⟨areaIndex (0,5,6),true,(5469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[432, 6, 482, 491, 487, 28, 8],⟨areaIndex (3,6,8),true,(3028/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[431, 28, 80, 488, 23, 16, 470],⟨areaIndex (1,8,9),true,(47237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[432, 29, 81, 489, 74, 455, 51],⟨areaIndex (6,7,8),true,(14259/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[433, 30, 82, 490, 485, 12, 51],⟨areaIndex (6,8,9),true,(180131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[429, 468, 478, 40, 71, 494, 491],⟨areaIndex (0,7,8),true,(62671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[430, 469, 479, 41, 482, 19],⟨areaIndex (3,4,7),true,(76243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[426, 29, 4, 477, 503, 492, 23],⟨areaIndex (0,5,8),true,(129657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[426, 447, 5, 45, 484, 462, 18],⟨areaIndex (3,4,8),true,(39459/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(39459/200000)⟩, ⟨areaIndex (0,5,8),true,(129657/1000000)⟩, ⟨areaIndex (3,4,7),true,(76243/500000)⟩,
   ⟨areaIndex (0,7,8),true,(62671/500000)⟩, ⟨areaIndex (6,8,9),true,(180131/1000000)⟩, ⟨areaIndex (6,7,8),true,(14259/100000)⟩,
   ⟨areaIndex (1,8,9),true,(47237/125000)⟩, ⟨areaIndex (3,6,8),true,(3028/15625)⟩, ⟨areaIndex (0,5,6),true,(5469/40000)⟩,
   ⟨areaIndex (0,3,6),true,(111921/500000)⟩, ⟨areaIndex (5,6,7),false,(469981/1000000)⟩, ⟨areaIndex (4,5,6),true,(143337/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[427, 448, 6, 46, 65, 81, 454],⟨areaIndex (4,7,8),true,(75791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[369, 44, 22, 473, 369],⟨areaIndex (3,5,7),false,(387243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[358, 463, 81, 474, 75, 11],⟨areaIndex (0,3,7),true,(166071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[359, 464, 82, 475, 39, 10],⟨areaIndex (3,7,8),true,(53851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[360, 465, 83, 476, 474, 467, 15],⟨areaIndex (4,5,7),true,(16747/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[53, 459, 463, 7, 14, 58, 495],⟨areaIndex (0,6,7),true,(67231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[54, 460, 464, 8, 68, 418, 20],⟨areaIndex (2,6,7),true,(38539/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 461, 465, 9, 42, 463, 455],⟨areaIndex (5,7,8),true,(53903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[21, 460, 15, 43, 490, 486, 484],⟨areaIndex (1,7,8),true,(262319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,5, false⟩,[49, 41, 467, 52, 447, 443],⟨areaIndex (0,5,7),false,(107593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,0,1, false⟩,[20, 15, 2, 462, 515, 514, 82],⟨areaIndex (0,1,8),true,(27589/200000)⟩⟩, .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [31, 434] ⟨areaIndex (2,4,9),true,(68569/250000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(68569/250000)⟩, ⟨areaIndex (0,1,8),true,(27589/200000)⟩, ⟨areaIndex (0,5,7),false,(107593/200000)⟩,
   ⟨areaIndex (1,7,8),true,(262319/1000000)⟩, ⟨areaIndex (5,7,8),true,(53903/500000)⟩, ⟨areaIndex (2,6,7),true,(38539/200000)⟩,
   ⟨areaIndex (0,6,7),true,(67231/500000)⟩, ⟨areaIndex (4,5,7),true,(16747/125000)⟩, ⟨areaIndex (3,7,8),true,(53851/500000)⟩,
   ⟨areaIndex (0,3,7),true,(166071/1000000)⟩, ⟨areaIndex (3,5,7),false,(387243/1000000)⟩, ⟨areaIndex (4,7,8),true,(75791/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 56,[6, 473],⟨areaIndex (0,2,3),true,(91789/125000)⟩⟩, .regular ⟨.polynomial 86,[517, 7, 489],⟨areaIndex (0,1,7),true,(160231/500000)⟩⟩,
   .regular ⟨.polynomial 87,[513, 22, 482],⟨areaIndex (0,2,5),true,(12909/40000)⟩⟩, .regular ⟨.polynomial 0,[514, 505, 29],⟨areaIndex (0,2,9),true,(171717/500000)⟩⟩,
   .regular ⟨.polynomial 58,[511, 423, 16],⟨areaIndex (0,3,4),true,(49727/125000)⟩⟩, .regular ⟨.polynomial 59,[14, 50, 475],⟨areaIndex (0,3,9),true,(247221/500000)⟩⟩,
   .regular ⟨.polynomial 60,[425, 21, 17],⟨areaIndex (0,4,7),true,(76889/200000)⟩⟩, .regular ⟨.polynomial 61,[20, 56, 467],⟨areaIndex (0,5,9),true,(4283/10000)⟩⟩,
   .regular ⟨.polynomial 62,[499, 11, 19],⟨areaIndex (1,4,7),true,(506901/1000000)⟩⟩, .regular ⟨.polynomial 88,[493, 68, 23],⟨areaIndex (2,3,4),true,(240371/500000)⟩⟩,
   .regular ⟨.polynomial 3,[494, 43, 65],⟨areaIndex (2,3,5),true,(368801/500000)⟩⟩, .regular ⟨.polynomial 63,[495, 16, 484],⟨areaIndex (2,3,6),true,(75739/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(75739/200000)⟩, ⟨areaIndex (2,3,5),true,(368801/500000)⟩, ⟨areaIndex (2,3,4),true,(240371/500000)⟩,
   ⟨areaIndex (1,4,7),true,(506901/1000000)⟩, ⟨areaIndex (0,5,9),true,(4283/10000)⟩, ⟨areaIndex (0,4,7),true,(76889/200000)⟩,
   ⟨areaIndex (0,3,9),true,(247221/500000)⟩, ⟨areaIndex (0,3,4),true,(49727/125000)⟩, ⟨areaIndex (0,2,9),true,(171717/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12909/40000)⟩, ⟨areaIndex (0,1,7),true,(160231/500000)⟩, ⟨areaIndex (0,2,3),true,(91789/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 64,[490, 58, 16],⟨areaIndex (2,5,7),true,(53391/125000)⟩⟩, .regular ⟨.polynomial 90,[27, 483, 479],⟨areaIndex (3,4,9),true,(169243/500000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 484, 38],⟨areaIndex (3,8,9),true,(156353/500000)⟩⟩, .regular ⟨.polynomial 67,[479, 19, 32],⟨areaIndex (5,6,7),true,(85849/250000)⟩⟩,
   .regular ⟨.polynomial 91,[480, 476, 32],⟨areaIndex (5,6,9),true,(366131/1000000)⟩⟩, .regular ⟨.polynomial 92,[529, 11, 13, 12, 473],⟨areaIndex (0,4,9),true,(27553/50000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 520, 529, 12, 470],⟨areaIndex (0,3,6),true,(44781/200000)⟩⟩, .regular ⟨.polynomial 4,[531, 521, 530, 1, 471],⟨areaIndex (0,4,6),true,(56719/250000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 522, 531, 12, 472],⟨areaIndex (0,5,6),true,(34213/250000)⟩⟩, .regular ⟨.polynomial 101,[11, 501, 9, 503, 401],⟨areaIndex (2,4,6),true,(82891/500000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 495, 3, 506, 390],⟨areaIndex (0,3,7),true,(83069/500000)⟩⟩, .regular ⟨.polynomial 10,[520, 507, 517, 13, 468],⟨areaIndex (3,4,7),true,(152517/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(152517/1000000)⟩, ⟨areaIndex (0,3,7),true,(83069/500000)⟩, ⟨areaIndex (2,4,6),true,(82891/500000)⟩,
   ⟨areaIndex (0,5,6),true,(34213/250000)⟩, ⟨areaIndex (0,4,6),true,(56719/250000)⟩, ⟨areaIndex (0,3,6),true,(44781/200000)⟩,
   ⟨areaIndex (0,4,9),true,(27553/50000)⟩, ⟨areaIndex (5,6,9),true,(366131/1000000)⟩, ⟨areaIndex (5,6,7),true,(85849/250000)⟩,
   ⟨areaIndex (3,8,9),true,(156353/500000)⟩, ⟨areaIndex (3,4,9),true,(169243/500000)⟩, ⟨areaIndex (2,5,7),true,(53391/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 72,[472, 403, 19, 24, 536],⟨areaIndex (3,4,9),false,(59189/100000)⟩⟩, .regular ⟨.polynomial 73,[537, 491, 18, 25, 473],⟨areaIndex (2,4,7),true,(47149/200000)⟩⟩,
   .regular ⟨.polynomial 74,[53, 30, 516, 504, 377],⟨areaIndex (1,5,8),true,(196611/1000000)⟩⟩, .regular ⟨.polynomial 75,[509, 57, 59, 502, 407],⟨areaIndex (4,5,9),true,(91989/500000)⟩⟩,
   .regular ⟨.polynomial 94,[539, 57, 530, 16, 69],⟨areaIndex (2,6,9),true,(80257/500000)⟩⟩, .regular ⟨.polynomial 17,[523, 16, 519, 513, 39],⟨areaIndex (1,2,7),true,(269249/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[524, 17, 520, 514, 460],⟨areaIndex (3,5,7),true,(218393/1000000)⟩⟩, .regular ⟨.polynomial 76,[526, 27, 60, 551, 66, 542, 487],⟨areaIndex (1,6,9),true,(28261/250000)⟩⟩,
   .regular ⟨.polynomial 22,[510, 26, 492, 31, 64, 539, 482],⟨areaIndex (2,8,9),true,(124131/500000)⟩⟩, .regular ⟨.polynomial 95,[413, 481, 65, 28, 516, 539, 545],⟨areaIndex (3,5,9),false,(170279/250000)⟩⟩,
   .regular ⟨.polynomial 26,[524, 517, 78, 70, 523, 518, 414],⟨areaIndex (1,7,9),true,(53361/250000)⟩⟩, .regular ⟨.polynomial 98,[19, 518, 79, 23, 18, 519, 415],⟨areaIndex (6,7,9),true,(132283/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(132283/1000000)⟩, ⟨areaIndex (1,7,9),true,(53361/250000)⟩, ⟨areaIndex (3,5,9),false,(170279/250000)⟩,
   ⟨areaIndex (2,8,9),true,(124131/500000)⟩, ⟨areaIndex (1,6,9),true,(28261/250000)⟩, ⟨areaIndex (3,5,7),true,(218393/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(269249/1000000)⟩, ⟨areaIndex (2,6,9),true,(80257/500000)⟩, ⟨areaIndex (4,5,9),true,(91989/500000)⟩,
   ⟨areaIndex (1,5,8),true,(196611/1000000)⟩, ⟨areaIndex (2,4,7),true,(47149/200000)⟩, ⟨areaIndex (3,4,9),false,(59189/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 77,[543, 68, 21, 33, 30, 514, 416],⟨areaIndex (0,8,9),true,(41293/200000)⟩⟩, .regular ⟨.polynomial 78,[549, 22, 37, 544, 33, 49, 485],⟨areaIndex (2,3,8),true,(107579/250000)⟩⟩,
   .regular ⟨.polynomial 99,[535, 498, 24, 11, 73, 506, 478],⟨areaIndex (3,5,8),true,(47073/250000)⟩⟩, .regular ⟨.polynomial 79,[551, 63, 39, 54, 35, 50, 487],⟨areaIndex (2,7,8),true,(9107/40000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 506, 35, 516, 552, 510, 419],⟨areaIndex (0,7,9),true,(235547/1000000)⟩⟩, .regular ⟨.polynomial 31,[516, 517, 523, 511, 30, 507, 420],⟨areaIndex (5,7,9),true,(35781/250000)⟩⟩,
   .regular ⟨.polynomial 80,[32, 502, 517, 9, 524, 27, 422],⟨areaIndex (4,8,9),true,(170939/1000000)⟩⟩, .regular ⟨.polynomial 81,[559, 545, 11],⟨areaIndex (0,1,9),true,(74761/250000)⟩⟩,
   .regular ⟨.polynomial 82,[500, 555, 32],⟨areaIndex (0,3,6),false,(39893/100000)⟩⟩, .regular ⟨.polynomial 83,[556, 24, 525],⟨areaIndex (0,2,5),true,(80713/250000)⟩⟩,
   .regular ⟨.polynomial 35,[557, 548, 17],⟨areaIndex (0,2,9),true,(173257/500000)⟩⟩, .regular ⟨.polynomial 37,[24, 6, 517],⟨areaIndex (0,3,9),true,(98937/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(98937/200000)⟩, ⟨areaIndex (0,2,9),true,(173257/500000)⟩, ⟨areaIndex (0,2,5),true,(80713/250000)⟩,
   ⟨areaIndex (0,3,6),false,(39893/100000)⟩, ⟨areaIndex (0,1,9),true,(74761/250000)⟩, ⟨areaIndex (4,8,9),true,(170939/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(35781/250000)⟩, ⟨areaIndex (0,7,9),true,(235547/1000000)⟩, ⟨areaIndex (2,7,8),true,(9107/40000)⟩,
   ⟨areaIndex (3,5,8),true,(47073/250000)⟩, ⟨areaIndex (2,3,8),true,(107579/250000)⟩, ⟨areaIndex (0,8,9),true,(41293/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 84,[61, 11, 508],⟨areaIndex (0,5,9),true,(214561/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 543, 533],⟨areaIndex (1,2,3),true,(455249/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[544, 15, 520],⟨areaIndex (1,3,9),true,(99861/250000)⟩⟩, .regular ⟨.polynomial 85,[535, 25, 27],⟨areaIndex (2,3,4),true,(240631/500000)⟩⟩,
   .regular ⟨.polynomial 44,[530, 12, 56],⟨areaIndex (2,5,7),true,(428481/1000000)⟩⟩, .regular ⟨.polynomial 45,[531, 20, 513],⟨areaIndex (2,5,9),true,(217131/500000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 524, 520],⟨areaIndex (3,4,9),true,(338517/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 525, 13],⟨areaIndex (3,5,9),true,(454517/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[529, 526, 20],⟨areaIndex (3,6,9),true,(318283/1000000)⟩⟩, .regular ⟨.polynomial 50,[7],⟨areaIndex (1,2,5),true,(455249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,9, false⟩,[514, 46, 39, 569, 11, 541],⟨areaIndex (2,6,9),true,(160657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[515, 47, 40, 570, 509, 439],⟨areaIndex (3,5,6),false,(68653/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(68653/100000)⟩, ⟨areaIndex (2,6,9),true,(160657/1000000)⟩, ⟨areaIndex (1,2,5),true,(455249/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(318283/1000000)⟩, ⟨areaIndex (3,5,9),true,(454517/1000000)⟩, ⟨areaIndex (3,4,9),true,(338517/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(217131/500000)⟩, ⟨areaIndex (2,5,7),true,(428481/1000000)⟩, ⟨areaIndex (2,3,4),true,(240631/500000)⟩,
   ⟨areaIndex (1,3,9),true,(99861/250000)⟩, ⟨areaIndex (1,2,3),true,(455249/1000000)⟩, ⟨areaIndex (0,5,9),true,(214561/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[515, 541, 479, 570, 19, 536, 526],⟨areaIndex (7,8,9),true,(112027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,5,7, false⟩,[514, 66, 67, 572, 63, 412],⟨areaIndex (5,6,7),false,(469577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[514, 3, 564, 573, 61, 14],⟨areaIndex (0,3,6),true,(223949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[515, 4, 565, 574, 17, 14],⟨areaIndex (0,5,6),true,(5481/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[516, 5, 566, 575, 571, 26, 49],⟨areaIndex (3,6,8),true,(194501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,5, false⟩,[517, 6, 567, 576, 571, 547, 37],⟨areaIndex (4,5,6),true,(143471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[516, 27, 79, 573, 22, 15, 555],⟨areaIndex (1,8,9),true,(11841/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[517, 28, 80, 574, 73, 540, 51],⟨areaIndex (6,7,8),true,(142919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[518, 29, 81, 575, 570, 11, 51],⟨areaIndex (6,8,9),true,(90337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[514, 553, 563, 39, 70, 579, 576],⟨areaIndex (0,7,8),true,(62687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[515, 554, 564, 40, 567, 18],⟨areaIndex (3,4,7),true,(15259/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[511, 28, 4, 562, 588, 577, 22],⟨areaIndex (0,5,8),true,(129779/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129779/1000000)⟩, ⟨areaIndex (3,4,7),true,(15259/100000)⟩, ⟨areaIndex (0,7,8),true,(62687/500000)⟩,
   ⟨areaIndex (6,8,9),true,(90337/500000)⟩, ⟨areaIndex (6,7,8),true,(142919/1000000)⟩, ⟨areaIndex (1,8,9),true,(11841/31250)⟩,
   ⟨areaIndex (4,5,6),true,(143471/1000000)⟩, ⟨areaIndex (3,6,8),true,(194501/1000000)⟩, ⟨areaIndex (0,5,6),true,(5481/40000)⟩,
   ⟨areaIndex (0,3,6),true,(223949/1000000)⟩, ⟨areaIndex (5,6,7),false,(469577/1000000)⟩, ⟨areaIndex (7,8,9),true,(112027/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[511, 532, 5, 45, 569, 547, 17],⟨areaIndex (3,4,8),true,(49429/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[512, 533, 6, 46, 64, 80, 539],⟨areaIndex (4,7,8),true,(18983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[454, 43, 21, 558, 454],⟨areaIndex (3,5,7),false,(385519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[443, 548, 80, 559, 74, 12],⟨areaIndex (0,3,7),true,(83073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[444, 549, 81, 560, 38, 11],⟨areaIndex (3,7,8),true,(27083/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[445, 550, 82, 561, 559, 552, 11],⟨areaIndex (4,5,7),true,(67/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[53, 544, 548, 7, 15, 58, 580],⟨areaIndex (0,6,7),true,(13461/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[54, 545, 549, 8, 67, 57, 20],⟨areaIndex (2,6,7),true,(195721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 546, 550, 9, 41, 548, 540],⟨areaIndex (5,7,8),true,(26993/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[21, 545, 16, 42, 575, 571, 569],⟨areaIndex (1,7,8),true,(263269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,5, false⟩,[48, 40, 552, 51, 532, 528],⟨areaIndex (0,5,7),false,(537829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,0,1, false⟩,[21, 15, 2, 547, 600, 599, 81],⟨areaIndex (0,1,8),true,(2157/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2157/15625)⟩, ⟨areaIndex (0,5,7),false,(537829/1000000)⟩, ⟨areaIndex (1,7,8),true,(263269/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26993/250000)⟩, ⟨areaIndex (2,6,7),true,(195721/1000000)⟩, ⟨areaIndex (0,6,7),true,(13461/100000)⟩,
   ⟨areaIndex (4,5,7),true,(67/500)⟩, ⟨areaIndex (3,7,8),true,(27083/250000)⟩, ⟨areaIndex (0,3,7),true,(83073/500000)⟩,
   ⟨areaIndex (3,5,7),false,(385519/1000000)⟩, ⟨areaIndex (4,7,8),true,(18983/125000)⟩, ⟨areaIndex (3,4,8),true,(49429/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [30, 519] ⟨areaIndex (2,4,9),true,(54887/200000)⟩, .regular ⟨.polynomial 56,[6, 558],⟨areaIndex (0,2,3),true,(36723/50000)⟩⟩,
   .regular ⟨.polynomial 86,[602, 7, 574],⟨areaIndex (0,1,7),true,(32061/100000)⟩⟩, .regular ⟨.polynomial 87,[598, 23, 567],⟨areaIndex (0,2,5),true,(12921/40000)⟩⟩,
   .regular ⟨.polynomial 0,[599, 590, 29],⟨areaIndex (0,2,9),true,(346657/1000000)⟩⟩, .regular ⟨.polynomial 58,[596, 508, 16],⟨areaIndex (0,3,4),true,(398237/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 49, 560],⟨areaIndex (0,3,9),true,(494693/1000000)⟩⟩, .regular ⟨.polynomial 60,[510, 21, 17],⟨areaIndex (0,4,7),true,(384759/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 55, 552],⟨areaIndex (0,5,9),true,(107311/250000)⟩⟩, .regular ⟨.polynomial 62,[584, 11, 19],⟨areaIndex (1,4,7),true,(508133/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[578, 68, 23],⟨areaIndex (2,3,4),true,(96267/200000)⟩⟩, .regular ⟨.polynomial 3,[579, 42, 64],⟨areaIndex (2,3,5),true,(369937/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(369937/500000)⟩, ⟨areaIndex (2,3,4),true,(96267/200000)⟩, ⟨areaIndex (1,4,7),true,(508133/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(107311/250000)⟩, ⟨areaIndex (0,4,7),true,(384759/1000000)⟩, ⟨areaIndex (0,3,9),true,(494693/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(398237/1000000)⟩, ⟨areaIndex (0,2,9),true,(346657/1000000)⟩, ⟨areaIndex (0,2,5),true,(12921/40000)⟩,
   ⟨areaIndex (0,1,7),true,(32061/100000)⟩, ⟨areaIndex (0,2,3),true,(36723/50000)⟩, ⟨areaIndex (2,4,9),true,(54887/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 63,[580, 16, 569],⟨areaIndex (2,3,6),true,(381721/1000000)⟩⟩, .regular ⟨.polynomial 64,[575, 57, 16],⟨areaIndex (2,5,7),true,(428647/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[27, 568, 564],⟨areaIndex (3,4,9),true,(33859/100000)⟩⟩, .regular ⟨.polynomial 66,[22, 569, 38],⟨areaIndex (3,8,9),true,(313359/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[564, 19, 32],⟨areaIndex (5,6,7),true,(343891/1000000)⟩⟩, .regular ⟨.polynomial 91,[565, 561, 32],⟨areaIndex (5,6,9),true,(183337/500000)⟩⟩,
   .regular ⟨.polynomial 92,[614, 11, 13, 12, 558],⟨areaIndex (0,4,9),true,(5529/10000)⟩⟩, .regular ⟨.polynomial 68,[17, 605, 614, 12, 555],⟨areaIndex (0,3,6),true,(223977/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[616, 606, 615, 1, 556],⟨areaIndex (0,4,6),true,(227211/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 607, 616, 12, 557],⟨areaIndex (0,5,6),true,(137079/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[11, 586, 9, 588, 486],⟨areaIndex (2,4,6),true,(83387/500000)⟩⟩, .regular ⟨.polynomial 71,[21, 580, 3, 591, 475],⟨areaIndex (0,3,7),true,(5193/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(5193/31250)⟩, ⟨areaIndex (2,4,6),true,(83387/500000)⟩, ⟨areaIndex (0,5,6),true,(137079/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(227211/1000000)⟩, ⟨areaIndex (0,3,6),true,(223977/1000000)⟩, ⟨areaIndex (0,4,9),true,(5529/10000)⟩,
   ⟨areaIndex (5,6,9),true,(183337/500000)⟩, ⟨areaIndex (5,6,7),true,(343891/1000000)⟩, ⟨areaIndex (3,8,9),true,(313359/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(33859/100000)⟩, ⟨areaIndex (2,5,7),true,(428647/1000000)⟩, ⟨areaIndex (2,3,6),true,(381721/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 10,[605, 592, 602, 13, 553],⟨areaIndex (3,4,7),true,(763/5000)⟩⟩, .regular ⟨.polynomial 72,[557, 488, 19, 24, 621],⟨areaIndex (3,4,9),false,(591633/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[622, 576, 18, 25, 558],⟨areaIndex (2,4,7),true,(235949/1000000)⟩⟩, .regular ⟨.polynomial 74,[53, 30, 601, 589, 462],⟨areaIndex (1,5,8),true,(98633/500000)⟩⟩,
   .regular ⟨.polynomial 75,[594, 56, 58, 587, 492],⟨areaIndex (4,5,9),true,(9217/50000)⟩⟩, .regular ⟨.polynomial 94,[624, 56, 615, 16, 68],⟨areaIndex (2,6,9),true,(163187/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[608, 16, 604, 598, 39],⟨areaIndex (1,2,7),true,(270819/1000000)⟩⟩, .regular ⟨.polynomial 17,[609, 17, 605, 599, 545],⟨areaIndex (3,5,7),true,(218689/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[611, 27, 59, 636, 65, 627, 572],⟨areaIndex (1,6,9),true,(113697/1000000)⟩⟩, .regular ⟨.polynomial 22,[595, 26, 577, 31, 63, 624, 567],⟨areaIndex (2,8,9),true,(248359/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[608, 601, 76, 68, 607, 602, 498],⟨areaIndex (1,7,9),true,(214157/1000000)⟩⟩, .regular ⟨.polynomial 98,[18, 602, 77, 22, 17, 603, 499],⟨areaIndex (6,7,9),true,(133093/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(133093/1000000)⟩, ⟨areaIndex (1,7,9),true,(214157/1000000)⟩, ⟨areaIndex (2,8,9),true,(248359/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(113697/1000000)⟩, ⟨areaIndex (3,5,7),true,(218689/1000000)⟩, ⟨areaIndex (1,2,7),true,(270819/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(163187/1000000)⟩, ⟨areaIndex (4,5,9),true,(9217/50000)⟩, ⟨areaIndex (1,5,8),true,(98633/500000)⟩,
   ⟨areaIndex (2,4,7),true,(235949/1000000)⟩, ⟨areaIndex (3,4,9),false,(591633/1000000)⟩, ⟨areaIndex (3,4,7),true,(763/5000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 77,[627, 66, 20, 32, 29, 598, 500],⟨areaIndex (0,8,9),true,(51713/250000)⟩⟩, .regular ⟨.polynomial 78,[633, 21, 36, 628, 32, 48, 569],⟨areaIndex (2,3,8),true,(8641/20000)⟩⟩,
   .regular ⟨.polynomial 99,[619, 582, 23, 10, 71, 590, 562],⟨areaIndex (3,5,8),true,(23593/125000)⟩⟩, .regular ⟨.polynomial 79,[635, 62, 38, 53, 34, 49, 571],⟨areaIndex (2,7,8),true,(4571/20000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 590, 34, 600, 636, 594, 503],⟨areaIndex (0,7,9),true,(235621/1000000)⟩⟩, .regular ⟨.polynomial 31,[600, 601, 607, 595, 29, 591, 504],⟨areaIndex (5,7,9),true,(143417/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[31, 586, 601, 8, 608, 26, 506],⟨areaIndex (4,8,9),true,(171211/1000000)⟩⟩, .regular ⟨.polynomial 81,[643, 629, 10],⟨areaIndex (0,1,9),true,(299697/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[584, 639, 31],⟨areaIndex (0,3,6),false,(6186/15625)⟩⟩, .regular ⟨.polynomial 83,[640, 23, 609],⟨areaIndex (0,2,5),true,(323079/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[641, 632, 16],⟨areaIndex (0,2,9),true,(349187/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 6, 601],⟨areaIndex (0,3,9),true,(494797/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(494797/1000000)⟩, ⟨areaIndex (0,2,9),true,(349187/1000000)⟩, ⟨areaIndex (0,2,5),true,(323079/1000000)⟩,
   ⟨areaIndex (0,3,6),false,(6186/15625)⟩, ⟨areaIndex (0,1,9),true,(299697/1000000)⟩, ⟨areaIndex (4,8,9),true,(171211/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(143417/1000000)⟩, ⟨areaIndex (0,7,9),true,(235621/1000000)⟩, ⟨areaIndex (2,7,8),true,(4571/20000)⟩,
   ⟨areaIndex (3,5,8),true,(23593/125000)⟩, ⟨areaIndex (2,3,8),true,(8641/20000)⟩, ⟨areaIndex (0,8,9),true,(51713/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 84,[60, 11, 592],⟨areaIndex (0,5,9),true,(429631/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 627, 617],⟨areaIndex (1,2,3),true,(456819/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[628, 15, 604],⟨areaIndex (1,3,9),true,(400157/1000000)⟩⟩, .regular ⟨.polynomial 85,[619, 24, 26],⟨areaIndex (2,3,4),true,(481549/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[614, 12, 55],⟨areaIndex (2,5,7),true,(214761/500000)⟩⟩, .regular ⟨.polynomial 45,[615, 19, 597],⟨areaIndex (2,5,9),true,(434359/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 608, 604],⟨areaIndex (3,4,9),true,(1693/5000)⟩⟩, .regular ⟨.polynomial 100,[612, 609, 19],⟨areaIndex (3,6,9),true,(319093/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6],⟨areaIndex (1,2,5),true,(456819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,5, true⟩,[597, 44, 37, 652, 591, 521],⟨areaIndex (3,5,6),false,(342771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[597, 623, 561, 652, 17, 618, 608],⟨areaIndex (7,8,9),true,(112037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,5,7, false⟩,[596, 63, 64, 654, 60, 494],⟨areaIndex (5,6,7),false,(469327/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,6,7),false,(469327/1000000)⟩, ⟨areaIndex (7,8,9),true,(112037/1000000)⟩, ⟨areaIndex (3,5,6),false,(342771/500000)⟩,
   ⟨areaIndex (1,2,5),true,(456819/1000000)⟩, ⟨areaIndex (3,6,9),true,(319093/1000000)⟩, ⟨areaIndex (3,4,9),true,(1693/5000)⟩,
   ⟨areaIndex (2,5,9),true,(434359/1000000)⟩, ⟨areaIndex (2,5,7),true,(214761/500000)⟩, ⟨areaIndex (2,3,4),true,(481549/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(400157/1000000)⟩, ⟨areaIndex (1,2,3),true,(456819/1000000)⟩, ⟨areaIndex (0,5,9),true,(429631/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[596, 30, 646, 655, 58, 12],⟨areaIndex (0,3,6),true,(55999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[597, 31, 647, 656, 15, 12],⟨areaIndex (0,5,6),true,(137159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[598, 32, 648, 657, 653, 24, 46],⟨areaIndex (3,6,8),true,(24367/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,5, false⟩,[599, 33, 649, 658, 653, 629, 34],⟨areaIndex (4,5,6),true,(143537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[598, 25, 76, 655, 20, 13, 637],⟨areaIndex (1,8,9),true,(759/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[599, 26, 77, 656, 70, 622, 48],⟨areaIndex (6,7,8),true,(35767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[600, 27, 78, 657, 652, 10, 48],⟨areaIndex (6,8,9),true,(22621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[596, 635, 645, 36, 67, 661, 658],⟨areaIndex (0,7,8),true,(125389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[597, 636, 646, 37, 649, 16],⟨areaIndex (3,4,7),true,(15263/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[593, 26, 4, 644, 670, 659, 20],⟨areaIndex (0,5,8),true,(25967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[593, 614, 5, 42, 651, 629, 15],⟨areaIndex (3,4,8),true,(197909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[594, 615, 6, 43, 61, 77, 621],⟨areaIndex (4,7,8),true,(6081/40000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(6081/40000)⟩, ⟨areaIndex (3,4,8),true,(197909/1000000)⟩, ⟨areaIndex (0,5,8),true,(25967/200000)⟩,
   ⟨areaIndex (3,4,7),true,(15263/100000)⟩, ⟨areaIndex (0,7,8),true,(125389/1000000)⟩, ⟨areaIndex (6,8,9),true,(22621/125000)⟩,
   ⟨areaIndex (6,7,8),true,(35767/250000)⟩, ⟨areaIndex (1,8,9),true,(759/2000)⟩, ⟨areaIndex (4,5,6),true,(143537/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(24367/125000)⟩, ⟨areaIndex (0,5,6),true,(137159/1000000)⟩, ⟨areaIndex (0,3,6),true,(55999/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[536, 40, 19, 640, 536],⟨areaIndex (3,5,7),false,(192239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[525, 630, 77, 641, 71, 12],⟨areaIndex (0,3,7),true,(166179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[526, 631, 78, 642, 36, 11],⟨areaIndex (3,7,8),true,(27177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[527, 632, 79, 643, 641, 634, 11],⟨areaIndex (4,5,7),true,(134011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[50, 626, 630, 7, 15, 55, 662],⟨areaIndex (0,6,7),true,(4209/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[51, 627, 631, 8, 64, 54, 47],⟨areaIndex (2,6,7),true,(99051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[52, 628, 632, 9, 39, 630, 622],⟨areaIndex (5,7,8),true,(2161/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[21, 627, 16, 40, 657, 653, 651],⟨areaIndex (1,7,8),true,(32987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,0,1, false⟩,[20, 14, 1, 628, 681, 680, 77],⟨areaIndex (0,1,8),true,(69051/500000)⟩⟩, .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [27, 600] ⟨areaIndex (2,4,9),true,(4289/15625)⟩,
   .regular ⟨.polynomial 56,[5, 639],⟨areaIndex (0,2,3),true,(367269/500000)⟩⟩, .regular ⟨.polynomial 87,[678, 21, 647],⟨areaIndex (0,2,5),true,(323159/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(323159/1000000)⟩, ⟨areaIndex (0,2,3),true,(367269/500000)⟩, ⟨areaIndex (2,4,9),true,(4289/15625)⟩,
   ⟨areaIndex (0,1,8),true,(69051/500000)⟩, ⟨areaIndex (1,7,8),true,(32987/125000)⟩, ⟨areaIndex (5,7,8),true,(2161/20000)⟩,
   ⟨areaIndex (2,6,7),true,(99051/500000)⟩, ⟨areaIndex (0,6,7),true,(4209/31250)⟩, ⟨areaIndex (4,5,7),true,(134011/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(27177/250000)⟩, ⟨areaIndex (0,3,7),true,(166179/1000000)⟩, ⟨areaIndex (3,5,7),false,(192239/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 58,[675, 587, 13],⟨areaIndex (0,3,4),true,(39843/100000)⟩⟩, .regular ⟨.polynomial 59,[11, 44, 639],⟨areaIndex (0,3,9),true,(1237/2500)⟩⟩,
   .regular ⟨.polynomial 60,[589, 18, 14],⟨areaIndex (0,4,7),true,(76987/200000)⟩⟩, .regular ⟨.polynomial 62,[662, 7, 15],⟨areaIndex (1,4,7),true,(508921/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[656, 61, 19],⟨areaIndex (2,3,4),true,(481579/1000000)⟩⟩, .regular ⟨.polynomial 3,[657, 36, 57],⟨areaIndex (2,3,5),true,(741211/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[658, 12, 647],⟨areaIndex (2,3,6),true,(192051/500000)⟩⟩, .regular ⟨.polynomial 64,[653, 51, 12],⟨areaIndex (2,5,7),true,(537/1250)⟩⟩,
   .regular ⟨.polynomial 90,[23, 646, 642],⟨areaIndex (3,4,9),true,(33863/100000)⟩⟩, .regular ⟨.polynomial 66,[18, 647, 34],⟨areaIndex (3,8,9),true,(62749/200000)⟩⟩,
   .regular ⟨.polynomial 67,[642, 15, 28],⟨areaIndex (5,6,7),true,(172059/500000)⟩⟩, .regular ⟨.polynomial 91,[643, 639, 28],⟨areaIndex (5,6,9),true,(45871/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(45871/125000)⟩, ⟨areaIndex (5,6,7),true,(172059/500000)⟩, ⟨areaIndex (3,8,9),true,(62749/200000)⟩,
   ⟨areaIndex (3,4,9),true,(33863/100000)⟩, ⟨areaIndex (2,5,7),true,(537/1250)⟩, ⟨areaIndex (2,3,6),true,(192051/500000)⟩,
   ⟨areaIndex (2,3,5),true,(741211/1000000)⟩, ⟨areaIndex (2,3,4),true,(481579/1000000)⟩, ⟨areaIndex (1,4,7),true,(508921/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(76987/200000)⟩, ⟨areaIndex (0,3,9),true,(1237/2500)⟩, ⟨areaIndex (0,3,4),true,(39843/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 92,[692, 10, 49, 11, 636],⟨areaIndex (0,4,9),true,(27711/50000)⟩⟩, .regular ⟨.polynomial 68,[14, 683, 692, 11, 633],⟨areaIndex (0,3,6),true,(224011/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[694, 684, 693, 1, 634],⟨areaIndex (0,4,6),true,(56863/250000)⟩⟩, .regular ⟨.polynomial 101,[10, 663, 8, 665, 563],⟨areaIndex (2,4,6),true,(167531/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 657, 2, 668, 552],⟨areaIndex (0,3,7),true,(41549/250000)⟩⟩, .regular ⟨.polynomial 10,[682, 669, 679, 12, 630],⟨areaIndex (3,4,7),true,(76317/500000)⟩⟩,
   .regular ⟨.polynomial 72,[634, 565, 17, 20, 698],⟨areaIndex (3,4,9),false,(295761/500000)⟩⟩, .regular ⟨.polynomial 73,[699, 653, 16, 21, 635],⟨areaIndex (2,4,7),true,(236049/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[47, 25, 678, 666, 539],⟨areaIndex (1,5,8),true,(98811/500000)⟩⟩, .regular ⟨.polynomial 94,[700, 49, 691, 14, 60],⟨areaIndex (2,6,9),true,(2581/15625)⟩⟩,
   .regular ⟨.polynomial 17,[684, 14, 680, 674, 33],⟨areaIndex (1,2,7),true,(271783/1000000)⟩⟩, .regular ⟨.polynomial 17,[685, 15, 681, 675, 621],⟨areaIndex (3,5,7),true,(1751/8000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1751/8000)⟩, ⟨areaIndex (1,2,7),true,(271783/1000000)⟩, ⟨areaIndex (2,6,9),true,(2581/15625)⟩,
   ⟨areaIndex (1,5,8),true,(98811/500000)⟩, ⟨areaIndex (2,4,7),true,(236049/1000000)⟩, ⟨areaIndex (3,4,9),false,(295761/500000)⟩,
   ⟨areaIndex (3,4,7),true,(76317/500000)⟩, ⟨areaIndex (0,3,7),true,(41549/250000)⟩, ⟨areaIndex (2,4,6),true,(167531/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(56863/250000)⟩, ⟨areaIndex (0,3,6),true,(224011/1000000)⟩, ⟨areaIndex (0,4,9),true,(27711/50000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 76,[687, 61, 52, 712, 57, 703, 648],⟨areaIndex (1,6,9),true,(11413/100000)⟩⟩, .regular ⟨.polynomial 22,[671, 23, 653, 26, 55, 700, 643],⟨areaIndex (2,8,9),true,(248401/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[684, 677, 68, 60, 683, 678, 574],⟨areaIndex (1,7,9),true,(214553/1000000)⟩⟩, .regular ⟨.polynomial 98,[16, 678, 69, 20, 15, 679, 575],⟨areaIndex (6,7,9),true,(66823/500000)⟩⟩,
   .regular ⟨.polynomial 77,[703, 58, 18, 28, 26, 674, 576],⟨areaIndex (0,8,9),true,(207057/1000000)⟩⟩, .regular ⟨.polynomial 78,[709, 19, 31, 704, 66, 42, 645],⟨areaIndex (2,3,8),true,(6769/15625)⟩⟩,
   .regular ⟨.polynomial 99,[695, 658, 21, 9, 63, 666, 638],⟨areaIndex (3,5,8),true,(188973/1000000)⟩⟩, .regular ⟨.polynomial 79,[711, 56, 33, 47, 68, 43, 647],⟨areaIndex (2,7,8),true,(229187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 666, 31, 676, 712, 670, 579],⟨areaIndex (0,7,9),true,(29457/125000)⟩⟩, .regular ⟨.polynomial 31,[676, 677, 683, 671, 27, 667, 580],⟨areaIndex (5,7,9),true,(14359/100000)⟩⟩,
   .regular ⟨.polynomial 80,[29, 662, 677, 8, 684, 24, 582],⟨areaIndex (4,8,9),true,(171359/1000000)⟩⟩, .regular ⟨.polynomial 81,[719, 705, 10],⟨areaIndex (0,1,9),true,(30013/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(30013/100000)⟩, ⟨areaIndex (4,8,9),true,(171359/1000000)⟩, ⟨areaIndex (5,7,9),true,(14359/100000)⟩,
   ⟨areaIndex (0,7,9),true,(29457/125000)⟩, ⟨areaIndex (2,7,8),true,(229187/1000000)⟩, ⟨areaIndex (3,5,8),true,(188973/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6769/15625)⟩, ⟨areaIndex (0,8,9),true,(207057/1000000)⟩, ⟨areaIndex (6,7,9),true,(66823/500000)⟩,
   ⟨areaIndex (1,7,9),true,(214553/1000000)⟩, ⟨areaIndex (2,8,9),true,(248401/1000000)⟩, ⟨areaIndex (1,6,9),true,(11413/100000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 82,[660, 715, 29],⟨areaIndex (0,3,6),false,(393523/1000000)⟩⟩, .regular ⟨.polynomial 35,[716, 707, 15],⟨areaIndex (0,2,9),true,(21949/62500)⟩⟩,
   .regular ⟨.polynomial 37,[21, 5, 676],⟨areaIndex (0,3,9),true,(123713/250000)⟩⟩, .regular ⟨.polynomial 84,[53, 10, 667],⟨areaIndex (0,5,9),true,(107473/250000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 702, 692],⟨areaIndex (1,2,3),true,(457783/1000000)⟩⟩, .regular ⟨.polynomial 41,[703, 14, 679],⟨areaIndex (1,3,9),true,(400553/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[694, 22, 24],⟨areaIndex (2,3,4),true,(481683/1000000)⟩⟩, .regular ⟨.polynomial 44,[689, 11, 48],⟨areaIndex (2,5,7),true,(430237/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[690, 18, 672],⟨areaIndex (2,5,9),true,(434401/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 683, 679],⟨areaIndex (3,4,9),true,(169317/500000)⟩⟩,
   .regular ⟨.polynomial 100,[687, 684, 18],⟨areaIndex (3,6,9),true,(159823/500000)⟩⟩, .regular ⟨.polynomial 50,[6],⟨areaIndex (1,2,5),true,(457783/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(457783/1000000)⟩, ⟨areaIndex (3,6,9),true,(159823/500000)⟩, ⟨areaIndex (3,4,9),true,(169317/500000)⟩,
   ⟨areaIndex (2,5,9),true,(434401/1000000)⟩, ⟨areaIndex (2,5,7),true,(430237/1000000)⟩, ⟨areaIndex (2,3,4),true,(481683/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(400553/1000000)⟩, ⟨areaIndex (1,2,3),true,(457783/1000000)⟩, ⟨areaIndex (0,5,9),true,(107473/250000)⟩,
   ⟨areaIndex (0,3,9),true,(123713/250000)⟩, ⟨areaIndex (0,2,9),true,(21949/62500)⟩, ⟨areaIndex (0,3,6),false,(393523/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[671, 697, 635, 726, 15, 692, 682],⟨areaIndex (7,8,9),true,(56021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[669, 27, 719, 728, 50, 10],⟨areaIndex (0,3,6),true,(224021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[670, 28, 720, 729, 725, 20, 40],⟨areaIndex (3,6,8),true,(195219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[669, 20, 65, 726, 15, 9, 708],⟨areaIndex (1,8,9),true,(37987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[670, 21, 66, 727, 59, 693, 41],⟨areaIndex (6,7,8),true,(143141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[671, 22, 67, 728, 723, 6, 41],⟨areaIndex (6,8,9),true,(45287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[667, 706, 716, 31, 57, 732, 729],⟨areaIndex (0,7,8),true,(31349/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[668, 707, 717, 32, 720, 12],⟨areaIndex (3,4,7),true,(152649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[664, 21, 4, 715, 741, 730, 16],⟨areaIndex (0,5,8),true,(16233/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[664, 685, 5, 36, 722, 700, 11],⟨areaIndex (3,4,8),true,(49503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[665, 686, 6, 37, 54, 66, 692],⟨areaIndex (4,7,8),true,(76063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[607, 35, 15, 711, 607],⟨areaIndex (3,5,7),false,(383763/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(383763/1000000)⟩, ⟨areaIndex (4,7,8),true,(76063/500000)⟩, ⟨areaIndex (3,4,8),true,(49503/250000)⟩,
   ⟨areaIndex (0,5,8),true,(16233/125000)⟩, ⟨areaIndex (3,4,7),true,(152649/1000000)⟩, ⟨areaIndex (0,7,8),true,(31349/250000)⟩,
   ⟨areaIndex (6,8,9),true,(45287/250000)⟩, ⟨areaIndex (6,7,8),true,(143141/1000000)⟩, ⟨areaIndex (1,8,9),true,(37987/100000)⟩,
   ⟨areaIndex (3,6,8),true,(195219/1000000)⟩, ⟨areaIndex (0,3,6),true,(224021/1000000)⟩, ⟨areaIndex (7,8,9),true,(56021/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[596, 701, 66, 712, 61, 10],⟨areaIndex (0,3,7),true,(166197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[597, 702, 67, 713, 31, 10],⟨areaIndex (3,7,8),true,(108959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[43, 696, 700, 6, 12, 47, 732],⟨areaIndex (0,6,7),true,(67369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[44, 697, 701, 7, 56, 47, 41],⟨areaIndex (2,6,7),true,(199971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[45, 698, 702, 8, 33, 700, 692],⟨areaIndex (5,7,8),true,(108089/1000000)⟩⟩, .support 55 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [20, 668] ⟨areaIndex (2,4,9),true,(274523/1000000)⟩,
   .regular ⟨.polynomial 56,[3, 707],⟨areaIndex (0,2,3),true,(183647/250000)⟩⟩, .regular ⟨.polynomial 58,[742, 654, 9],⟨areaIndex (0,3,4),true,(398533/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 35, 706],⟨areaIndex (0,3,9),true,(494853/1000000)⟩⟩, .regular ⟨.polynomial 60,[656, 14, 10],⟨areaIndex (0,4,7),true,(385043/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[722, 50, 14],⟨areaIndex (2,3,4),true,(240849/500000)⟩⟩, .regular ⟨.polynomial 63,[723, 7, 712],⟨areaIndex (2,3,6),true,(385971/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(385971/1000000)⟩, ⟨areaIndex (2,3,4),true,(240849/500000)⟩, ⟨areaIndex (0,4,7),true,(385043/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(494853/1000000)⟩, ⟨areaIndex (0,3,4),true,(398533/1000000)⟩, ⟨areaIndex (0,2,3),true,(183647/250000)⟩,
   ⟨areaIndex (2,4,9),true,(274523/1000000)⟩, ⟨areaIndex (5,7,8),true,(108089/1000000)⟩, ⟨areaIndex (2,6,7),true,(199971/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(67369/500000)⟩, ⟨areaIndex (3,7,8),true,(108959/1000000)⟩, ⟨areaIndex (0,3,7),true,(166197/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 64,[718, 40, 7],⟨areaIndex (2,5,7),true,(107569/250000)⟩⟩, .regular ⟨.polynomial 90,[17, 711, 707],⟨areaIndex (3,4,9),true,(338649/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 712, 25],⟨areaIndex (3,8,9),true,(314001/1000000)⟩⟩, .regular ⟨.polynomial 67,[707, 10, 22],⟨areaIndex (5,6,7),true,(34423/100000)⟩⟩,
   .regular ⟨.polynomial 91,[708, 704, 22],⟨areaIndex (5,6,9),true,(91787/250000)⟩⟩, .regular ⟨.polynomial 92,[757, 8, 39, 9, 701],⟨areaIndex (0,4,9),true,(277609/500000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 748, 757, 9, 698],⟨areaIndex (0,3,6),true,(22403/100000)⟩⟩, .regular ⟨.polynomial 4,[759, 749, 758, 1, 699],⟨areaIndex (0,4,6),true,(113817/500000)⟩⟩,
   .regular ⟨.polynomial 101,[9, 728, 8, 730, 628],⟨areaIndex (2,4,6),true,(84059/500000)⟩⟩, .regular ⟨.polynomial 71,[14, 722, 2, 733, 617],⟨areaIndex (0,3,7),true,(166207/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[747, 734, 744, 11, 695],⟨areaIndex (3,4,7),true,(152651/1000000)⟩⟩, .regular ⟨.polynomial 72,[699, 630, 15, 17, 763],⟨areaIndex (3,4,9),false,(118293/200000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(118293/200000)⟩, ⟨areaIndex (3,4,7),true,(152651/1000000)⟩, ⟨areaIndex (0,3,7),true,(166207/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(84059/500000)⟩, ⟨areaIndex (0,4,6),true,(113817/500000)⟩, ⟨areaIndex (0,3,6),true,(22403/100000)⟩,
   ⟨areaIndex (0,4,9),true,(277609/500000)⟩, ⟨areaIndex (5,6,9),true,(91787/250000)⟩, ⟨areaIndex (5,6,7),true,(34423/100000)⟩,
   ⟨areaIndex (3,8,9),true,(314001/1000000)⟩, ⟨areaIndex (3,4,9),true,(338649/1000000)⟩, ⟨areaIndex (2,5,7),true,(107569/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 73,[764, 718, 14, 18, 700],⟨areaIndex (2,4,7),true,(29513/125000)⟩⟩, .regular ⟨.polynomial 74,[37, 20, 743, 731, 604],⟨areaIndex (1,5,8),true,(197833/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[765, 39, 756, 14, 49],⟨areaIndex (2,6,9),true,(41689/250000)⟩⟩, .regular ⟨.polynomial 17,[749, 14, 745, 739, 27],⟨areaIndex (1,2,7),true,(272453/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[750, 15, 746, 740, 686],⟨areaIndex (3,5,7),true,(219007/1000000)⟩⟩, .regular ⟨.polynomial 76,[752, 51, 42, 777, 47, 768, 713],⟨areaIndex (1,6,9),true,(22889/200000)⟩⟩,
   .regular ⟨.polynomial 22,[736, 21, 718, 23, 45, 765, 708],⟨areaIndex (2,8,9),true,(248423/1000000)⟩⟩, .regular ⟨.polynomial 26,[749, 742, 57, 50, 748, 743, 639],⟨areaIndex (1,7,9),true,(26849/125000)⟩⟩,
   .regular ⟨.polynomial 98,[16, 743, 58, 20, 15, 744, 640],⟨areaIndex (6,7,9),true,(67023/500000)⟩⟩, .regular ⟨.polynomial 78,[773, 18, 27, 768, 55, 35, 709],⟨areaIndex (2,3,8),true,(27129/62500)⟩⟩,
   .regular ⟨.polynomial 99,[759, 722, 20, 8, 52, 730, 702],⟨areaIndex (3,5,8),true,(37821/200000)⟩⟩, .regular ⟨.polynomial 79,[775, 46, 29, 40, 57, 36, 711],⟨areaIndex (2,7,8),true,(229669/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(229669/1000000)⟩, ⟨areaIndex (3,5,8),true,(37821/200000)⟩, ⟨areaIndex (2,3,8),true,(27129/62500)⟩,
   ⟨areaIndex (6,7,9),true,(67023/500000)⟩, ⟨areaIndex (1,7,9),true,(26849/125000)⟩, ⟨areaIndex (2,8,9),true,(248423/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(22889/200000)⟩, ⟨areaIndex (3,5,7),true,(219007/1000000)⟩, ⟨areaIndex (1,2,7),true,(272453/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(41689/250000)⟩, ⟨areaIndex (1,5,8),true,(197833/1000000)⟩, ⟨areaIndex (2,4,7),true,(29513/125000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 30,[29, 730, 28, 740, 776, 734, 643],⟨areaIndex (0,7,9),true,(9427/40000)⟩⟩, .regular ⟨.polynomial 81,[781, 767, 7],⟨areaIndex (0,1,9),true,(60089/200000)⟩⟩,
   .regular ⟨.polynomial 82,[722, 777, 26],⟨areaIndex (0,3,6),false,(195827/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 2, 737],⟨areaIndex (0,3,9),true,(247441/500000)⟩⟩,
   .regular ⟨.polynomial 41,[762, 8, 738],⟨areaIndex (1,3,9),true,(50099/125000)⟩⟩, .regular ⟨.polynomial 85,[753, 16, 18],⟨areaIndex (2,3,4),true,(96351/200000)⟩⟩,
   .regular ⟨.polynomial 44,[748, 6, 37],⟨areaIndex (2,5,7),true,(215379/500000)⟩⟩, .regular ⟨.polynomial 45,[749, 12, 731],⟨areaIndex (2,5,9),true,(434423/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 742, 738],⟨areaIndex (3,4,9),true,(338651/1000000)⟩⟩, .regular ⟨.polynomial 100,[746, 743, 12],⟨areaIndex (3,6,9),true,(160023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[729, 755, 693, 784, 9, 750, 740],⟨areaIndex (7,8,9),true,(28011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[727, 20, 777, 786, 40, 7],⟨areaIndex (0,3,6),true,(44807/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(44807/200000)⟩, ⟨areaIndex (7,8,9),true,(28011/250000)⟩, ⟨areaIndex (3,6,9),true,(160023/500000)⟩,
   ⟨areaIndex (3,4,9),true,(338651/1000000)⟩, ⟨areaIndex (2,5,9),true,(434423/1000000)⟩, ⟨areaIndex (2,5,7),true,(215379/500000)⟩,
   ⟨areaIndex (2,3,4),true,(96351/200000)⟩, ⟨areaIndex (1,3,9),true,(50099/125000)⟩, ⟨areaIndex (0,3,9),true,(247441/500000)⟩,
   ⟨areaIndex (0,3,6),false,(195827/500000)⟩, ⟨areaIndex (0,1,9),true,(60089/200000)⟩, ⟨areaIndex (0,7,9),true,(9427/40000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[728, 21, 778, 787, 783, 14, 33],⟨areaIndex (3,6,8),true,(9771/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[727, 14, 52, 784, 11, 8, 766],⟨areaIndex (1,8,9),true,(190063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[723, 762, 772, 22, 775, 8],⟨areaIndex (3,4,7),true,(152659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[718, 739, 1, 25, 776, 754, 6],⟨areaIndex (3,4,8),true,(24759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[660, 23, 9, 764, 660],⟨areaIndex (3,5,7),false,(191621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[649, 754, 49, 765, 46, 5],⟨areaIndex (0,3,7),true,(2597/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[650, 755, 50, 766, 20, 5],⟨areaIndex (3,7,8),true,(109141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,6, false⟩,[31, 749, 753, 4, 7, 35, 785],⟨areaIndex (0,6,7),true,(33693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[32, 750, 754, 5, 44, 35, 29],⟨areaIndex (2,6,7),true,(100719/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[33, 751, 755, 6, 22, 753, 745],⟨areaIndex (5,7,8),true,(108111/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 759],⟨areaIndex (0,2,3),true,(367311/500000)⟩⟩, .regular ⟨.polynomial 58,[794, 706, 7],⟨areaIndex (0,3,4),true,(398593/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(398593/1000000)⟩, ⟨areaIndex (0,2,3),true,(367311/500000)⟩, ⟨areaIndex (5,7,8),true,(108111/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(100719/500000)⟩, ⟨areaIndex (0,6,7),true,(33693/250000)⟩, ⟨areaIndex (3,7,8),true,(109141/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2597/15625)⟩, ⟨areaIndex (3,5,7),false,(191621/500000)⟩, ⟨areaIndex (3,4,8),true,(24759/125000)⟩,
   ⟨areaIndex (3,4,7),true,(152659/1000000)⟩, ⟨areaIndex (1,8,9),true,(190063/500000)⟩, ⟨areaIndex (3,6,8),true,(9771/50000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 59,[6, 23, 758],⟨areaIndex (0,3,9),true,(494883/1000000)⟩⟩, .regular ⟨.polynomial 88,[773, 36, 10],⟨areaIndex (2,3,4),true,(481763/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[774, 5, 763],⟨areaIndex (2,3,6),true,(193719/500000)⟩⟩, .regular ⟨.polynomial 64,[769, 27, 5],⟨areaIndex (2,5,7),true,(21539/50000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 762, 17],⟨areaIndex (3,8,9),true,(62837/200000)⟩⟩, .regular ⟨.polynomial 68,[6, 795, 804, 4, 745],⟨areaIndex (0,3,6),true,(112021/500000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 767, 0, 778, 662],⟨areaIndex (0,3,7),true,(33243/200000)⟩⟩, .regular ⟨.polynomial 94,[806, 21, 797, 4, 28],⟨areaIndex (2,6,9),true,(33599/200000)⟩⟩,
   .regular ⟨.polynomial 17,[790, 4, 786, 780, 15],⟨areaIndex (1,2,7),true,(136473/500000)⟩⟩, .regular ⟨.polynomial 22,[775, 8, 757, 10, 25, 804, 747],⟨areaIndex (2,8,9),true,(62109/250000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 764, 10, 774, 810, 768, 677],⟨areaIndex (0,7,9),true,(235687/1000000)⟩⟩, .regular ⟨.polynomial 80,[9, 759, 774, 1, 781, 6, 679],⟨areaIndex (4,8,9),true,(171517/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(171517/1000000)⟩, ⟨areaIndex (0,7,9),true,(235687/1000000)⟩, ⟨areaIndex (2,8,9),true,(62109/250000)⟩,
   ⟨areaIndex (1,2,7),true,(136473/500000)⟩, ⟨areaIndex (2,6,9),true,(33599/200000)⟩, ⟨areaIndex (0,3,7),true,(33243/200000)⟩,
   ⟨areaIndex (0,3,6),true,(112021/500000)⟩, ⟨areaIndex (3,8,9),true,(62837/200000)⟩, ⟨areaIndex (2,5,7),true,(21539/50000)⟩,
   ⟨areaIndex (2,3,6),true,(193719/500000)⟩, ⟨areaIndex (2,3,4),true,(481763/1000000)⟩, ⟨areaIndex (0,3,9),true,(494883/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 35,[811, 802, 4],⟨areaIndex (0,2,9),true,(70799/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 2, 771],⟨areaIndex (0,3,9),true,(247451/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 796, 786],⟨areaIndex (1,2,3),true,(229473/500000)⟩⟩, .regular ⟨.polynomial 102,[794, 25, 3],⟨areaIndex (1,4,9),true,(644643/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(644643/1000000)⟩, ⟨areaIndex (1,2,3),true,(229473/500000)⟩, ⟨areaIndex (0,3,9),true,(247451/500000)⟩,
   ⟨areaIndex (0,2,9),true,(70799/200000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(367311/500000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(70799/200000)⟩,
   ⟨areaIndex (0,3,9),true,(247451/500000)⟩, ⟨areaIndex (1,2,3),true,(229473/500000)⟩, ⟨areaIndex (1,4,9),true,(644643/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩]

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
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hsub : exported.all (state61.contains) = true := by decide +kernel
  intro e he
  exact hb62 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhpStage0
