module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((124351/1000000),(454817/1000000)), ((53103/500000),(131951/500000)), ((552639/1000000),(850241/1000000)), ((75801/125000),(2301/3125)), ((468293/1000000),(746013/1000000)), ((334767/500000),(492007/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((151101/250000),(41297/50000)), ((115689/500000),(488877/1000000)), ((258161/1000000),(667/1250)), ((91083/125000),(437669/500000)), ((101407/125000),(1)), ((31109/250000),(433281/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(310417683/625000000)⟩, ⟨areaIndex (4,5,9),false,(368558097137/500000000000)⟩, ⟨areaIndex (3,4,5),false,(188779408319/500000000000)⟩,
   ⟨areaIndex (2,7,9),false,(212263074057/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(133061585291/250000000000)⟩, ⟨areaIndex (2,4,5),false,(97557101281/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(423564317767/500000000000)⟩, ⟨areaIndex (2,3,4),false,(1592083271/3125000000)⟩, ⟨areaIndex (1,8,9),false,(95432897499/125000000000)⟩,
   ⟨areaIndex (1,4,9),false,(212184335517/250000000000)⟩, ⟨areaIndex (1,4,5),false,(369152986777/500000000000)⟩, ⟨areaIndex (1,3,9),false,(68362280987/125000000000)⟩,
   ⟨areaIndex (1,2,4),false,(148807/200000)⟩, ⟨areaIndex (1,2,3),false,(342404907/625000000)⟩, ⟨areaIndex (0,4,9),false,(175121839019/200000000000)⟩,
   ⟨areaIndex (0,4,5),false,(641319773619/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(859663/1000000)⟩, ⟨areaIndex (0,3,4),false,(649905081299/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(98359969617/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(117410338789/250000000000)⟩, ⟨areaIndex (2,3,8),true,(18821101719/62500000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(307930843317/500000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(58131200091/500000000000)⟩,
   ⟨areaIndex (1,5,9),true,(99827755577/250000000000)⟩, ⟨areaIndex (1,5,7),true,(18064923939/62500000000)⟩, ⟨areaIndex (1,3,8),true,(21036047571/62500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(163218730587/250000000000)⟩, ⟨areaIndex (1,3,4),true,(1190968839/3125000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(96659619279/500000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(36834951547/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(128652311679/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(257138502659/500000000000)⟩, ⟨areaIndex (0,2,3),true,(390754498423/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(87774172871/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (310417683/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (368558097137/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (188779408319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (212263074057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (133061585291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (97557101281/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (423564317767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1592083271/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (95432897499/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (212184335517/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (369152986777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (68362280987/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (148807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (342404907/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (175121839019/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (641319773619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (859663/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (649905081299/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (98359969617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (117410338789/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (18821101719/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (307930843317/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (58131200091/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (99827755577/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (18064923939/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (21036047571/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (163218730587/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1190968839/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (96659619279/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (36834951547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (128652311679/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (257138502659/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (390754498423/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (87774172871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (5,8,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 4 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 5 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 1 3 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 8 0 2 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 0 2 4 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (5,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(1,4,7),(4,7,8)]), ((1023/1000),[(1,4,7)]), ((1023/1000),[(1,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 18],⟨areaIndex (4,7,8),false,(137267/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 38, 19],⟨areaIndex (1,8,9),true,(151131/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 34, 29],⟨areaIndex (2,3,4),true,(284359/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 23, 21],⟨areaIndex (5,7,8),false,(310669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 36, 56, 39, 11],⟨areaIndex (0,2,7),true,(165207/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 37, 40, 38, 12],⟨areaIndex (2,5,7),true,(198151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 41, 48, 3, 19],⟨areaIndex (3,4,7),true,(56483/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 42, 49, 43, 20],⟨areaIndex (3,5,7),true,(107687/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 42, 49, 43, 21],⟨areaIndex (3,7,8),true,(21651/200000)⟩⟩, .regular ⟨.polynomial 9,[61, 31, 58, 42, 24],⟨areaIndex (2,4,8),true,(142681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 31, 61, 41, 15],⟨areaIndex (0,4,9),true,(139261/250000)⟩⟩, .regular ⟨.polynomial 10,[63, 32, 62, 42, 25],⟨areaIndex (2,4,5),true,(49651/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(49651/100000)⟩, ⟨areaIndex (0,4,9),true,(139261/250000)⟩, ⟨areaIndex (2,4,8),true,(142681/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(21651/200000)⟩, ⟨areaIndex (3,5,7),true,(107687/500000)⟩, ⟨areaIndex (3,4,7),true,(56483/500000)⟩,
   ⟨areaIndex (2,5,7),true,(198151/1000000)⟩, ⟨areaIndex (0,2,7),true,(165207/1000000)⟩, ⟨areaIndex (5,7,8),false,(310669/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(284359/1000000)⟩, ⟨areaIndex (1,8,9),true,(151131/500000)⟩, ⟨areaIndex (4,7,8),false,(137267/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 34, 61, 35, 11],⟨areaIndex (0,4,5),true,(45419/125000)⟩⟩, .regular ⟨.polynomial 12,[62, 34, 2, 35, 28],⟨areaIndex (4,8,9),true,(90709/500000)⟩⟩,
   .regular ⟨.polynomial 13,[68, 2, 1, 60, 24],⟨areaIndex (0,2,5),true,(157683/1000000)⟩⟩, .regular ⟨.polynomial 14,[69, 43, 2, 58, 25],⟨areaIndex (0,3,5),true,(356451/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 38, 4, 40, 18],⟨areaIndex (2,5,8),true,(136999/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 35, 47, 37, 20],⟨areaIndex (5,7,8),true,(127563/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 36, 9, 38, 14],⟨areaIndex (3,7,9),true,(96879/1000000)⟩⟩, .regular ⟨.polynomial 18,[68, 1, 67, 41, 18],⟨areaIndex (0,5,8),true,(186249/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 41, 59, 51, 29],⟨areaIndex (2,5,9),true,(207307/1000000)⟩⟩, .regular ⟨.polynomial 20,[60, 39, 19, 41, 21],⟨areaIndex (1,7,9),true,(131367/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[43, 40, 8, 42, 22],⟨areaIndex (4,7,9),true,(2049/12500)⟩⟩, .regular ⟨.polynomial 22,[43, 67, 0, 66, 44, 65, 34],⟨areaIndex (4,5,7),true,(189253/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(189253/500000)⟩, ⟨areaIndex (4,7,9),true,(2049/12500)⟩, ⟨areaIndex (1,7,9),true,(131367/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(207307/1000000)⟩, ⟨areaIndex (0,5,8),true,(186249/1000000)⟩, ⟨areaIndex (3,7,9),true,(96879/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(127563/1000000)⟩, ⟨areaIndex (2,5,8),true,(136999/500000)⟩, ⟨areaIndex (0,3,5),true,(356451/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(157683/1000000)⟩, ⟨areaIndex (4,8,9),true,(90709/500000)⟩, ⟨areaIndex (0,4,5),true,(45419/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[42, 67, 43, 66, 44, 65, 35],⟨areaIndex (5,7,8),true,(2157/10000)⟩⟩, .regular ⟨.polynomial 24,[72, 1, 68, 57, 71, 18, 31],⟨areaIndex (1,4,7),true,(222113/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 48, 69, 75, 80, 52, 42],⟨areaIndex (1,4,8),true,(99681/1000000)⟩⟩, .regular ⟨.polynomial 26,[70, 4, 67, 52, 69, 48, 36],⟨areaIndex (3,5,7),true,(14613/62500)⟩⟩,
   .regular ⟨.polynomial 27,[80, 3, 60, 8, 23, 50, 32],⟨areaIndex (0,4,7),true,(269827/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 49, 16, 58, 14, 6, 34],⟨areaIndex (0,7,9),true,(137697/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 10, 52],⟨areaIndex (0,4,5),true,(372249/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 1, 8],⟨areaIndex (0,4,9),true,(142861/250000)⟩⟩,
   .regular ⟨.polynomial 31,[67, 64, 25],⟨areaIndex (2,3,4),true,(149483/500000)⟩⟩, .regular ⟨.polynomial 32,[23, 16, 55],⟨areaIndex (2,4,5),true,(509679/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[66, 24, 33],⟨areaIndex (2,7,8),true,(49207/500000)⟩⟩, .regular ⟨.polynomial 34,[67, 64, 12],⟨areaIndex (2,4,9),true,(2187/6250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(2187/6250)⟩, ⟨areaIndex (2,7,8),true,(49207/500000)⟩, ⟨areaIndex (2,4,5),true,(509679/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(149483/500000)⟩, ⟨areaIndex (0,4,9),true,(142861/250000)⟩, ⟨areaIndex (0,4,5),true,(372249/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(137697/1000000)⟩, ⟨areaIndex (0,4,7),true,(269827/1000000)⟩, ⟨areaIndex (3,5,7),true,(14613/62500)⟩,
   ⟨areaIndex (1,4,8),true,(99681/1000000)⟩, ⟨areaIndex (1,4,7),true,(222113/1000000)⟩, ⟨areaIndex (5,7,8),true,(2157/10000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[1, 65, 54],⟨areaIndex (2,8,9),true,(142207/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 57, 55],⟨areaIndex (5,8,9),true,(4017/10000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(4063/6250)⟩⟩, .regular ⟨.polynomial 38,[60],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .support 39 ⟨areaIndex (1,4,7), areaIndex (4,7,8), areaIndex (1,7,8), (1023/1000)⟩ [14, 39] ⟨areaIndex (1,7,8),true,(192309/1000000)⟩, .regular ⟨.polynomial 40,[10],⟨areaIndex (0,2,5),true,(372249/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[70],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,3,4),false,(490321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[59, 66, 24, 93, 96, 10],⟨areaIndex (2,4,8),true,(148487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[60, 67, 25, 94, 3, 6],⟨areaIndex (2,5,8),false,(407559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[61, 68, 26, 95, 14, 67],⟨areaIndex (4,8,9),true,(91753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[58, 28, 25, 89, 20, 73, 0],⟨areaIndex (4,7,8),true,(54787/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(54787/500000)⟩, ⟨areaIndex (4,8,9),true,(91753/500000)⟩, ⟨areaIndex (2,5,8),false,(407559/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148487/1000000)⟩, ⟨areaIndex (2,3,4),false,(490321/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(372249/1000000)⟩, ⟨areaIndex (1,7,8),true,(192309/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(4063/6250)⟩, ⟨areaIndex (5,8,9),true,(4017/10000)⟩, ⟨areaIndex (2,8,9),true,(142207/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[56, 66, 26, 7, 92, 74, 73],⟨areaIndex (3,4,7),true,(25619/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 0, 81, 84, 7, 33, 18],⟨areaIndex (0,5,7),true,(181787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 1, 82, 85, 11, 52],⟨areaIndex (4,5,7),false,(475089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 73, 34, 6, 18, 79],⟨areaIndex (3,4,8),true,(106497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[13, 74, 35, 7, 16, 73],⟨areaIndex (4,8,9),true,(104289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[14, 75, 36, 8, 32, 54],⟨areaIndex (5,8,9),false,(433641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 29, 6, 76, 23, 4],⟨areaIndex (0,5,8),true,(240179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[56, 17, 2, 77, 16, 19],⟨areaIndex (2,4,8),false,(33929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[57, 18, 3, 78, 22, 35],⟨areaIndex (2,5,8),true,(30391/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,4, false⟩,[3, 75, 77, 32, 26, 106, 71],⟨areaIndex (0,4,7),false,(400259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,5, false⟩,[4, 76, 78, 33, 12, 18],⟨areaIndex (2,5,7),false,(67409/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,9, false⟩,[5, 77, 79, 34, 38, 22],⟨areaIndex (2,7,9),true,(6591/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6591/62500)⟩, ⟨areaIndex (2,5,7),false,(67409/250000)⟩, ⟨areaIndex (0,4,7),false,(400259/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30391/100000)⟩, ⟨areaIndex (2,4,8),false,(33929/200000)⟩, ⟨areaIndex (0,5,8),true,(240179/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(433641/1000000)⟩, ⟨areaIndex (4,8,9),true,(104289/500000)⟩, ⟨areaIndex (3,4,8),true,(106497/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(475089/1000000)⟩, ⟨areaIndex (0,5,7),true,(181787/500000)⟩, ⟨areaIndex (3,4,7),true,(25619/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[6, 78, 80, 35, 81, 7],⟨areaIndex (4,7,9),true,(193569/1000000)⟩⟩, .regular ⟨.polynomial 43,[110, 6, 83],⟨areaIndex (0,4,5),true,(426179/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 5, 84],⟨areaIndex (2,4,5),true,(545397/1000000)⟩⟩, .regular ⟨.polynomial 45,[95, 3, 2],⟨areaIndex (2,4,9),true,(15681/40000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 88, 86],⟨areaIndex (3,4,5),true,(292497/1000000)⟩⟩, .regular ⟨.polynomial 47,[121, 1, 117, 110, 77],⟨areaIndex (0,2,9),true,(56641/500000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 2, 0, 3, 26],⟨areaIndex (0,2,4),true,(135761/200000)⟩⟩, .regular ⟨.polynomial 5,[103, 99, 102, 4, 8],⟨areaIndex (2,3,4),true,(400529/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 40, 103, 3, 25],⟨areaIndex (3,4,7),true,(167613/1000000)⟩⟩, .regular ⟨.polynomial 50,[2, 4, 7, 1, 30],⟨areaIndex (0,3,4),true,(71/125)⟩⟩,
   .regular ⟨.polynomial 51,[3, 1, 0, 102, 12],⟨areaIndex (2,3,4),true,(416231/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 19, 120, 0, 15],⟨areaIndex (0,3,4),true,(163577/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(163577/250000)⟩, ⟨areaIndex (2,3,4),true,(416231/1000000)⟩, ⟨areaIndex (0,3,4),true,(71/125)⟩,
   ⟨areaIndex (3,4,7),true,(167613/1000000)⟩, ⟨areaIndex (2,3,4),true,(400529/1000000)⟩, ⟨areaIndex (0,2,4),true,(135761/200000)⟩,
   ⟨areaIndex (0,2,9),true,(56641/500000)⟩, ⟨areaIndex (3,4,5),true,(292497/1000000)⟩, ⟨areaIndex (2,4,9),true,(15681/40000)⟩,
   ⟨areaIndex (2,4,5),true,(545397/1000000)⟩, ⟨areaIndex (0,4,5),true,(426179/1000000)⟩, ⟨areaIndex (4,7,9),true,(193569/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  exact false_of_endpoints (l := 0) (u := 89)
    (index := areaIndex (0,3,4)) (low := (163577/250000))
    (high := (649905081299/1000000000000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmmStage0
