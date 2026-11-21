module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmpStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(188779408319/500000000000)⟩, ⟨areaIndex (2,4,9),false,(241953259613/500000000000)⟩, ⟨areaIndex (2,3,5),false,(423564317767/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1592083271/3125000000)⟩, ⟨areaIndex (1,5,9),false,(462761425501/500000000000)⟩, ⟨areaIndex (1,4,9),false,(212184335517/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(369152986777/500000000000)⟩, ⟨areaIndex (1,3,4),false,(84277693313/125000000000)⟩, ⟨areaIndex (1,2,4),false,(148807/200000)⟩,
   ⟨areaIndex (1,2,3),false,(342404907/625000000)⟩, ⟨areaIndex (0,5,9),false,(859663/1000000)⟩, ⟨areaIndex (0,4,5),false,(641319773619/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(152971/250000)⟩, ⟨areaIndex (0,3,5),false,(859663/1000000)⟩, ⟨areaIndex (0,3,4),false,(649905081299/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(98359969617/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(117410338789/250000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(307930843317/500000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(89563763877/500000000000)⟩, ⟨areaIndex (1,5,7),true,(18064923939/62500000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(163218730587/250000000000)⟩, ⟨areaIndex (1,3,4),true,(1190968839/3125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(288737/1000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(32443953417/250000000000)⟩, ⟨areaIndex (0,4,9),true,(56546017237/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(335178102461/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(257138502659/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(390754498423/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(151231880537/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(87774172871/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (188779408319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (241953259613/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (462761425501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (84277693313/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (859663/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (152971/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (117410338789/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (307930843317/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (89563763877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (288737/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (32443953417/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (56546017237/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (335178102461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (151231880537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (87774172871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 7 0 1 2 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 8 0 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 9 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 0 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 8 1 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 3 0 4 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 9 0 1 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (0,2,3) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 8 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 7 0 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 9 0 1 3 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 0 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,5,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,2,3) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 0 1 3 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 3 7 0 2 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 4 5 0 2 3 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 41, 15],⟨areaIndex (0,5,9),true,(12631/40000)⟩⟩, .regular ⟨.polynomial 1,[34, 32, 18],⟨areaIndex (1,4,5),true,(365127/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 27, 24],⟨areaIndex (2,3,4),true,(284359/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 22, 20],⟨areaIndex (3,4,8),false,(191559/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 29, 43, 32, 7],⟨areaIndex (1,2,7),true,(25909/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 33, 40, 2, 14],⟨areaIndex (3,4,7),true,(56483/500000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 23, 50, 32, 17],⟨areaIndex (2,4,8),true,(142681/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 24, 51, 30, 3],⟨areaIndex (0,4,5),true,(298177/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 24, 51, 25, 19],⟨areaIndex (4,8,9),true,(53029/500000)⟩⟩, .regular ⟨.polynomial 9,[58, 32, 1, 45, 15],⟨areaIndex (0,3,5),true,(149409/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 27, 2, 29, 10],⟨areaIndex (0,5,8),true,(147051/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 28, 9, 30, 11],⟨areaIndex (1,5,8),true,(250753/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(250753/1000000)⟩, ⟨areaIndex (0,5,8),true,(147051/1000000)⟩, ⟨areaIndex (0,3,5),true,(149409/500000)⟩,
   ⟨areaIndex (4,8,9),true,(53029/500000)⟩, ⟨areaIndex (0,4,5),true,(298177/1000000)⟩, ⟨areaIndex (2,4,8),true,(142681/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56483/500000)⟩, ⟨areaIndex (1,2,7),true,(25909/250000)⟩, ⟨areaIndex (3,4,8),false,(191559/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(284359/1000000)⟩, ⟨areaIndex (1,4,5),true,(365127/1000000)⟩, ⟨areaIndex (0,5,9),true,(12631/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 29, 38, 31, 12],⟨areaIndex (2,5,8),true,(13369/50000)⟩⟩, .regular ⟨.polynomial 13,[28, 60, 54, 39, 12, 38, 14],⟨areaIndex (0,5,7),true,(124891/500000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 8, 61, 49, 64, 42, 22],⟨areaIndex (0,3,7),true,(12163/125000)⟩⟩, .regular ⟨.polynomial 15,[66, 32, 51, 59, 64, 36, 28],⟨areaIndex (1,4,8),true,(99681/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 5, 59, 35, 61, 33, 30],⟨areaIndex (5,8,9),true,(125699/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 32, 40, 41, 43, 35, 19],⟨areaIndex (4,7,9),true,(22681/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 59, 36],⟨areaIndex (0,3,9),true,(35413/125000)⟩⟩, .regular ⟨.polynomial 19,[63, 8, 36],⟨areaIndex (0,4,5),true,(333051/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 61, 35],⟨areaIndex (0,5,9),true,(217891/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 56, 49],⟨areaIndex (1,2,3),true,(72409/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 10, 39],⟨areaIndex (1,4,5),true,(221717/500000)⟩⟩, .regular ⟨.polynomial 23,[51, 48, 17],⟨areaIndex (2,3,4),true,(149483/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(149483/500000)⟩, ⟨areaIndex (1,4,5),true,(221717/500000)⟩, ⟨areaIndex (1,2,3),true,(72409/250000)⟩,
   ⟨areaIndex (0,5,9),true,(217891/500000)⟩, ⟨areaIndex (0,4,5),true,(333051/1000000)⟩, ⟨areaIndex (0,3,9),true,(35413/125000)⟩,
   ⟨areaIndex (4,7,9),true,(22681/200000)⟩, ⟨areaIndex (5,8,9),true,(125699/1000000)⟩, ⟨areaIndex (1,4,8),true,(99681/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(12163/125000)⟩, ⟨areaIndex (0,5,7),true,(124891/500000)⟩, ⟨areaIndex (2,5,8),true,(13369/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 11, 41],⟨areaIndex (2,4,5),true,(503061/1000000)⟩⟩, .regular ⟨.polynomial 25,[50, 49, 7],⟨areaIndex (2,4,9),true,(59881/200000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 17, 9],⟨areaIndex (4,5,9),true,(324757/1000000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(140119/200000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(675243/1000000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (1,2,5),true,(72409/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(333051/1000000)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (2,3,4),false,(496939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 51, 74, 18, 85, 11, 71],⟨areaIndex (1,2,7),true,(61443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 51, 23, 78, 82, 10, 63],⟨areaIndex (2,3,8),true,(35823/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[46, 52, 24, 79, 82, 10],⟨areaIndex (2,4,8),true,(147527/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(147527/1000000)⟩, ⟨areaIndex (2,3,8),true,(35823/100000)⟩, ⟨areaIndex (1,2,7),true,(61443/500000)⟩,
   ⟨areaIndex (2,3,4),false,(496939/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(333051/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(72409/250000)⟩, ⟨areaIndex (2,5,9),false,(675243/1000000)⟩, ⟨areaIndex (2,4,5),false,(140119/200000)⟩,
   ⟨areaIndex (4,5,9),true,(324757/1000000)⟩, ⟨areaIndex (2,4,9),true,(59881/200000)⟩, ⟨areaIndex (2,4,5),true,(503061/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[47, 53, 25, 80, 5, 8],⟨areaIndex (2,5,8),false,(449107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[46, 65, 72, 3, 21, 1, 58],⟨areaIndex (4,7,8),true,(10339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[47, 66, 73, 4, 26, 25, 57],⟨areaIndex (5,7,8),true,(149381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[43, 54, 69, 71, 76, 62, 59],⟨areaIndex (3,4,7),true,(879/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 0, 65, 68, 10, 76, 17],⟨areaIndex (1,5,7),true,(386397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 1, 66, 69, 70, 16],⟨areaIndex (2,5,7),true,(209401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 2, 67, 70, 10, 65],⟨areaIndex (3,5,7),false,(398923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 60, 30, 7, 12, 23],⟨areaIndex (0,5,8),true,(85659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[16, 61, 31, 8, 20, 67],⟨areaIndex (3,4,8),true,(24609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[46, 27, 69, 70, 14, 25, 24],⟨areaIndex (0,5,7),true,(176397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[17, 61, 70, 4, 22, 69, 66],⟨areaIndex (3,4,7),true,(18373/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[47, 64, 66, 2, 98, 97, 96],⟨areaIndex (0,1,8),true,(31919/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31919/250000)⟩, ⟨areaIndex (3,4,7),true,(18373/125000)⟩, ⟨areaIndex (0,5,7),true,(176397/500000)⟩,
   ⟨areaIndex (3,4,8),true,(24609/250000)⟩, ⟨areaIndex (0,5,8),true,(85659/500000)⟩, ⟨areaIndex (3,5,7),false,(398923/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(209401/1000000)⟩, ⟨areaIndex (1,5,7),true,(386397/1000000)⟩, ⟨areaIndex (3,4,7),true,(879/6250)⟩,
   ⟨areaIndex (5,7,8),true,(149381/1000000)⟩, ⟨areaIndex (4,7,8),true,(10339/100000)⟩, ⟨areaIndex (2,5,8),false,(449107/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[48, 65, 67, 3, 96, 95, 17],⟨areaIndex (0,2,8),true,(391903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[49, 66, 68, 4, 85, 26],⟨areaIndex (1,5,8),true,(270041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[50, 67, 69, 5, 26, 22],⟨areaIndex (2,4,8),false,(140907/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[51, 68, 70, 6, 80, 26],⟨areaIndex (2,5,8),true,(68903/250000)⟩⟩,
   .regular ⟨.polynomial 33,[96, 8, 69],⟨areaIndex (0,4,5),true,(178659/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 94, 68],⟨areaIndex (0,5,9),true,(269397/500000)⟩⟩,
   .regular ⟨.polynomial 1,[38, 4, 71],⟨areaIndex (1,4,5),true,(231361/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 85, 70],⟨areaIndex (1,5,9),true,(572397/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[84, 81, 9],⟨areaIndex (2,3,4),true,(41623/125000)⟩⟩, .regular ⟨.polynomial 35,[21, 5, 74],⟨areaIndex (2,4,5),true,(516139/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 77, 75],⟨areaIndex (3,4,5),true,(71109/250000)⟩⟩, .regular ⟨.polynomial 36,[76, 21, 20],⟨areaIndex (4,5,7),true,(345771/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(345771/1000000)⟩, ⟨areaIndex (3,4,5),true,(71109/250000)⟩, ⟨areaIndex (2,4,5),true,(516139/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(41623/125000)⟩, ⟨areaIndex (1,5,9),true,(572397/1000000)⟩, ⟨areaIndex (1,4,5),true,(231361/500000)⟩,
   ⟨areaIndex (0,5,9),true,(269397/500000)⟩, ⟨areaIndex (0,4,5),true,(178659/500000)⟩, ⟨areaIndex (2,5,8),true,(68903/250000)⟩,
   ⟨areaIndex (2,4,8),false,(140907/500000)⟩, ⟨areaIndex (1,5,8),true,(270041/1000000)⟩, ⟨areaIndex (0,2,8),true,(391903/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[89, 85, 88, 2, 27],⟨areaIndex (2,5,7),true,(211849/1000000)⟩⟩, .regular ⟨.polynomial 38,[97, 81, 95, 2, 68],⟨areaIndex (3,5,9),true,(103879/500000)⟩⟩,
   .regular ⟨.polynomial 6,[109, 79, 106, 4, 73],⟨areaIndex (2,4,8),true,(9339/62500)⟩⟩, .regular ⟨.polynomial 39,[32, 4, 10, 92, 35],⟨areaIndex (0,3,5),true,(224659/500000)⟩⟩,
   .regular ⟨.polynomial 11,[100, 81, 9, 83, 64],⟨areaIndex (1,5,8),true,(34349/125000)⟩⟩, .regular ⟨.polynomial 12,[94, 82, 7, 84, 65],⟨areaIndex (2,5,8),true,(278833/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[101, 5, 25, 94, 23],⟨areaIndex (1,2,7),true,(139467/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 84, 111, 1, 16],⟨areaIndex (0,5,8),true,(110673/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 85, 5, 87, 31],⟨areaIndex (3,4,8),true,(105123/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 13, 10, 107, 11, 103, 37],⟨areaIndex (1,4,9),true,(15649/31250)⟩⟩,
   .regular ⟨.polynomial 14,[122, 23, 117, 105, 120, 98, 78],⟨areaIndex (0,3,7),true,(25389/250000)⟩⟩, .regular ⟨.polynomial 44,[119, 11, 7, 96, 40, 24, 39],⟨areaIndex (0,4,7),true,(313247/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(313247/1000000)⟩, ⟨areaIndex (0,3,7),true,(25389/250000)⟩, ⟨areaIndex (1,4,9),true,(15649/31250)⟩,
   ⟨areaIndex (3,4,8),true,(105123/1000000)⟩, ⟨areaIndex (0,5,8),true,(110673/500000)⟩, ⟨areaIndex (1,2,7),true,(139467/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(278833/1000000)⟩, ⟨areaIndex (1,5,8),true,(34349/125000)⟩, ⟨areaIndex (0,3,5),true,(224659/500000)⟩,
   ⟨areaIndex (2,4,8),true,(9339/62500)⟩, ⟨areaIndex (3,5,9),true,(103879/500000)⟩, ⟨areaIndex (2,5,7),true,(211849/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[123, 89, 108, 116, 121, 3, 85],⟨areaIndex (1,4,8),true,(1578/15625)⟩⟩, .regular ⟨.polynomial 45,[121, 90, 102, 117, 42, 4, 86],⟨areaIndex (2,4,8),true,(18703/125000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 118, 20, 5, 55, 91, 87],⟨areaIndex (4,8,9),true,(119009/1000000)⟩⟩, .regular ⟨.polynomial 47,[95, 10, 5, 94, 109, 92, 82],⟨areaIndex (5,8,9),true,(72731/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 91, 17, 100, 18, 94, 44],⟨areaIndex (4,7,9),true,(73107/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 118, 95],⟨areaIndex (0,3,9),true,(71889/250000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 10, 95],⟨areaIndex (0,4,5),true,(203673/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 120, 2],⟨areaIndex (0,4,9),true,(552461/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 115, 108],⟨areaIndex (1,2,3),true,(325467/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 16, 98],⟨areaIndex (1,4,5),true,(29299/62500)⟩⟩,
   .regular ⟨.polynomial 24,[8, 16, 99],⟨areaIndex (2,4,5),true,(521457/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 102, 100],⟨areaIndex (3,4,5),true,(291123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(291123/1000000)⟩, ⟨areaIndex (2,4,5),true,(521457/1000000)⟩, ⟨areaIndex (1,4,5),true,(29299/62500)⟩,
   ⟨areaIndex (1,2,3),true,(325467/1000000)⟩, ⟨areaIndex (0,4,9),true,(552461/1000000)⟩, ⟨areaIndex (0,4,5),true,(203673/500000)⟩,
   ⟨areaIndex (0,3,9),true,(71889/250000)⟩, ⟨areaIndex (4,7,9),true,(73107/500000)⟩, ⟨areaIndex (5,8,9),true,(72731/500000)⟩,
   ⟨areaIndex (4,8,9),true,(119009/1000000)⟩, ⟨areaIndex (2,4,8),true,(18703/125000)⟩, ⟨areaIndex (1,4,8),true,(1578/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[101, 9, 8],⟨areaIndex (4,5,9),true,(357471/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,4,9),false,(478543/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(642529/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(325467/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(203673/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(708877/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[33],⟨areaIndex (2,4,5),false,(83377/125000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,4),false,(478543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[103, 109, 24, 136, 140, 35, 121],⟨areaIndex (2,3,8),true,(191191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[104, 110, 25, 137, 140, 10],⟨areaIndex (2,4,8),true,(30039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[105, 111, 26, 138, 5, 3],⟨areaIndex (2,5,8),false,(414493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[106, 112, 27, 139, 15, 10],⟨areaIndex (4,8,9),true,(8247/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8247/62500)⟩, ⟨areaIndex (2,5,8),false,(414493/1000000)⟩, ⟨areaIndex (2,4,8),true,(30039/200000)⟩,
   ⟨areaIndex (2,3,8),true,(191191/500000)⟩, ⟨areaIndex (2,3,4),false,(478543/1000000)⟩, ⟨areaIndex (2,4,5),false,(83377/125000)⟩,
   ⟨areaIndex (2,3,5),false,(708877/1000000)⟩, ⟨areaIndex (0,2,5),true,(203673/500000)⟩, ⟨areaIndex (1,2,5),true,(325467/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(642529/1000000)⟩, ⟨areaIndex (2,4,9),false,(478543/1000000)⟩, ⟨areaIndex (4,5,9),true,(357471/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[105, 124, 131, 29, 14, 13, 12],⟨areaIndex (4,5,7),true,(180191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 50, 122, 125, 149, 148, 147],⟨areaIndex (0,1,7),true,(120359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 51, 123, 126, 10, 134, 16],⟨areaIndex (1,5,7),true,(416947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 52, 124, 127, 128, 16],⟨areaIndex (2,5,7),true,(110513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 53, 125, 128, 10, 16],⟨areaIndex (3,5,7),false,(15071/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 54, 126, 129, 10, 101],⟨areaIndex (4,5,7),false,(30071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 119, 36, 8, 13, 23],⟨areaIndex (0,5,8),true,(113539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 120, 37, 9, 46, 19],⟨areaIndex (3,4,8),true,(5599/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[18, 27, 128, 129, 15, 25, 50],⟨areaIndex (0,5,7),true,(432891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[18, 120, 129, 5, 48, 21, 125],⟨areaIndex (3,4,7),true,(156411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[106, 123, 125, 2, 154, 153, 17],⟨areaIndex (0,2,8),true,(426101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[107, 124, 126, 3, 143, 25],⟨areaIndex (1,5,8),true,(138143/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138143/500000)⟩, ⟨areaIndex (0,2,8),true,(426101/1000000)⟩, ⟨areaIndex (3,4,7),true,(156411/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(432891/1000000)⟩, ⟨areaIndex (3,4,8),true,(5599/50000)⟩, ⟨areaIndex (0,5,8),true,(113539/500000)⟩,
   ⟨areaIndex (4,5,7),false,(30071/62500)⟩, ⟨areaIndex (3,5,7),false,(15071/40000)⟩, ⟨areaIndex (2,5,7),true,(110513/500000)⟩,
   ⟨areaIndex (1,5,7),true,(416947/1000000)⟩, ⟨areaIndex (0,1,7),true,(120359/1000000)⟩, ⟨areaIndex (4,5,7),true,(180191/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[108, 125, 127, 4, 51, 17],⟨areaIndex (2,4,8),false,(128199/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[109, 126, 128, 5, 138, 26],⟨areaIndex (2,5,8),true,(280143/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 7, 127],⟨areaIndex (0,4,5),true,(206539/500000)⟩⟩, .regular ⟨.polynomial 0,[6, 152, 126],⟨areaIndex (0,5,9),true,(618891/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[39, 4, 129],⟨areaIndex (1,4,5),true,(235139/500000)⟩⟩, .regular ⟨.polynomial 2,[141, 138, 7],⟨areaIndex (2,3,4),true,(342411/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 4, 131],⟨areaIndex (2,4,5),true,(261669/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 134, 132],⟨areaIndex (3,4,5),true,(14899/50000)⟩⟩,
   .regular ⟨.polynomial 50,[133, 20, 40],⟨areaIndex (4,5,9),true,(185207/500000)⟩⟩, .regular ⟨.polynomial 37,[146, 142, 145, 2, 25],⟨areaIndex (2,5,7),true,(221391/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[154, 138, 152, 2, 125],⟨areaIndex (3,5,9),true,(106681/500000)⟩⟩, .regular ⟨.polynomial 6,[166, 136, 163, 4, 130],⟨areaIndex (2,4,8),true,(37617/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(37617/250000)⟩, ⟨areaIndex (3,5,9),true,(106681/500000)⟩, ⟨areaIndex (2,5,7),true,(221391/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(185207/500000)⟩, ⟨areaIndex (3,4,5),true,(14899/50000)⟩, ⟨areaIndex (2,4,5),true,(261669/500000)⟩,
   ⟨areaIndex (2,3,4),true,(342411/1000000)⟩, ⟨areaIndex (1,4,5),true,(235139/500000)⟩, ⟨areaIndex (0,5,9),true,(618891/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(206539/500000)⟩, ⟨areaIndex (2,5,8),true,(280143/1000000)⟩, ⟨areaIndex (2,4,8),false,(128199/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[31, 4, 9, 149, 29],⟨areaIndex (0,3,5),true,(281687/500000)⟩⟩, .regular ⟨.polynomial 11,[157, 138, 8, 140, 121],⟨areaIndex (1,5,8),true,(138327/500000)⟩⟩,
   .regular ⟨.polynomial 12,[151, 139, 7, 141, 122],⟨areaIndex (2,5,8),true,(140303/500000)⟩⟩, .regular ⟨.polynomial 40,[158, 5, 24, 151, 22],⟨areaIndex (1,2,7),true,(78781/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 141, 168, 1, 15],⟨areaIndex (0,5,8),true,(128167/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 142, 5, 144, 30],⟨areaIndex (3,4,8),true,(23911/200000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 153, 9, 174, 14, 12, 36],⟨areaIndex (0,4,9),true,(557321/1000000)⟩⟩, .regular ⟨.polynomial 15,[178, 144, 163, 171, 176, 1, 140],⟨areaIndex (1,4,8),true,(51277/500000)⟩⟩,
   .regular ⟨.polynomial 45,[176, 145, 157, 172, 39, 2, 141],⟨areaIndex (2,4,8),true,(41387/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 173, 17, 3, 51, 146, 142],⟨areaIndex (4,8,9),true,(7013/50000)⟩⟩,
   .regular ⟨.polynomial 16,[150, 5, 3, 149, 52, 147, 144],⟨areaIndex (5,8,9),true,(7879/50000)⟩⟩, .regular ⟨.polynomial 52,[182, 146, 166, 19, 33, 12, 135],⟨areaIndex (0,3,7),true,(53787/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(53787/500000)⟩, ⟨areaIndex (5,8,9),true,(7879/50000)⟩, ⟨areaIndex (4,8,9),true,(7013/50000)⟩,
   ⟨areaIndex (2,4,8),true,(41387/250000)⟩, ⟨areaIndex (1,4,8),true,(51277/500000)⟩, ⟨areaIndex (0,4,9),true,(557321/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23911/200000)⟩, ⟨areaIndex (0,5,8),true,(128167/500000)⟩, ⟨areaIndex (1,2,7),true,(78781/500000)⟩,
   ⟨areaIndex (2,5,8),true,(140303/500000)⟩, ⟨areaIndex (1,5,8),true,(138327/500000)⟩, ⟨areaIndex (0,3,5),true,(281687/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[18, 147, 16, 156, 17, 150, 42],⟨areaIndex (4,7,9),true,(152673/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 174, 151],⟨areaIndex (0,3,9),true,(146787/500000)⟩⟩,
   .regular ⟨.polynomial 19,[178, 9, 151],⟨areaIndex (0,4,5),true,(221167/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 170, 163],⟨areaIndex (1,2,3),true,(171781/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 14, 153],⟨areaIndex (1,4,5),true,(29513/62500)⟩⟩, .regular ⟨.polynomial 24,[8, 14, 154],⟨areaIndex (2,4,5),true,(269577/500000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 162, 5],⟨areaIndex (2,4,9),true,(338673/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 158, 156],⟨areaIndex (3,4,5),true,(61111/200000)⟩⟩,
   .regular ⟨.polynomial 26,[157, 10, 9],⟨areaIndex (4,5,9),true,(9771/25000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(230423/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(15229/25000)⟩⟩, .support 53 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [46, 143] ⟨areaIndex (3,5,7),true,(1819/8000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1819/8000)⟩, ⟨areaIndex (2,5,9),false,(15229/25000)⟩, ⟨areaIndex (2,4,9),false,(230423/500000)⟩,
   ⟨areaIndex (4,5,9),true,(9771/25000)⟩, ⟨areaIndex (3,4,5),true,(61111/200000)⟩, ⟨areaIndex (2,4,9),true,(338673/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(269577/500000)⟩, ⟨areaIndex (1,4,5),true,(29513/62500)⟩, ⟨areaIndex (1,2,3),true,(171781/500000)⟩,
   ⟨areaIndex (0,4,5),true,(221167/500000)⟩, ⟨areaIndex (0,3,9),true,(146787/500000)⟩, ⟨areaIndex (4,7,9),true,(152673/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 54 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [4, 42] ⟨areaIndex (3,4,7),true,(80923/500000)⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(171781/500000)⟩⟩,
   .regular ⟨.polynomial 30,[11],⟨areaIndex (0,2,5),true,(221167/500000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,5),false,(138889/200000)⟩⟩,
   .regular ⟨.polynomial 32,[34],⟨areaIndex (2,4,5),false,(657589/1000000)⟩⟩, .regular ⟨.polynomial 32,[11],⟨areaIndex (2,3,4),false,(230423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[161, 167, 25, 194, 198, 36, 179],⟨areaIndex (2,3,8),true,(15563/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[160, 179, 186, 27, 14, 13, 11],⟨areaIndex (4,5,7),true,(373499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 7, 177, 180, 204, 203, 202],⟨areaIndex (0,1,7),true,(121409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 8, 178, 181, 7, 189, 16],⟨areaIndex (1,5,7),true,(431943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 9, 179, 182, 183, 16],⟨areaIndex (2,5,7),true,(46617/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 10, 180, 183, 7, 15],⟨areaIndex (3,5,7),false,(176251/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(176251/500000)⟩, ⟨areaIndex (2,5,7),true,(46617/200000)⟩, ⟨areaIndex (1,5,7),true,(431943/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(121409/1000000)⟩, ⟨areaIndex (4,5,7),true,(373499/1000000)⟩, ⟨areaIndex (2,3,8),true,(15563/40000)⟩,
   ⟨areaIndex (2,3,4),false,(230423/500000)⟩, ⟨areaIndex (2,4,5),false,(657589/1000000)⟩, ⟨areaIndex (2,3,5),false,(138889/200000)⟩,
   ⟨areaIndex (0,2,5),true,(221167/500000)⟩, ⟨areaIndex (1,2,5),true,(171781/500000)⟩, ⟨areaIndex (3,4,7),true,(80923/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 11, 181, 184, 7, 156],⟨areaIndex (4,5,7),false,(3747/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[9, 13, 2, 185, 205, 10],⟨areaIndex (0,2,7),true,(19039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 175, 35, 29, 9],⟨areaIndex (2,5,8),false,(399041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 176, 36, 30, 45, 19],⟨areaIndex (3,4,8),true,(125349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 177, 37, 31, 21, 19],⟨areaIndex (4,8,9),true,(146291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 28, 185, 186, 14, 26, 49],⟨areaIndex (0,5,7),true,(477963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 177, 186, 7, 48, 22, 182],⟨areaIndex (3,4,7),true,(20441/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[163, 180, 182, 3, 211, 210, 16],⟨areaIndex (0,2,8),true,(13697/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[164, 181, 183, 4, 200, 27],⟨areaIndex (1,5,8),true,(277129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[165, 182, 184, 5, 15, 17],⟨areaIndex (2,3,8),false,(9317/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[166, 183, 185, 6, 52, 17],⟨areaIndex (2,4,8),false,(249293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[167, 184, 186, 7, 196, 29],⟨areaIndex (2,5,8),true,(142251/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142251/500000)⟩, ⟨areaIndex (2,4,8),false,(249293/1000000)⟩, ⟨areaIndex (2,3,8),false,(9317/20000)⟩,
   ⟨areaIndex (1,5,8),true,(277129/1000000)⟩, ⟨areaIndex (0,2,8),true,(13697/31250)⟩, ⟨areaIndex (3,4,7),true,(20441/125000)⟩,
   ⟨areaIndex (0,5,7),true,(477963/1000000)⟩, ⟨areaIndex (4,8,9),true,(146291/1000000)⟩, ⟨areaIndex (3,4,8),true,(125349/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(399041/1000000)⟩, ⟨areaIndex (0,2,7),true,(19039/100000)⟩, ⟨areaIndex (4,5,7),false,(3747/8000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[10, 36, 196],⟨areaIndex (0,2,3),true,(97741/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 210, 184],⟨areaIndex (0,5,9),true,(663963/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 5, 187],⟨areaIndex (1,4,5),true,(472683/1000000)⟩⟩, .regular ⟨.polynomial 2,[199, 196, 8],⟨areaIndex (2,3,4),true,(43691/125000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 4, 189],⟨areaIndex (2,4,5),true,(10861/20000)⟩⟩, .regular ⟨.polynomial 3,[13, 192, 190],⟨areaIndex (3,4,5),true,(311349/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[191, 13, 43],⟨areaIndex (4,5,9),true,(396871/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 2, 28, 3, 27],⟨areaIndex (0,2,4),true,(105673/200000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 201, 204, 3, 26],⟨areaIndex (2,5,7),true,(233871/1000000)⟩⟩, .regular ⟨.polynomial 57,[56, 197, 43, 3, 191],⟨areaIndex (3,5,9),true,(221259/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 4, 43, 207, 29],⟨areaIndex (0,3,5),true,(623697/1000000)⟩⟩, .regular ⟨.polynomial 11,[215, 196, 8, 198, 179],⟨areaIndex (1,5,8),true,(138623/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138623/500000)⟩, ⟨areaIndex (0,3,5),true,(623697/1000000)⟩, ⟨areaIndex (3,5,9),true,(221259/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(233871/1000000)⟩, ⟨areaIndex (0,2,4),true,(105673/200000)⟩, ⟨areaIndex (4,5,9),true,(396871/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(311349/1000000)⟩, ⟨areaIndex (2,4,5),true,(10861/20000)⟩, ⟨areaIndex (2,3,4),true,(43691/125000)⟩,
   ⟨areaIndex (1,4,5),true,(472683/1000000)⟩, ⟨areaIndex (0,5,9),true,(663963/1000000)⟩, ⟨areaIndex (0,2,3),true,(97741/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[209, 197, 7, 199, 180],⟨areaIndex (2,5,8),true,(142731/500000)⟩⟩, .regular ⟨.polynomial 58,[49, 4, 19, 209, 25],⟨areaIndex (0,2,7),true,(197471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 5, 28, 210, 26],⟨areaIndex (1,2,7),true,(8783/50000)⟩⟩, .regular ⟨.polynomial 41,[19, 200, 227, 2, 16],⟨areaIndex (0,5,8),true,(67501/250000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 201, 55, 203, 25],⟨areaIndex (3,4,8),true,(129259/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 1, 11, 21, 214, 229, 36],⟨areaIndex (0,3,8),true,(438137/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[51, 213, 11, 17, 16, 14, 38],⟨areaIndex (0,4,9),true,(77107/125000)⟩⟩, .regular ⟨.polynomial 60,[13, 5, 52, 215, 8, 212, 201],⟨areaIndex (2,5,7),true,(61787/250000)⟩⟩,
   .regular ⟨.polynomial 15,[239, 205, 224, 232, 237, 3, 201],⟨areaIndex (1,4,8),true,(103603/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 206, 218, 233, 42, 4, 202],⟨areaIndex (2,4,8),true,(175429/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 234, 20, 5, 56, 207, 203],⟨areaIndex (4,8,9),true,(155529/1000000)⟩⟩, .regular ⟨.polynomial 16,[211, 7, 4, 210, 57, 208, 205],⟨areaIndex (5,8,9),true,(168917/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(168917/1000000)⟩, ⟨areaIndex (4,8,9),true,(155529/1000000)⟩, ⟨areaIndex (2,4,8),true,(175429/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(103603/1000000)⟩, ⟨areaIndex (2,5,7),true,(61787/250000)⟩, ⟨areaIndex (0,4,9),true,(77107/125000)⟩,
   ⟨areaIndex (0,3,8),true,(438137/1000000)⟩, ⟨areaIndex (3,4,8),true,(129259/1000000)⟩, ⟨areaIndex (0,5,8),true,(67501/250000)⟩,
   ⟨areaIndex (1,2,7),true,(8783/50000)⟩, ⟨areaIndex (0,2,7),true,(197471/1000000)⟩, ⟨areaIndex (2,5,8),true,(142731/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[243, 207, 227, 22, 39, 14, 196],⟨areaIndex (0,3,7),true,(113381/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 208, 19, 217, 20, 211, 45],⟨areaIndex (4,7,9),true,(161229/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 1, 222],⟨areaIndex (0,2,3),true,(100963/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 236, 213],⟨areaIndex (0,3,9),true,(299381/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[240, 12, 213],⟨areaIndex (0,4,5),true,(114001/250000)⟩⟩, .regular ⟨.polynomial 21,[14, 232, 225],⟨areaIndex (1,2,3),true,(18083/50000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 18, 215],⟨areaIndex (1,4,5),true,(473849/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 18, 216],⟨areaIndex (2,4,5),true,(553891/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[225, 224, 6],⟨areaIndex (2,4,9),true,(347229/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 220, 218],⟨areaIndex (3,4,5),true,(315259/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[219, 11, 10],⟨areaIndex (4,5,9),true,(208723/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(446109/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(446109/1000000)⟩, ⟨areaIndex (4,5,9),true,(208723/500000)⟩, ⟨areaIndex (3,4,5),true,(315259/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(347229/1000000)⟩, ⟨areaIndex (2,4,5),true,(553891/1000000)⟩, ⟨areaIndex (1,4,5),true,(473849/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(18083/50000)⟩, ⟨areaIndex (0,4,5),true,(114001/250000)⟩, ⟨areaIndex (0,3,9),true,(299381/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(100963/250000)⟩, ⟨areaIndex (4,7,9),true,(161229/1000000)⟩, ⟨areaIndex (0,3,7),true,(113381/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 53 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [52, 204] ⟨areaIndex (3,5,7),true,(235651/1000000)⟩, .support 54 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [3, 48] ⟨areaIndex (3,4,7),true,(170919/1000000)⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(18083/50000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(114001/250000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,5),false,(684741/1000000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,4,5),false,(81309/125000)⟩⟩,
   .regular ⟨.polynomial 32,[10],⟨areaIndex (2,3,4),false,(446109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[222, 228, 27, 255, 16, 39, 240],⟨areaIndex (2,3,8),true,(396027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[223, 229, 28, 256, 30, 237, 24],⟨areaIndex (2,7,8),true,(130503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[224, 230, 29, 257, 17, 233, 35],⟨areaIndex (3,8,9),true,(141527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[224, 229, 255, 52, 28, 233, 0],⟨areaIndex (3,7,8),true,(78659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[224, 243, 250, 32, 16, 15, 13],⟨areaIndex (4,5,7),true,(382689/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(382689/1000000)⟩, ⟨areaIndex (3,7,8),true,(78659/500000)⟩, ⟨areaIndex (3,8,9),true,(141527/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(130503/1000000)⟩, ⟨areaIndex (2,3,8),true,(396027/1000000)⟩, ⟨areaIndex (2,3,4),false,(446109/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(81309/125000)⟩, ⟨areaIndex (2,3,5),false,(684741/1000000)⟩, ⟨areaIndex (0,2,5),true,(114001/250000)⟩,
   ⟨areaIndex (1,2,5),true,(18083/50000)⟩, ⟨areaIndex (3,4,7),true,(170919/1000000)⟩, ⟨areaIndex (3,5,7),true,(235651/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 10, 241, 244, 9, 252, 17],⟨areaIndex (1,5,7),true,(445757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 11, 242, 245, 6],⟨areaIndex (3,4,7),false,(260109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 12, 243, 246, 9, 16],⟨areaIndex (3,5,7),false,(13341/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 13, 244, 247, 9, 219],⟨areaIndex (4,5,7),false,(18319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[11, 15, 32, 248, 25, 12],⟨areaIndex (0,2,7),true,(103849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[55, 6, 8, 249, 273, 272, 173],⟨areaIndex (0,1,7),true,(123047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 239, 41, 32, 12],⟨areaIndex (2,5,8),false,(382043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[13, 240, 42, 33, 51, 21],⟨areaIndex (3,4,8),true,(33749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[14, 241, 43, 34, 23, 21],⟨areaIndex (4,8,9),true,(162227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 31, 249, 250, 17, 28, 55],⟨areaIndex (0,5,7),true,(499357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[226, 243, 245, 2, 31, 50, 18],⟨areaIndex (0,2,8),true,(28323/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[227, 244, 246, 3, 55, 17],⟨areaIndex (2,4,8),false,(243929/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(243929/1000000)⟩, ⟨areaIndex (0,2,8),true,(28323/62500)⟩, ⟨areaIndex (0,5,7),true,(499357/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(162227/1000000)⟩, ⟨areaIndex (3,4,8),true,(33749/250000)⟩, ⟨areaIndex (2,5,8),false,(382043/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(123047/1000000)⟩, ⟨areaIndex (0,2,7),true,(103849/500000)⟩, ⟨areaIndex (4,5,7),false,(18319/40000)⟩,
   ⟨areaIndex (3,5,7),false,(13341/40000)⟩, ⟨areaIndex (3,4,7),false,(260109/1000000)⟩, ⟨areaIndex (1,5,7),true,(445757/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[228, 245, 247, 4, 257, 28],⟨areaIndex (2,5,8),true,(72033/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, false⟩,[229, 246, 248, 5, 11, 10],⟨areaIndex (3,7,8),false,(29161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[230, 247, 249, 6, 248, 36, 245],⟨areaIndex (7,8,9),true,(54903/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 38, 259],⟨areaIndex (0,2,3),true,(414079/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 273, 247],⟨areaIndex (0,5,9),true,(685357/1000000)⟩⟩, .regular ⟨.polynomial 2,[261, 258, 27],⟨areaIndex (2,3,4),true,(356919/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 5, 251],⟨areaIndex (2,4,5),true,(556561/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 254, 252],⟨areaIndex (3,4,5),true,(80249/250000)⟩⟩,
   .regular ⟨.polynomial 50,[253, 11, 44],⟨areaIndex (4,5,9),true,(26509/62500)⟩⟩, .regular ⟨.polynomial 56,[5, 2, 29, 3, 28],⟨areaIndex (0,2,4),true,(35891/62500)⟩⟩,
   .regular ⟨.polynomial 62,[0, 2, 41, 4, 28],⟨areaIndex (0,3,4),true,(533597/1000000)⟩⟩, .regular ⟨.polynomial 39,[31, 3, 42, 268, 29],⟨areaIndex (0,3,5),true,(65677/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(65677/100000)⟩, ⟨areaIndex (0,3,4),true,(533597/1000000)⟩, ⟨areaIndex (0,2,4),true,(35891/62500)⟩,
   ⟨areaIndex (4,5,9),true,(26509/62500)⟩, ⟨areaIndex (3,4,5),true,(80249/250000)⟩, ⟨areaIndex (2,4,5),true,(556561/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(356919/1000000)⟩, ⟨areaIndex (0,5,9),true,(685357/1000000)⟩, ⟨areaIndex (0,2,3),true,(414079/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(54903/500000)⟩, ⟨areaIndex (3,7,8),false,(29161/125000)⟩, ⟨areaIndex (2,5,8),true,(72033/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[269, 257, 5, 259, 240],⟨areaIndex (2,5,8),true,(28879/100000)⟩⟩, .regular ⟨.polynomial 58,[48, 53, 15, 269, 22],⟨areaIndex (0,2,7),true,(223257/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[277, 54, 25, 270, 23],⟨areaIndex (1,2,7),true,(193209/1000000)⟩⟩, .regular ⟨.polynomial 63,[271, 12, 30, 261, 13],⟨areaIndex (2,7,9),true,(47899/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 261, 288, 3, 16],⟨areaIndex (0,5,8),true,(282877/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 262, 55, 264, 22],⟨areaIndex (3,4,8),true,(34777/250000)⟩⟩,
   .regular ⟨.polynomial 51,[49, 273, 9, 14, 13, 12, 37],⟨areaIndex (0,4,9),true,(675663/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 5, 50, 275, 7, 272, 261],⟨areaIndex (2,5,7),true,(4211/15625)⟩⟩,
   .regular ⟨.polynomial 45,[16, 265, 277, 292, 40, 2, 261],⟨areaIndex (2,4,8),true,(18521/100000)⟩⟩, .regular ⟨.polynomial 64,[300, 55, 284, 2, 27, 269, 254],⟨areaIndex (0,3,7),true,(60433/500000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 267, 16, 5, 12, 269, 264],⟨areaIndex (2,5,8),true,(14839/50000)⟩⟩, .regular ⟨.polynomial 17,[17, 266, 15, 7, 16, 269, 42],⟨areaIndex (4,7,9),true,(6759/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(6759/40000)⟩, ⟨areaIndex (2,5,8),true,(14839/50000)⟩, ⟨areaIndex (0,3,7),true,(60433/500000)⟩,
   ⟨areaIndex (2,4,8),true,(18521/100000)⟩, ⟨areaIndex (2,5,7),true,(4211/15625)⟩, ⟨areaIndex (0,4,9),true,(675663/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(34777/250000)⟩, ⟨areaIndex (0,5,8),true,(282877/1000000)⟩, ⟨areaIndex (2,7,9),true,(47899/500000)⟩,
   ⟨areaIndex (1,2,7),true,(193209/1000000)⟩, ⟨areaIndex (0,2,7),true,(223257/1000000)⟩, ⟨areaIndex (2,5,8),true,(28879/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 61,[10, 2, 280],⟨areaIndex (0,2,3),true,(437123/1000000)⟩⟩, .regular ⟨.polynomial 19,[297, 8, 270],⟨areaIndex (0,4,5),true,(468877/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 289, 282],⟨areaIndex (1,2,3),true,(379209/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 4, 272],⟨areaIndex (2,4,5),true,(57499/100000)⟩⟩,
   .regular ⟨.polynomial 25,[281, 12, 4],⟨areaIndex (2,4,9),true,(357773/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 13, 272],⟨areaIndex (2,5,9),true,(229151/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 277, 275],⟨areaIndex (3,4,5),true,(81277/250000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(42501/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(642227/1000000)⟩⟩, .support 53 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [45, 261] ⟨areaIndex (3,5,7),true,(241449/1000000)⟩,
   .support 54 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [3, 42] ⟨areaIndex (3,4,7),true,(44891/250000)⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(379209/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(379209/1000000)⟩, ⟨areaIndex (3,4,7),true,(44891/250000)⟩, ⟨areaIndex (3,5,7),true,(241449/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(642227/1000000)⟩, ⟨areaIndex (2,4,9),false,(42501/100000)⟩, ⟨areaIndex (3,4,5),true,(81277/250000)⟩,
   ⟨areaIndex (2,5,9),true,(229151/500000)⟩, ⟨areaIndex (2,4,9),true,(357773/1000000)⟩, ⟨areaIndex (2,4,5),true,(57499/100000)⟩,
   ⟨areaIndex (1,2,3),true,(379209/1000000)⟩, ⟨areaIndex (0,4,5),true,(468877/1000000)⟩, ⟨areaIndex (0,2,3),true,(437123/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(468877/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,5),false,(168723/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10],⟨areaIndex (2,3,4),false,(42501/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[0, 4, 292, 295, 1, 8],⟨areaIndex (3,5,7),false,(61679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[1, 5, 293, 296, 7, 268],⟨areaIndex (4,5,7),false,(221891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[3, 7, 21, 297, 16, 4],⟨areaIndex (0,2,7),true,(239167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[4, 8, 22, 298, 15, 6],⟨areaIndex (1,2,7),true,(50921/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[5, 9, 23, 299, 298, 13],⟨areaIndex (2,7,9),true,(100291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 289, 21, 23, 7, 18],⟨areaIndex (0,5,8),true,(28457/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 290, 22, 24, 39, 14],⟨areaIndex (3,4,8),true,(145441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 22, 2, 299, 9, 20, 41],⟨areaIndex (0,5,7),true,(258123/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[275, 292, 294, 1, 22, 37, 10],⟨areaIndex (0,2,8),true,(483133/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(483133/1000000)⟩, ⟨areaIndex (0,5,7),true,(258123/500000)⟩, ⟨areaIndex (3,4,8),true,(145441/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28457/100000)⟩, ⟨areaIndex (2,7,9),true,(100291/1000000)⟩, ⟨areaIndex (1,2,7),true,(50921/250000)⟩,
   ⟨areaIndex (0,2,7),true,(239167/1000000)⟩, ⟨areaIndex (4,5,7),false,(221891/500000)⟩, ⟨areaIndex (3,5,7),false,(61679/200000)⟩,
   ⟨areaIndex (2,3,4),false,(42501/100000)⟩, ⟨areaIndex (2,3,5),false,(168723/250000)⟩, ⟨areaIndex (0,2,5),true,(468877/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[276, 293, 295, 2, 42, 15],⟨areaIndex (2,4,8),false,(118963/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 27, 305],⟨areaIndex (0,2,3),true,(453033/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[322, 5, 295],⟨areaIndex (0,4,5),true,(47057/100000)⟩⟩, .regular ⟨.polynomial 67,[8, 314, 307],⟨areaIndex (1,2,3),true,(97421/250000)⟩⟩,
   .regular ⟨.polynomial 2,[308, 305, 17],⟨areaIndex (2,3,4),true,(91391/250000)⟩⟩, .regular ⟨.polynomial 3,[7, 300, 298],⟨areaIndex (3,4,5),true,(331441/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[333, 3, 331, 43, 295],⟨areaIndex (0,1,4),true,(76909/500000)⟩⟩, .regular ⟨.polynomial 56,[5, 27, 18, 2, 17],⟨areaIndex (0,2,4),true,(127989/200000)⟩⟩,
   .regular ⟨.polynomial 69,[298, 18, 6, 2, 3],⟨areaIndex (0,3,5),false,(24659/31250)⟩⟩, .regular ⟨.polynomial 70,[292, 19, 5, 3, 4],⟨areaIndex (1,3,5),false,(111427/125000)⟩⟩,
   .regular ⟨.polynomial 62,[2, 4, 7, 5, 300],⟨areaIndex (2,4,5),true,(591051/1000000)⟩⟩, .regular ⟨.polynomial 62,[301, 26, 8, 6, 5],⟨areaIndex (0,2,4),false,(740293/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(740293/1000000)⟩, ⟨areaIndex (2,4,5),true,(591051/1000000)⟩, ⟨areaIndex (1,3,5),false,(111427/125000)⟩,
   ⟨areaIndex (0,3,5),false,(24659/31250)⟩, ⟨areaIndex (0,2,4),true,(127989/200000)⟩, ⟨areaIndex (0,1,4),true,(76909/500000)⟩,
   ⟨areaIndex (3,4,5),true,(331441/1000000)⟩, ⟨areaIndex (2,3,4),true,(91391/250000)⟩, ⟨areaIndex (1,2,3),true,(97421/250000)⟩,
   ⟨areaIndex (0,4,5),true,(47057/100000)⟩, ⟨areaIndex (0,2,3),true,(453033/1000000)⟩, ⟨areaIndex (2,4,8),false,(118963/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 62,[302, 27, 4, 6, 7],⟨areaIndex (0,4,5),false,(561551/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 306, 333, 2, 12],⟨areaIndex (0,4,5),true,(481169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 307, 334, 3, 1],⟨areaIndex (2,4,8),true,(50967/250000)⟩⟩, .regular ⟨.polynomial 71,[10, 308, 0, 9, 30],⟨areaIndex (3,4,8),true,(158149/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 10, 2, 321, 31],⟨areaIndex (0,3,5),true,(703393/1000000)⟩⟩, .regular ⟨.polynomial 12,[322, 310, 6, 312, 293],⟨areaIndex (2,5,8),true,(59457/200000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 46, 19, 322, 26],⟨areaIndex (0,2,7),true,(261303/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 312, 339, 1, 18],⟨areaIndex (0,5,8),true,(38131/125000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 8, 347, 9, 345, 15, 3],⟨areaIndex (1,2,4),false,(11599/15625)⟩⟩, .regular ⟨.polynomial 14,[349, 34, 13, 332, 14, 325, 0],⟨areaIndex (0,3,7),true,(60969/500000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 0, 8, 326, 33, 35, 30],⟨areaIndex (0,2,4),true,(325903/500000)⟩⟩, .regular ⟨.polynomial 74,[327, 9, 1, 12, 4, 17, 30],⟨areaIndex (0,2,3),true,(458393/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(458393/1000000)⟩, ⟨areaIndex (0,2,4),true,(325903/500000)⟩, ⟨areaIndex (0,3,7),true,(60969/500000)⟩,
   ⟨areaIndex (1,2,4),false,(11599/15625)⟩, ⟨areaIndex (0,5,8),true,(38131/125000)⟩, ⟨areaIndex (0,2,7),true,(261303/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59457/200000)⟩, ⟨areaIndex (0,3,5),true,(703393/1000000)⟩, ⟨areaIndex (3,4,8),true,(158149/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(50967/250000)⟩, ⟨areaIndex (0,4,5),true,(481169/1000000)⟩, ⟨areaIndex (0,4,5),false,(561551/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[0, 317, 329, 344, 35, 8, 15],⟨areaIndex (2,4,8),true,(220581/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 318, 20, 5, 2, 320, 315],⟨areaIndex (2,5,8),true,(82613/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 0, 319],⟨areaIndex (2,4,5),true,(644033/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(644033/1000000)⟩, ⟨areaIndex (2,5,8),true,(82613/250000)⟩, ⟨areaIndex (2,4,8),true,(220581/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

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
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  exact false_of_endpoints (l := 0) (u := 42)
    (index := areaIndex (2,4,5)) (low := (644033/1000000))
    (high := (642227/1000000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmpStage0
