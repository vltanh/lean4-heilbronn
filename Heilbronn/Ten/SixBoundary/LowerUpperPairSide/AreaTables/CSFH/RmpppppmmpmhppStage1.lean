module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((418637/1000000),(318567/500000)), ((210719/1000000),(563689/1000000)), ((321439/500000),(437727/500000)), ((737987/1000000),(907/1000)), ((321439/500000),(865563/1000000)), ((390097/500000),(1)), ((35933/200000),(33339/62500)), ((107689/500000),(516033/1000000)), ((469427/1000000),(389331/500000)), ((384251/1000000),(629913/1000000)), ((166537/1000000),(108199/200000)), ((652899/1000000),(891513/1000000)), ((100953/125000),(1)), ((5009/31250),(547143/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (2,6,8) false,
   Bracket.fact (0,6,9) true, Bracket.fact (1,4,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(532969551687/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(178561/500000)⟩, ⟨areaIndex (2,4,5),false,(433868550573/500000000000)⟩,
   ⟨areaIndex (1,8,9),false,(727828144179/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(22500346819/31250000000)⟩, ⟨areaIndex (1,4,5),false,(865563/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,4),false,(470353276067/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(581363/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(19382061057/62500000000)⟩, ⟨areaIndex (0,4,9),false,(804980335487/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(503206302369/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(581363/1000000)⟩, ⟨areaIndex (0,3,4),false,(3760599107/10000000000)⟩, ⟨areaIndex (0,2,9),false,(289640382951/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(254478281901/500000000000)⟩, ⟨areaIndex (0,2,4),false,(871313261433/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(218347317291/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(618171186471/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(494590432809/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(327707928107/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(394627247837/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(371621856511/500000000000)⟩, ⟨areaIndex (2,3,4),true,(131845429417/1000000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(273943429423/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(756402378377/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(175456262241/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (532969551687/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (178561/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (433868550573/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (727828144179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (22500346819/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (865563/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (980403133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (470353276067/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (581363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (19382061057/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (804980335487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (503206302369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (581363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (3760599107/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (289640382951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (254478281901/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (871313261433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218347317291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (618171186471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (494590432809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (327707928107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (394627247837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (371621856511/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (131845429417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (273943429423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (756402378377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (175456262241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 0 2 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 7 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,6,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(0,2,7),(0,2,5)]), ((-1023/1000),[(0,2,7)]), ((-1023/1000),[(2,5,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,5) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,9) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 8 1 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 3 2 5 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 4 3 5 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 8 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 8 0 2 3 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,5,6)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 5 0 4 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (4,5,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 26],⟨areaIndex (1,7,8),false,(190277/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 69, 44],⟨areaIndex (0,4,7),false,(249657/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 59, 27],⟨areaIndex (0,5,7),false,(395363/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 43, 33],⟨areaIndex (2,4,8),false,(340869/500000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 54, 79, 57, 10],⟨areaIndex (0,1,4),true,(414299/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 54, 56, 55, 12],⟨areaIndex (1,5,7),true,(8059/31250)⟩⟩,
   .regular ⟨.polynomial 6,[78, 49, 74, 53, 22],⟨areaIndex (2,3,7),true,(29073/250000)⟩⟩, .regular ⟨.polynomial 7,[51, 46, 50, 47, 3],⟨areaIndex (2,5,7),true,(107359/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[84, 46, 75, 61, 14],⟨areaIndex (0,3,4),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 40, 73, 58, 14],⟨areaIndex (0,4,7),true,(163519/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 36, 2, 40, 10],⟨areaIndex (2,5,8),true,(17479/125000)⟩⟩, .regular ⟨.polynomial 11,[80, 38, 69, 52, 20],⟨areaIndex (2,6,9),true,(111559/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(111559/1000000)⟩, ⟨areaIndex (2,5,8),true,(17479/125000)⟩, ⟨areaIndex (0,4,7),true,(163519/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(145229/1000000)⟩, ⟨areaIndex (2,5,7),true,(107359/1000000)⟩, ⟨areaIndex (2,3,7),true,(29073/250000)⟩,
   ⟨areaIndex (1,5,7),true,(8059/31250)⟩, ⟨areaIndex (0,1,4),true,(414299/1000000)⟩, ⟨areaIndex (2,4,8),false,(340869/500000)⟩,
   ⟨areaIndex (0,5,7),false,(395363/1000000)⟩, ⟨areaIndex (0,4,7),false,(249657/500000)⟩, ⟨areaIndex (1,7,8),false,(190277/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[85, 55, 80, 61, 10],⟨areaIndex (1,2,7),true,(10393/100000)⟩⟩, .regular ⟨.polynomial 13,[86, 38, 70, 7, 10],⟨areaIndex (1,7,9),true,(12629/100000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 39, 71, 45, 11],⟨areaIndex (4,7,9),true,(26023/250000)⟩⟩, .regular ⟨.polynomial 15,[49, 78, 41, 6, 48, 5, 26],⟨areaIndex (3,7,8),true,(6789/62500)⟩⟩,
   .regular ⟨.polynomial 16,[49, 78, 40, 7, 48, 79, 27],⟨areaIndex (3,8,9),true,(143257/1000000)⟩⟩, .regular ⟨.polynomial 17,[42, 12, 74, 67, 77, 66, 21],⟨areaIndex (0,5,7),true,(160317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 91, 82, 5, 88, 67, 34],⟨areaIndex (1,5,7),true,(285281/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 8, 55, 89, 82, 65, 21],⟨areaIndex (0,3,8),true,(66481/500000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 52, 76, 58, 82, 53, 32],⟨areaIndex (4,8,9),true,(145397/1000000)⟩⟩, .regular ⟨.polynomial 21,[97, 52, 88, 70, 96, 58, 27],⟨areaIndex (0,4,7),true,(232783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 52, 74, 85, 97, 58, 34],⟨areaIndex (1,4,8),true,(15431/62500)⟩⟩, .regular ⟨.polynomial 23,[94, 49, 87, 62, 93, 51, 25],⟨areaIndex (0,7,8),true,(134183/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(134183/1000000)⟩, ⟨areaIndex (1,4,8),true,(15431/62500)⟩, ⟨areaIndex (0,4,7),true,(232783/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(145397/1000000)⟩, ⟨areaIndex (0,3,8),true,(66481/500000)⟩, ⟨areaIndex (1,5,7),true,(285281/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(160317/1000000)⟩, ⟨areaIndex (3,8,9),true,(143257/1000000)⟩, ⟨areaIndex (3,7,8),true,(6789/62500)⟩,
   ⟨areaIndex (4,7,9),true,(26023/250000)⟩, ⟨areaIndex (1,7,9),true,(12629/100000)⟩, ⟨areaIndex (1,2,7),true,(10393/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[93, 82, 12],⟨areaIndex (0,2,9),true,(297559/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 86, 58],⟨areaIndex (0,3,5),true,(159481/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 83, 11],⟨areaIndex (0,4,9),true,(3439/8000)⟩⟩, .regular ⟨.polynomial 27,[9, 84, 52],⟨areaIndex (0,5,9),true,(346317/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 85, 50],⟨areaIndex (0,8,9),true,(320183/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 78, 72],⟨areaIndex (1,2,4),true,(28993/100000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 14, 56],⟨areaIndex (3,5,7),true,(9207/31250)⟩⟩, .regular ⟨.polynomial 31,[64, 14, 55],⟨areaIndex (3,5,9),true,(329257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 11, 56],⟨areaIndex (4,5,9),true,(331397/1000000)⟩⟩, .support 33 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [106, 32] ⟨areaIndex (0,1,8),true,(43803/250000)⟩,
   .support 34 ⟨areaIndex (0,2,7), areaIndex (0,2,5), areaIndex (2,5,7), (1023/1000)⟩ [102, 49] ⟨areaIndex (2,5,7),true,(140193/1000000)⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 42] ⟨areaIndex (1,2,3),true,(78313/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(78313/500000)⟩, ⟨areaIndex (2,5,7),true,(140193/1000000)⟩, ⟨areaIndex (0,1,8),true,(43803/250000)⟩,
   ⟨areaIndex (4,5,9),true,(331397/1000000)⟩, ⟨areaIndex (3,5,9),true,(329257/1000000)⟩, ⟨areaIndex (3,5,7),true,(9207/31250)⟩,
   ⟨areaIndex (1,2,4),true,(28993/100000)⟩, ⟨areaIndex (0,8,9),true,(320183/1000000)⟩, ⟨areaIndex (0,5,9),true,(346317/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(3439/8000)⟩, ⟨areaIndex (0,3,5),true,(159481/500000)⟩, ⟨areaIndex (0,2,9),true,(297559/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[81],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[59, 89, 104, 111, 13, 92, 83],⟨areaIndex (2,7,9),true,(117103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[58, 87, 98, 113, 14, 93, 0],⟨areaIndex (2,6,9),true,(33999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[57, 33, 106, 108, 103, 82, 76],⟨areaIndex (4,7,8),true,(22561/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, true⟩,[57, 84, 19, 109, 111, 105],⟨areaIndex (0,5,7),true,(40969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[58, 85, 20, 110, 55, 4],⟨areaIndex (3,4,7),false,(118463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[59, 86, 21, 111, 55, 6, 81],⟨areaIndex (3,5,7),false,(552037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[58, 4, 102, 113, 114, 16],⟨areaIndex (0,5,6),true,(10039/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,9, false⟩,[59, 5, 103, 114, 55, 46],⟨areaIndex (4,6,9),false,(120769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[57, 76, 107, 109, 119, 95, 27],⟨areaIndex (1,7,8),true,(162911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[58, 77, 108, 110, 113, 84, 16],⟨areaIndex (3,7,8),true,(130263/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(130263/1000000)⟩, ⟨areaIndex (1,7,8),true,(162911/1000000)⟩, ⟨areaIndex (4,6,9),false,(120769/200000)⟩,
   ⟨areaIndex (0,5,6),true,(10039/100000)⟩, ⟨areaIndex (3,5,7),false,(552037/1000000)⟩, ⟨areaIndex (3,4,7),false,(118463/500000)⟩,
   ⟨areaIndex (0,5,7),true,(40969/250000)⟩, ⟨areaIndex (4,7,8),true,(22561/200000)⟩, ⟨areaIndex (2,6,9),true,(33999/250000)⟩,
   ⟨areaIndex (2,7,9),true,(117103/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[59, 78, 109, 111, 113, 83, 16],⟨areaIndex (3,8,9),true,(171039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[57, 74, 106, 7, 69, 67],⟨areaIndex (0,1,7),false,(236409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[58, 75, 107, 8, 41, 88, 85],⟨areaIndex (3,4,7),true,(20271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[59, 76, 108, 9, 24, 18],⟨areaIndex (4,7,9),true,(121779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[59, 1, 101, 103, 127, 26, 116],⟨areaIndex (0,5,7),true,(87227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[60, 2, 102, 104, 60],⟨areaIndex (1,3,7),false,(275999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[58, 2, 40, 103, 20, 117, 25],⟨areaIndex (0,7,8),true,(17031/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[58, 77, 41, 8, 108, 91, 90],⟨areaIndex (3,4,7),true,(58383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 82, 8, 89, 132, 131, 129],⟨areaIndex (0,1,8),true,(225583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[13, 83, 9, 90, 63, 3],⟨areaIndex (1,3,8),false,(696569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 84, 10, 91, 104, 23],⟨areaIndex (2,5,8),true,(148829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[13, 82, 7, 88, 29, 114, 113],⟨areaIndex (1,2,7),true,(123329/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(123329/1000000)⟩, ⟨areaIndex (2,5,8),true,(148829/1000000)⟩, ⟨areaIndex (1,3,8),false,(696569/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(225583/1000000)⟩, ⟨areaIndex (3,4,7),true,(58383/500000)⟩, ⟨areaIndex (0,7,8),true,(17031/125000)⟩,
   ⟨areaIndex (1,3,7),false,(275999/1000000)⟩, ⟨areaIndex (0,5,7),true,(87227/500000)⟩, ⟨areaIndex (4,7,9),true,(121779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20271/200000)⟩, ⟨areaIndex (0,1,7),false,(236409/500000)⟩, ⟨areaIndex (3,8,9),true,(171039/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[13, 86],⟨areaIndex (1,3,5),true,(762761/1000000)⟩⟩, .regular ⟨.polynomial 38,[130, 16, 102],⟨areaIndex (0,2,5),true,(28639/100000)⟩⟩,
   .regular ⟨.polynomial 39,[131, 120, 22],⟨areaIndex (0,2,9),true,(80499/250000)⟩⟩, .regular ⟨.polynomial 40,[41, 120, 11],⟨areaIndex (0,4,9),true,(223781/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 121, 89],⟨areaIndex (0,5,9),true,(180227/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 122, 87],⟨areaIndex (0,8,9),true,(40281/125000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 115, 109],⟨areaIndex (1,2,4),true,(309329/1000000)⟩⟩, .regular ⟨.polynomial 43,[118, 116, 11],⟨areaIndex (1,3,4),true,(151383/500000)⟩⟩,
   .regular ⟨.polynomial 43,[75, 117, 12],⟨areaIndex (1,3,7),false,(65147/250000)⟩⟩, .regular ⟨.polynomial 44,[112, 108, 28],⟨areaIndex (2,4,8),true,(59761/200000)⟩⟩,
   .regular ⟨.polynomial 45,[109, 31, 92],⟨areaIndex (2,8,9),true,(303103/1000000)⟩⟩, .regular ⟨.polynomial 46,[104, 23, 97],⟨areaIndex (3,5,7),true,(316263/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(316263/1000000)⟩, ⟨areaIndex (2,8,9),true,(303103/1000000)⟩, ⟨areaIndex (2,4,8),true,(59761/200000)⟩,
   ⟨areaIndex (1,3,7),false,(65147/250000)⟩, ⟨areaIndex (1,3,4),true,(151383/500000)⟩, ⟨areaIndex (1,2,4),true,(309329/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(40281/125000)⟩, ⟨areaIndex (0,5,9),true,(180227/500000)⟩, ⟨areaIndex (0,4,9),true,(223781/500000)⟩,
   ⟨areaIndex (0,2,9),true,(80499/250000)⟩, ⟨areaIndex (0,2,5),true,(28639/100000)⟩, ⟨areaIndex (1,3,5),true,(762761/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[105, 23, 96],⟨areaIndex (3,5,9),true,(357039/1000000)⟩⟩, .regular ⟨.polynomial 48,[103, 32, 99],⟨areaIndex (4,5,7),true,(59761/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 132, 143, 9, 88],⟨areaIndex (0,5,6),true,(51923/500000)⟩⟩, .regular ⟨.polynomial 8,[151, 113, 49, 7, 81],⟨areaIndex (0,3,4),true,(164333/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 4, 127, 122, 82],⟨areaIndex (2,3,7),true,(30257/250000)⟩⟩, .regular ⟨.polynomial 13,[150, 102, 134, 58, 74],⟨areaIndex (1,7,9),true,(66367/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 103, 135, 4, 75],⟨areaIndex (4,7,9),true,(125043/1000000)⟩⟩, .regular ⟨.polynomial 16,[112, 15, 103, 3, 6, 142, 90],⟨areaIndex (3,8,9),true,(179073/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 141, 118, 23, 19, 143, 85],⟨areaIndex (0,3,8),true,(69361/500000)⟩⟩, .regular ⟨.polynomial 52,[107, 45, 120, 20, 22, 132, 23],⟨areaIndex (2,5,7),true,(142619/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 59, 108, 14, 115, 131, 87],⟨areaIndex (3,7,8),true,(66367/500000)⟩⟩, .regular ⟨.polynomial 18,[127, 156, 147, 23, 21, 132, 99],⟨areaIndex (1,5,7),true,(292281/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(292281/1000000)⟩, ⟨areaIndex (3,7,8),true,(66367/500000)⟩, ⟨areaIndex (2,5,7),true,(142619/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(69361/500000)⟩, ⟨areaIndex (3,8,9),true,(179073/1000000)⟩, ⟨areaIndex (4,7,9),true,(125043/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(66367/500000)⟩, ⟨areaIndex (2,3,7),true,(30257/250000)⟩, ⟨areaIndex (0,3,4),true,(164333/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(51923/500000)⟩, ⟨areaIndex (4,5,7),true,(59761/200000)⟩, ⟨areaIndex (3,5,9),true,(357039/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[147, 11, 18, 122, 20, 117, 96],⟨areaIndex (4,8,9),true,(9013/50000)⟩⟩, .regular ⟨.polynomial 21,[161, 11, 59, 134, 160, 29, 91],⟨areaIndex (0,4,7),true,(15803/62500)⟩⟩,
   .regular ⟨.polynomial 54,[18, 112, 135, 119, 137, 116, 43],⟨areaIndex (1,5,8),true,(95927/500000)⟩⟩, .regular ⟨.polynomial 55,[159, 113, 61, 126, 25, 4, 50],⟨areaIndex (0,7,8),true,(9111/62500)⟩⟩,
   .regular ⟨.polynomial 56,[157, 13, 129],⟨areaIndex (0,2,5),true,(144923/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 150, 122],⟨areaIndex (0,3,5),true,(162361/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 147, 11],⟨areaIndex (0,4,9),true,(470891/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 148, 113],⟨areaIndex (0,8,9),true,(5184/15625)⟩⟩,
   .regular ⟨.polynomial 57,[98, 5, 125],⟨areaIndex (1,3,8),false,(13911/20000)⟩⟩, .regular ⟨.polynomial 30,[126, 10, 119],⟨areaIndex (3,5,7),true,(159367/500000)⟩⟩,
   .regular ⟨.polynomial 31,[127, 14, 118],⟨areaIndex (3,5,9),true,(365073/1000000)⟩⟩, .regular ⟨.polynomial 32,[125, 10, 119],⟨areaIndex (4,5,9),true,(18313/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(18313/50000)⟩, ⟨areaIndex (3,5,9),true,(365073/1000000)⟩, ⟨areaIndex (3,5,7),true,(159367/500000)⟩,
   ⟨areaIndex (1,3,8),false,(13911/20000)⟩, ⟨areaIndex (0,8,9),true,(5184/15625)⟩, ⟨areaIndex (0,4,9),true,(470891/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(162361/500000)⟩, ⟨areaIndex (0,2,5),true,(144923/500000)⟩, ⟨areaIndex (0,7,8),true,(9111/62500)⟩,
   ⟨areaIndex (1,5,8),true,(95927/500000)⟩, ⟨areaIndex (0,4,7),true,(15803/62500)⟩, ⟨areaIndex (4,8,9),true,(9013/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [29, 103] ⟨areaIndex (1,2,3),true,(83553/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[118, 148, 163, 170, 34, 151, 142],⟨areaIndex (2,7,9),true,(119983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[48, 146, 157, 172, 35, 152, 0],⟨areaIndex (2,6,9),true,(143349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[116, 22, 165, 167, 162, 29, 135],⟨areaIndex (4,7,8),true,(57457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[116, 143, 14, 168, 113, 62],⟨areaIndex (3,4,7),false,(235313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[115, 2, 159, 170, 12, 36],⟨areaIndex (0,5,6),true,(104401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 132, 163, 165, 178, 34, 41],⟨areaIndex (1,3,8),true,(92017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[114, 133, 164, 166, 176, 152, 19],⟨areaIndex (1,7,8),true,(32841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 134, 165, 167, 170, 48, 10],⟨areaIndex (3,7,8),true,(139111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[113, 130, 162, 52, 14, 9],⟨areaIndex (4,7,9),true,(66959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[113, 50, 155, 157, 181, 16, 170],⟨areaIndex (0,5,7),true,(175593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 2, 3, 158, 161, 152, 36],⟨areaIndex (2,7,9),true,(30273/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30273/250000)⟩, ⟨areaIndex (0,5,7),true,(175593/1000000)⟩, ⟨areaIndex (4,7,9),true,(66959/500000)⟩,
   ⟨areaIndex (3,7,8),true,(139111/1000000)⟩, ⟨areaIndex (1,7,8),true,(32841/200000)⟩, ⟨areaIndex (1,3,8),true,(92017/200000)⟩,
   ⟨areaIndex (0,5,6),true,(104401/1000000)⟩, ⟨areaIndex (3,4,7),false,(235313/1000000)⟩, ⟨areaIndex (4,7,8),true,(57457/500000)⟩,
   ⟨areaIndex (2,6,9),true,(143349/1000000)⟩, ⟨areaIndex (2,7,9),true,(119983/1000000)⟩, ⟨areaIndex (1,2,3),true,(83553/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[112, 2, 30, 157, 51, 171, 16],⟨areaIndex (0,7,8),true,(148501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[112, 131, 31, 5, 41, 145, 144],⟨areaIndex (3,4,7),true,(119803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[112, 140, 51, 40, 155, 145, 15],⟨areaIndex (3,8,9),true,(2917/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[67, 137, 6, 144, 117, 42],⟨areaIndex (1,3,8),false,(693973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[68, 138, 7, 145, 158, 30],⟨areaIndex (2,5,8),true,(74619/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[113, 139, 13, 143, 184, 24, 181],⟨areaIndex (0,2,8),true,(353753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[68, 137, 8, 143, 47, 169, 168],⟨areaIndex (1,2,7),true,(126317/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 141],⟨areaIndex (1,3,5),true,(152811/200000)⟩⟩,
   .regular ⟨.polynomial 38,[185, 14, 157],⟨areaIndex (0,2,5),true,(290401/1000000)⟩⟩, .regular ⟨.polynomial 39,[186, 175, 18],⟨areaIndex (0,2,9),true,(329349/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 175, 12],⟨areaIndex (0,4,9),true,(239883/500000)⟩⟩, .regular ⟨.polynomial 2,[12, 176, 144],⟨areaIndex (0,5,9),true,(361593/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(361593/1000000)⟩, ⟨areaIndex (0,4,9),true,(239883/500000)⟩, ⟨areaIndex (0,2,9),true,(329349/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(290401/1000000)⟩, ⟨areaIndex (1,3,5),true,(152811/200000)⟩, ⟨areaIndex (1,2,7),true,(126317/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(353753/1000000)⟩, ⟨areaIndex (2,5,8),true,(74619/500000)⟩, ⟨areaIndex (1,3,8),false,(693973/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2917/15625)⟩, ⟨areaIndex (3,4,7),true,(119803/1000000)⟩, ⟨areaIndex (0,7,8),true,(148501/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[11, 177, 142],⟨areaIndex (0,8,9),true,(334501/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 170, 164],⟨areaIndex (1,2,4),true,(312317/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[173, 171, 12],⟨areaIndex (1,3,4),true,(305803/1000000)⟩⟩, .regular ⟨.polynomial 45,[162, 15, 145],⟨areaIndex (2,8,9),true,(76773/250000)⟩⟩,
   .regular ⟨.polynomial 46,[157, 19, 150],⟨areaIndex (3,5,7),true,(325111/1000000)⟩⟩, .regular ⟨.polynomial 47,[158, 14, 149],⟨areaIndex (3,5,9),true,(23293/62500)⟩⟩,
   .regular ⟨.polynomial 48,[156, 26, 152],⟨areaIndex (4,5,7),true,(150457/500000)⟩⟩, .regular ⟨.polynomial 58,[199, 190, 13, 51, 143],⟨areaIndex (0,3,8),true,(140793/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 186, 197, 8, 142],⟨areaIndex (0,5,6),true,(104673/1000000)⟩⟩, .regular ⟨.polynomial 8,[205, 167, 39, 6, 135],⟨areaIndex (0,3,4),true,(167117/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 4, 14, 175, 93],⟨areaIndex (1,3,9),true,(147007/1000000)⟩⟩, .regular ⟨.polynomial 60,[28, 5, 0, 164, 137],⟨areaIndex (3,8,9),true,(4721/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4721/25000)⟩, ⟨areaIndex (1,3,9),true,(147007/1000000)⟩, ⟨areaIndex (0,3,4),true,(167117/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(104673/1000000)⟩, ⟨areaIndex (0,3,8),true,(140793/1000000)⟩, ⟨areaIndex (4,5,7),true,(150457/500000)⟩,
   ⟨areaIndex (3,5,9),true,(23293/62500)⟩, ⟨areaIndex (3,5,7),true,(325111/1000000)⟩, ⟨areaIndex (2,8,9),true,(76773/250000)⟩,
   ⟨areaIndex (1,3,4),true,(305803/1000000)⟩, ⟨areaIndex (1,2,4),true,(312317/1000000)⟩, ⟨areaIndex (0,8,9),true,(334501/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[205, 157, 189, 48, 129],⟨areaIndex (1,7,9),true,(6719/50000)⟩⟩, .regular ⟨.polynomial 61,[14, 158, 190, 37, 141],⟨areaIndex (4,7,9),true,(135337/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[160, 37, 173, 18, 21, 185, 22],⟨areaIndex (2,5,7),true,(28957/200000)⟩⟩, .regular ⟨.polynomial 18,[179, 208, 199, 20, 18, 184, 151],⟨areaIndex (1,5,7),true,(146833/500000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 169, 27, 174, 199, 11, 148],⟨areaIndex (4,7,8),true,(116211/1000000)⟩⟩, .regular ⟨.polynomial 20,[200, 11, 16, 175, 18, 170, 149],⟨areaIndex (4,8,9),true,(1519/8000)⟩⟩,
   .regular ⟨.polynomial 21,[214, 11, 48, 187, 213, 28, 144],⟨areaIndex (0,4,7),true,(10207/40000)⟩⟩, .regular ⟨.polynomial 54,[16, 165, 188, 172, 190, 169, 38],⟨areaIndex (1,5,8),true,(194369/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[212, 166, 50, 179, 23, 35, 103],⟨areaIndex (0,7,8),true,(29799/200000)⟩⟩, .regular ⟨.polynomial 56,[210, 12, 182],⟨areaIndex (0,2,5),true,(290673/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 203, 175],⟨areaIndex (0,3,5),true,(326793/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 200, 9],⟨areaIndex (0,4,9),true,(60439/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(60439/125000)⟩, ⟨areaIndex (0,3,5),true,(326793/1000000)⟩, ⟨areaIndex (0,2,5),true,(290673/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(29799/200000)⟩, ⟨areaIndex (1,5,8),true,(194369/1000000)⟩, ⟨areaIndex (0,4,7),true,(10207/40000)⟩,
   ⟨areaIndex (4,8,9),true,(1519/8000)⟩, ⟨areaIndex (4,7,8),true,(116211/1000000)⟩, ⟨areaIndex (1,5,7),true,(146833/500000)⟩,
   ⟨areaIndex (2,5,7),true,(28957/200000)⟩, ⟨areaIndex (4,7,9),true,(135337/1000000)⟩, ⟨areaIndex (1,7,9),true,(6719/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[3, 201, 166],⟨areaIndex (0,8,9),true,(66999/200000)⟩⟩, .regular ⟨.polynomial 57,[151, 5, 178],⟨areaIndex (1,3,8),false,(138607/200000)⟩⟩,
   .regular ⟨.polynomial 63,[189, 185, 9],⟨areaIndex (2,4,8),true,(302211/1000000)⟩⟩, .regular ⟨.polynomial 31,[180, 15, 171],⟨areaIndex (3,5,9),true,(9371/25000)⟩⟩,
   .regular ⟨.polynomial 64,[178, 11, 174],⟨areaIndex (4,5,7),true,(302211/1000000)⟩⟩, .regular ⟨.polynomial 32,[179, 11, 173],⟨areaIndex (4,5,9),true,(3007/8000)⟩⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 157] ⟨areaIndex (1,2,3),true,(2109/12500)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[101, 199, 210, 225, 33, 205, 43],⟨areaIndex (2,6,9),true,(145013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[168, 195, 13, 220, 165, 114],⟨areaIndex (3,4,7),false,(117563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[167, 1, 211, 222, 11, 33],⟨areaIndex (0,5,6),true,(104717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[165, 184, 215, 217, 230, 31, 38],⟨areaIndex (1,3,8),true,(462239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[166, 185, 216, 218, 228, 204, 19],⟨areaIndex (1,7,8),true,(164461/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(164461/1000000)⟩, ⟨areaIndex (1,3,8),true,(462239/1000000)⟩, ⟨areaIndex (0,5,6),true,(104717/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(117563/500000)⟩, ⟨areaIndex (2,6,9),true,(145013/1000000)⟩, ⟨areaIndex (1,2,3),true,(2109/12500)⟩,
   ⟨areaIndex (4,5,9),true,(3007/8000)⟩, ⟨areaIndex (4,5,7),true,(302211/1000000)⟩, ⟨areaIndex (3,5,9),true,(9371/25000)⟩,
   ⟨areaIndex (2,4,8),true,(302211/1000000)⟩, ⟨areaIndex (1,3,8),false,(138607/200000)⟩, ⟨areaIndex (0,8,9),true,(66999/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[167, 186, 217, 219, 222, 46, 31],⟨areaIndex (3,7,8),true,(140851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[165, 182, 214, 50, 13, 7],⟨areaIndex (4,7,9),true,(5499/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[165, 48, 207, 209, 233, 15, 222],⟨areaIndex (0,5,7),true,(176003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 2, 3, 210, 213, 204, 35],⟨areaIndex (2,7,9),true,(121729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[164, 2, 27, 209, 103, 223, 15],⟨areaIndex (0,7,8),true,(149571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[164, 183, 28, 5, 38, 197, 196],⟨areaIndex (3,4,7),true,(120191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[164, 192, 49, 15, 207, 197, 14],⟨areaIndex (3,8,9),true,(191157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[119, 189, 6, 196, 209, 28],⟨areaIndex (2,5,8),true,(149603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[164, 190, 27, 194, 235, 22, 232],⟨areaIndex (0,2,8),true,(8849/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[119, 188, 7, 194, 43, 220, 219],⟨areaIndex (1,2,7),true,(126777/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 192],⟨areaIndex (1,3,5),true,(764311/1000000)⟩⟩, .regular ⟨.polynomial 38,[236, 13, 208],⟨areaIndex (0,2,5),true,(290717/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(290717/1000000)⟩, ⟨areaIndex (1,3,5),true,(764311/1000000)⟩, ⟨areaIndex (1,2,7),true,(126777/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(8849/25000)⟩, ⟨areaIndex (2,5,8),true,(149603/1000000)⟩, ⟨areaIndex (3,8,9),true,(191157/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120191/1000000)⟩, ⟨areaIndex (0,7,8),true,(149571/1000000)⟩, ⟨areaIndex (2,7,9),true,(121729/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176003/1000000)⟩, ⟨areaIndex (4,7,9),true,(5499/40000)⟩, ⟨areaIndex (3,7,8),true,(140851/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[237, 226, 16],⟨areaIndex (0,2,9),true,(331013/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 226, 11],⟨areaIndex (0,4,9),true,(9713/20000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 227, 195],⟨areaIndex (0,5,9),true,(362003/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 228, 193],⟨areaIndex (0,8,9),true,(335571/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 221, 215],⟨areaIndex (1,2,4),true,(312777/1000000)⟩⟩, .regular ⟨.polynomial 43,[224, 222, 11],⟨areaIndex (1,3,4),true,(306191/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[213, 14, 196],⟨areaIndex (2,8,9),true,(307729/1000000)⟩⟩, .regular ⟨.polynomial 46,[208, 18, 201],⟨areaIndex (3,5,7),true,(326851/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[209, 13, 200],⟨areaIndex (3,5,9),true,(377157/1000000)⟩⟩, .regular ⟨.polynomial 58,[249, 240, 12, 47, 193],⟨areaIndex (0,3,8),true,(141963/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 236, 247, 7, 192],⟨areaIndex (0,5,6),true,(10479/100000)⟩⟩, .regular ⟨.polynomial 8,[255, 217, 36, 5, 185],⟨areaIndex (0,3,4),true,(167893/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(167893/1000000)⟩, ⟨areaIndex (0,5,6),true,(10479/100000)⟩, ⟨areaIndex (0,3,8),true,(141963/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(377157/1000000)⟩, ⟨areaIndex (3,5,7),true,(326851/1000000)⟩, ⟨areaIndex (2,8,9),true,(307729/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(306191/1000000)⟩, ⟨areaIndex (1,2,4),true,(312777/1000000)⟩, ⟨areaIndex (0,8,9),true,(335571/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(362003/1000000)⟩, ⟨areaIndex (0,4,9),true,(9713/20000)⟩, ⟨areaIndex (0,2,9),true,(331013/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 59,[29, 3, 13, 225, 143],⟨areaIndex (1,3,9),true,(148527/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 4, 0, 214, 187],⟨areaIndex (3,8,9),true,(19191/100000)⟩⟩,
   .regular ⟨.polynomial 13,[255, 207, 239, 46, 179],⟨areaIndex (1,7,9),true,(67353/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 208, 240, 33, 191],⟨areaIndex (4,7,9),true,(137817/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[210, 33, 223, 17, 20, 235, 38],⟨areaIndex (2,5,7),true,(145281/1000000)⟩⟩, .regular ⟨.polynomial 18,[229, 258, 249, 19, 17, 234, 201],⟨areaIndex (1,5,7),true,(293847/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[47, 219, 25, 224, 249, 10, 198],⟨areaIndex (4,7,8),true,(14629/125000)⟩⟩, .regular ⟨.polynomial 20,[250, 10, 15, 225, 17, 220, 199],⟨areaIndex (4,8,9),true,(191703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[264, 39, 45, 237, 263, 26, 194],⟨areaIndex (0,4,7),true,(256327/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 215, 238, 222, 240, 219, 36],⟨areaIndex (1,5,8),true,(194677/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[262, 216, 47, 229, 22, 33, 153],⟨areaIndex (0,7,8),true,(74907/500000)⟩⟩, .regular ⟨.polynomial 56,[260, 12, 232],⟨areaIndex (0,2,5),true,(29079/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(29079/100000)⟩, ⟨areaIndex (0,7,8),true,(74907/500000)⟩, ⟨areaIndex (1,5,8),true,(194677/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(256327/1000000)⟩, ⟨areaIndex (4,8,9),true,(191703/1000000)⟩, ⟨areaIndex (4,7,8),true,(14629/125000)⟩,
   ⟨areaIndex (1,5,7),true,(293847/1000000)⟩, ⟨areaIndex (2,5,7),true,(145281/1000000)⟩, ⟨areaIndex (4,7,9),true,(137817/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(67353/500000)⟩, ⟨areaIndex (3,8,9),true,(19191/100000)⟩, ⟨areaIndex (1,3,9),true,(148527/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[14, 253, 225],⟨areaIndex (0,3,5),true,(327963/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 250, 9],⟨areaIndex (0,4,9),true,(60893/125000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 251, 216],⟨areaIndex (0,8,9),true,(167907/500000)⟩⟩, .regular ⟨.polynomial 57,[201, 5, 228],⟨areaIndex (1,3,8),false,(692727/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[239, 235, 9],⟨areaIndex (2,4,8),true,(37879/125000)⟩⟩, .regular ⟨.polynomial 31,[230, 15, 221],⟨areaIndex (3,5,9),true,(37791/100000)⟩⟩,
   .regular ⟨.polynomial 64,[228, 11, 224],⟨areaIndex (4,5,7),true,(37879/125000)⟩⟩, .regular ⟨.polynomial 32,[229, 11, 223],⟨areaIndex (4,5,9),true,(377703/1000000)⟩⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [27, 207] ⟨areaIndex (1,2,3),true,(21121/125000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[151, 249, 260, 275, 32, 255, 41],⟨areaIndex (2,6,9),true,(72733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[218, 245, 13, 270, 215, 164],⟨areaIndex (3,4,7),false,(235033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[217, 1, 261, 272, 11, 32],⟨areaIndex (0,5,6),true,(104801/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(104801/1000000)⟩, ⟨areaIndex (3,4,7),false,(235033/1000000)⟩, ⟨areaIndex (2,6,9),true,(72733/500000)⟩,
   ⟨areaIndex (1,2,3),true,(21121/125000)⟩, ⟨areaIndex (4,5,9),true,(377703/1000000)⟩, ⟨areaIndex (4,5,7),true,(37879/125000)⟩,
   ⟨areaIndex (3,5,9),true,(37791/100000)⟩, ⟨areaIndex (2,4,8),true,(37879/125000)⟩, ⟨areaIndex (1,3,8),false,(692727/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(167907/500000)⟩, ⟨areaIndex (0,4,9),true,(60893/125000)⟩, ⟨areaIndex (0,3,5),true,(327963/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[215, 234, 265, 267, 280, 30, 37],⟨areaIndex (1,3,8),true,(462531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[216, 235, 266, 268, 278, 254, 19],⟨areaIndex (1,7,8),true,(32899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 236, 267, 269, 272, 44, 30],⟨areaIndex (3,7,8),true,(35311/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[215, 232, 264, 48, 13, 7],⟨areaIndex (4,7,9),true,(34587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[215, 46, 257, 259, 283, 15, 272],⟨areaIndex (0,5,7),true,(88117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 2, 3, 260, 263, 254, 34],⟨areaIndex (2,7,9),true,(121827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[214, 2, 27, 259, 153, 273, 15],⟨areaIndex (0,7,8),true,(74919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[214, 233, 28, 5, 37, 247, 246],⟨areaIndex (3,4,7),true,(1503/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[214, 242, 48, 15, 257, 247, 14],⟨areaIndex (3,8,9),true,(12031/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[169, 239, 6, 246, 259, 28],⟨areaIndex (2,5,8),true,(149687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[214, 240, 27, 244, 285, 22, 282],⟨areaIndex (0,2,8),true,(354003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[169, 238, 7, 244, 42, 270, 269],⟨areaIndex (1,2,7),true,(1982/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1982/15625)⟩, ⟨areaIndex (0,2,8),true,(354003/1000000)⟩, ⟨areaIndex (2,5,8),true,(149687/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12031/62500)⟩, ⟨areaIndex (3,4,7),true,(1503/12500)⟩, ⟨areaIndex (0,7,8),true,(74919/500000)⟩,
   ⟨areaIndex (2,7,9),true,(121827/1000000)⟩, ⟨areaIndex (0,5,7),true,(88117/500000)⟩, ⟨areaIndex (4,7,9),true,(34587/250000)⟩,
   ⟨areaIndex (3,7,8),true,(35311/250000)⟩, ⟨areaIndex (1,7,8),true,(32899/200000)⟩, ⟨areaIndex (1,3,8),true,(462531/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[10, 242],⟨areaIndex (1,3,5),true,(152869/200000)⟩⟩, .regular ⟨.polynomial 38,[286, 13, 258],⟨areaIndex (0,2,5),true,(290801/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[287, 276, 16],⟨areaIndex (0,2,9),true,(165733/500000)⟩⟩, .regular ⟨.polynomial 40,[30, 276, 11],⟨areaIndex (0,4,9),true,(19507/40000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 277, 245],⟨areaIndex (0,5,9),true,(181117/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 278, 243],⟨areaIndex (0,8,9),true,(167919/500000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 271, 265],⟨areaIndex (1,2,4),true,(19553/62500)⟩⟩, .regular ⟨.polynomial 43,[274, 272, 11],⟨areaIndex (1,3,4),true,(957/3125)⟩⟩,
   .regular ⟨.polynomial 45,[263, 14, 246],⟨areaIndex (2,8,9),true,(307827/1000000)⟩⟩, .regular ⟨.polynomial 46,[258, 18, 251],⟨areaIndex (3,5,7),true,(81811/250000)⟩⟩,
   .regular ⟨.polynomial 47,[259, 13, 250],⟨areaIndex (3,5,9),true,(5914/15625)⟩⟩, .regular ⟨.polynomial 58,[299, 290, 12, 47, 243],⟨areaIndex (0,3,8),true,(142287/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(142287/1000000)⟩, ⟨areaIndex (3,5,9),true,(5914/15625)⟩, ⟨areaIndex (3,5,7),true,(81811/250000)⟩,
   ⟨areaIndex (2,8,9),true,(307827/1000000)⟩, ⟨areaIndex (1,3,4),true,(957/3125)⟩, ⟨areaIndex (1,2,4),true,(19553/62500)⟩,
   ⟨areaIndex (0,8,9),true,(167919/500000)⟩, ⟨areaIndex (0,5,9),true,(181117/500000)⟩, ⟨areaIndex (0,4,9),true,(19507/40000)⟩,
   ⟨areaIndex (0,2,9),true,(165733/500000)⟩, ⟨areaIndex (0,2,5),true,(290801/1000000)⟩, ⟨areaIndex (1,3,5),true,(152869/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[10, 286, 297, 7, 242],⟨areaIndex (0,5,6),true,(2621/25000)⟩⟩, .regular ⟨.polynomial 8,[305, 267, 36, 5, 235],⟨areaIndex (0,3,4),true,(6731/40000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 3, 13, 275, 193],⟨areaIndex (1,3,9),true,(37221/250000)⟩⟩, .regular ⟨.polynomial 60,[26, 4, 0, 264, 237],⟨areaIndex (3,8,9),true,(12043/62500)⟩⟩,
   .regular ⟨.polynomial 13,[305, 257, 289, 46, 229],⟨areaIndex (1,7,9),true,(134749/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 258, 290, 33, 241],⟨areaIndex (4,7,9),true,(138433/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[260, 33, 273, 17, 20, 285, 38],⟨areaIndex (2,5,7),true,(72697/500000)⟩⟩, .regular ⟨.polynomial 18,[279, 308, 299, 19, 17, 284, 251],⟨areaIndex (1,5,7),true,(293879/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[47, 269, 25, 274, 299, 10, 248],⟨areaIndex (4,7,8),true,(58661/500000)⟩⟩, .regular ⟨.polynomial 20,[300, 10, 15, 275, 17, 270, 249],⟨areaIndex (4,8,9),true,(48071/250000)⟩⟩,
   .regular ⟨.polynomial 21,[314, 39, 45, 287, 313, 26, 244],⟨areaIndex (0,4,7),true,(257023/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 265, 288, 272, 290, 269, 36],⟨areaIndex (1,5,8),true,(97387/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(97387/500000)⟩, ⟨areaIndex (0,4,7),true,(257023/1000000)⟩, ⟨areaIndex (4,8,9),true,(48071/250000)⟩,
   ⟨areaIndex (4,7,8),true,(58661/500000)⟩, ⟨areaIndex (1,5,7),true,(293879/1000000)⟩, ⟨areaIndex (2,5,7),true,(72697/500000)⟩,
   ⟨areaIndex (4,7,9),true,(138433/1000000)⟩, ⟨areaIndex (1,7,9),true,(134749/1000000)⟩, ⟨areaIndex (3,8,9),true,(12043/62500)⟩,
   ⟨areaIndex (1,3,9),true,(37221/250000)⟩, ⟨areaIndex (0,3,4),true,(6731/40000)⟩, ⟨areaIndex (0,5,6),true,(2621/25000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[312, 266, 47, 279, 22, 33, 203],⟨areaIndex (0,7,8),true,(150073/1000000)⟩⟩, .regular ⟨.polynomial 56,[310, 12, 282],⟨areaIndex (0,2,5),true,(7271/25000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 303, 275],⟨areaIndex (0,3,5),true,(328287/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 300, 9],⟨areaIndex (0,4,9),true,(61057/125000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 301, 266],⟨areaIndex (0,8,9),true,(336073/1000000)⟩⟩, .regular ⟨.polynomial 57,[251, 5, 278],⟨areaIndex (1,3,8),false,(69263/100000)⟩⟩,
   .regular ⟨.polynomial 63,[289, 285, 9],⟨areaIndex (2,4,8),true,(151661/500000)⟩⟩, .regular ⟨.polynomial 31,[280, 15, 271],⟨areaIndex (3,5,9),true,(5917/15625)⟩⟩,
   .regular ⟨.polynomial 64,[278, 11, 274],⟨areaIndex (4,5,7),true,(151661/500000)⟩⟩, .regular ⟨.polynomial 32,[279, 11, 273],⟨areaIndex (4,5,9),true,(94571/250000)⟩⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [27, 257] ⟨areaIndex (1,2,3),true,(169007/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[201, 299, 310, 325, 32, 305, 41],⟨areaIndex (2,6,9),true,(72787/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(72787/500000)⟩, ⟨areaIndex (1,2,3),true,(169007/1000000)⟩, ⟨areaIndex (4,5,9),true,(94571/250000)⟩,
   ⟨areaIndex (4,5,7),true,(151661/500000)⟩, ⟨areaIndex (3,5,9),true,(5917/15625)⟩, ⟨areaIndex (2,4,8),true,(151661/500000)⟩,
   ⟨areaIndex (1,3,8),false,(69263/100000)⟩, ⟨areaIndex (0,8,9),true,(336073/1000000)⟩, ⟨areaIndex (0,4,9),true,(61057/125000)⟩,
   ⟨areaIndex (0,3,5),true,(328287/1000000)⟩, ⟨areaIndex (0,2,5),true,(7271/25000)⟩, ⟨areaIndex (0,7,8),true,(150073/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[268, 295, 13, 320, 265, 214],⟨areaIndex (3,4,7),false,(234977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[267, 1, 311, 322, 11, 32],⟨areaIndex (0,5,6),true,(104847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[265, 284, 315, 317, 330, 30, 37],⟨areaIndex (1,3,8),true,(57821/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[266, 285, 316, 318, 328, 304, 19],⟨areaIndex (1,7,8),true,(329/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[267, 286, 317, 319, 322, 44, 30],⟨areaIndex (3,7,8),true,(70663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[265, 282, 314, 48, 13, 7],⟨areaIndex (4,7,9),true,(138651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[265, 46, 307, 309, 333, 15, 322],⟨areaIndex (0,5,7),true,(88149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 2, 3, 310, 313, 304, 34],⟨areaIndex (2,7,9),true,(30461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[263, 282, 27, 4, 36, 296, 295],⟨areaIndex (3,4,7),true,(120247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[263, 291, 47, 14, 306, 296, 13],⟨areaIndex (3,8,9),true,(192863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[218, 288, 5, 295, 308, 27],⟨areaIndex (2,5,8),true,(74853/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[263, 289, 26, 293, 334, 21, 331],⟨areaIndex (0,2,8),true,(354021/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(354021/1000000)⟩, ⟨areaIndex (2,5,8),true,(74853/500000)⟩, ⟨areaIndex (3,8,9),true,(192863/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120247/1000000)⟩, ⟨areaIndex (2,7,9),true,(30461/250000)⟩, ⟨areaIndex (0,5,7),true,(88149/500000)⟩,
   ⟨areaIndex (4,7,9),true,(138651/1000000)⟩, ⟨areaIndex (3,7,8),true,(70663/500000)⟩, ⟨areaIndex (1,7,8),true,(329/2000)⟩,
   ⟨areaIndex (1,3,8),true,(57821/125000)⟩, ⟨areaIndex (0,5,6),true,(104847/1000000)⟩, ⟨areaIndex (3,4,7),false,(234977/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[218, 287, 6, 293, 41, 319, 318],⟨areaIndex (1,2,7),true,(126859/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 291],⟨areaIndex (1,3,5),true,(15287/20000)⟩⟩,
   .regular ⟨.polynomial 38,[335, 12, 307],⟨areaIndex (0,2,5),true,(290847/1000000)⟩⟩, .regular ⟨.polynomial 39,[336, 325, 15],⟨areaIndex (0,2,9),true,(165787/500000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 325, 10],⟨areaIndex (0,4,9),true,(244337/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 326, 294],⟨areaIndex (0,5,9),true,(181149/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 319, 313],⟨areaIndex (1,2,4),true,(312859/1000000)⟩⟩, .regular ⟨.polynomial 43,[322, 320, 10],⟨areaIndex (1,3,4),true,(306247/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[311, 12, 294],⟨areaIndex (2,8,9),true,(76961/250000)⟩⟩, .regular ⟨.polynomial 46,[306, 16, 299],⟨areaIndex (3,5,7),true,(163663/500000)⟩⟩,
   .regular ⟨.polynomial 47,[307, 12, 298],⟨areaIndex (3,5,9),true,(378863/1000000)⟩⟩, .regular ⟨.polynomial 58,[347, 338, 11, 45, 291],⟨areaIndex (0,3,8),true,(28489/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(28489/200000)⟩, ⟨areaIndex (3,5,9),true,(378863/1000000)⟩, ⟨areaIndex (3,5,7),true,(163663/500000)⟩,
   ⟨areaIndex (2,8,9),true,(76961/250000)⟩, ⟨areaIndex (1,3,4),true,(306247/1000000)⟩, ⟨areaIndex (1,2,4),true,(312859/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(181149/500000)⟩, ⟨areaIndex (0,4,9),true,(244337/500000)⟩, ⟨areaIndex (0,2,9),true,(165787/500000)⟩,
   ⟨areaIndex (0,2,5),true,(290847/1000000)⟩, ⟨areaIndex (1,3,5),true,(15287/20000)⟩, ⟨areaIndex (1,2,7),true,(126859/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[9, 334, 345, 6, 290],⟨areaIndex (0,5,6),true,(52429/500000)⟩⟩, .regular ⟨.polynomial 8,[353, 315, 34, 5, 283],⟨areaIndex (0,3,4),true,(84189/500000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 3, 12, 323, 241],⟨areaIndex (1,3,9),true,(148969/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 4, 0, 312, 285],⟨areaIndex (3,8,9),true,(192883/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[353, 305, 337, 44, 277],⟨areaIndex (1,7,9),true,(33689/250000)⟩⟩, .regular ⟨.polynomial 61,[12, 306, 338, 31, 289],⟨areaIndex (4,7,9),true,(69343/500000)⟩⟩,
   .regular ⟨.polynomial 52,[308, 31, 321, 16, 19, 333, 36],⟨areaIndex (2,5,7),true,(145423/1000000)⟩⟩, .regular ⟨.polynomial 18,[327, 356, 347, 18, 16, 332, 299],⟨areaIndex (1,5,7),true,(293887/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[45, 317, 43, 322, 347, 10, 296],⟨areaIndex (4,7,8),true,(29371/250000)⟩⟩, .regular ⟨.polynomial 20,[348, 10, 40, 323, 16, 318, 297],⟨areaIndex (4,8,9),true,(9627/50000)⟩⟩,
   .regular ⟨.polynomial 21,[362, 37, 43, 335, 361, 25, 292],⟨areaIndex (0,4,7),true,(12863/50000)⟩⟩, .regular ⟨.polynomial 54,[15, 313, 336, 320, 338, 317, 34],⟨areaIndex (1,5,8),true,(194823/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(194823/1000000)⟩, ⟨areaIndex (0,4,7),true,(12863/50000)⟩, ⟨areaIndex (4,8,9),true,(9627/50000)⟩,
   ⟨areaIndex (4,7,8),true,(29371/250000)⟩, ⟨areaIndex (1,5,7),true,(293887/1000000)⟩, ⟨areaIndex (2,5,7),true,(145423/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(69343/500000)⟩, ⟨areaIndex (1,7,9),true,(33689/250000)⟩, ⟨areaIndex (3,8,9),true,(192883/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(148969/1000000)⟩, ⟨areaIndex (0,3,4),true,(84189/500000)⟩, ⟨areaIndex (0,5,6),true,(52429/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[360, 314, 45, 327, 21, 31, 251],⟨areaIndex (0,7,8),true,(150139/1000000)⟩⟩, .regular ⟨.polynomial 56,[358, 12, 330],⟨areaIndex (0,2,5),true,(145429/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 351, 323],⟨areaIndex (0,3,5),true,(65689/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 348, 9],⟨areaIndex (0,4,9),true,(244473/500000)⟩⟩,
   .regular ⟨.polynomial 57,[298, 4, 325],⟨areaIndex (1,3,8),false,(692581/1000000)⟩⟩, .regular ⟨.polynomial 63,[336, 332, 8],⟨areaIndex (2,4,8),true,(75871/250000)⟩⟩,
   .regular ⟨.polynomial 31,[327, 14, 318],⟨areaIndex (3,5,9),true,(378883/1000000)⟩⟩, .regular ⟨.polynomial 64,[325, 10, 321],⟨areaIndex (4,5,7),true,(75871/250000)⟩⟩,
   .regular ⟨.polynomial 32,[326, 10, 320],⟨areaIndex (4,5,9),true,(18927/50000)⟩⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [26, 304] ⟨areaIndex (1,2,3),true,(169013/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[248, 346, 357, 372, 30, 352, 38],⟨areaIndex (2,6,9),true,(145599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[315, 342, 12, 367, 312, 261],⟨areaIndex (3,4,7),false,(117479/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(117479/500000)⟩, ⟨areaIndex (2,6,9),true,(145599/1000000)⟩, ⟨areaIndex (1,2,3),true,(169013/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(18927/50000)⟩, ⟨areaIndex (4,5,7),true,(75871/250000)⟩, ⟨areaIndex (3,5,9),true,(378883/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75871/250000)⟩, ⟨areaIndex (1,3,8),false,(692581/1000000)⟩, ⟨areaIndex (0,4,9),true,(244473/500000)⟩,
   ⟨areaIndex (0,3,5),true,(65689/200000)⟩, ⟨areaIndex (0,2,5),true,(145429/500000)⟩, ⟨areaIndex (0,7,8),true,(150139/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[314, 1, 358, 369, 10, 30],⟨areaIndex (0,5,6),true,(5243/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[312, 331, 362, 364, 374, 350, 17],⟨areaIndex (1,7,8),true,(82251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[313, 332, 363, 365, 368, 41, 28],⟨areaIndex (3,7,8),true,(70671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[311, 328, 360, 44, 11, 6],⟨areaIndex (4,7,9),true,(13877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[311, 43, 353, 355, 379, 13, 368],⟨areaIndex (0,5,7),true,(176329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 2, 3, 356, 359, 350, 32],⟨areaIndex (2,7,9),true,(121849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[309, 328, 25, 4, 34, 342, 341],⟨areaIndex (3,4,7),true,(15031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[309, 337, 44, 13, 352, 342, 12],⟨areaIndex (3,8,9),true,(38597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[264, 334, 5, 341, 354, 25],⟨areaIndex (2,5,8),true,(14971/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[309, 335, 24, 339, 380, 19, 377],⟨areaIndex (0,2,8),true,(88507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[264, 333, 6, 339, 39, 365, 364],⟨areaIndex (1,2,7),true,(126861/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 337],⟨areaIndex (1,3,5),true,(11943/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(11943/15625)⟩, ⟨areaIndex (1,2,7),true,(126861/1000000)⟩, ⟨areaIndex (0,2,8),true,(88507/250000)⟩,
   ⟨areaIndex (2,5,8),true,(14971/100000)⟩, ⟨areaIndex (3,8,9),true,(38597/200000)⟩, ⟨areaIndex (3,4,7),true,(15031/125000)⟩,
   ⟨areaIndex (2,7,9),true,(121849/1000000)⟩, ⟨areaIndex (0,5,7),true,(176329/1000000)⟩, ⟨areaIndex (4,7,9),true,(13877/100000)⟩,
   ⟨areaIndex (3,7,8),true,(70671/500000)⟩, ⟨areaIndex (1,7,8),true,(82251/500000)⟩, ⟨areaIndex (0,5,6),true,(5243/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[381, 11, 353],⟨areaIndex (0,2,5),true,(14543/50000)⟩⟩, .regular ⟨.polynomial 39,[382, 371, 14],⟨areaIndex (0,2,9),true,(331599/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 371, 339],⟨areaIndex (0,5,9),true,(362329/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 364, 358],⟨areaIndex (1,2,4),true,(312861/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[367, 365, 9],⟨areaIndex (1,3,4),true,(38281/125000)⟩⟩, .regular ⟨.polynomial 45,[356, 11, 339],⟨areaIndex (2,8,9),true,(307849/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[351, 15, 344],⟨areaIndex (3,5,7),true,(163671/500000)⟩⟩, .regular ⟨.polynomial 47,[352, 11, 343],⟨areaIndex (3,5,9),true,(75797/200000)⟩⟩,
   .regular ⟨.polynomial 58,[392, 383, 10, 42, 336],⟨areaIndex (0,3,8),true,(17811/125000)⟩⟩, .regular ⟨.polynomial 49,[8, 379, 390, 6, 335],⟨areaIndex (0,5,6),true,(20973/200000)⟩⟩,
   .regular ⟨.polynomial 8,[398, 360, 31, 5, 328],⟨areaIndex (0,3,4),true,(42107/250000)⟩⟩, .regular ⟨.polynomial 52,[349, 25, 362, 11, 14, 374, 30],⟨areaIndex (2,5,7),true,(29087/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29087/200000)⟩, ⟨areaIndex (0,3,4),true,(42107/250000)⟩, ⟨areaIndex (0,5,6),true,(20973/200000)⟩,
   ⟨areaIndex (0,3,8),true,(17811/125000)⟩, ⟨areaIndex (3,5,9),true,(75797/200000)⟩, ⟨areaIndex (3,5,7),true,(163671/500000)⟩,
   ⟨areaIndex (2,8,9),true,(307849/1000000)⟩, ⟨areaIndex (1,3,4),true,(38281/125000)⟩, ⟨areaIndex (1,2,4),true,(312861/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(362329/1000000)⟩, ⟨areaIndex (0,2,9),true,(331599/1000000)⟩, ⟨areaIndex (0,2,5),true,(14543/50000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 62,[37, 357, 35, 362, 387, 5, 336],⟨areaIndex (4,7,8),true,(23507/200000)⟩⟩, .regular ⟨.polynomial 21,[401, 29, 34, 374, 400, 18, 331],⟨areaIndex (0,4,7),true,(25739/100000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 352, 375, 359, 377, 356, 26],⟨areaIndex (1,5,8),true,(194839/1000000)⟩⟩, .regular ⟨.polynomial 55,[399, 353, 36, 366, 14, 24, 290],⟨areaIndex (0,7,8),true,(150163/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[397, 6, 369],⟨areaIndex (0,2,5),true,(58173/200000)⟩⟩, .regular ⟨.polynomial 25,[8, 390, 362],⟨areaIndex (0,3,5),true,(41061/125000)⟩⟩,
   .regular ⟨.polynomial 57,[336, 3, 363],⟨areaIndex (1,3,8),false,(138513/200000)⟩⟩, .regular ⟨.polynomial 63,[374, 370, 6],⟨areaIndex (2,4,8),true,(60707/200000)⟩⟩,
   .regular ⟨.polynomial 64,[362, 7, 358],⟨areaIndex (4,5,7),true,(60707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[283, 381, 392, 407, 19, 387, 27],⟨areaIndex (2,6,9),true,(29121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[348, 0, 392, 403, 5, 19],⟨areaIndex (0,5,6),true,(52433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[346, 365, 396, 398, 411, 18, 23],⟨areaIndex (1,3,8),true,(231287/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(231287/500000)⟩, ⟨areaIndex (0,5,6),true,(52433/500000)⟩, ⟨areaIndex (2,6,9),true,(29121/200000)⟩,
   ⟨areaIndex (4,5,7),true,(60707/200000)⟩, ⟨areaIndex (2,4,8),true,(60707/200000)⟩, ⟨areaIndex (1,3,8),false,(138513/200000)⟩,
   ⟨areaIndex (0,3,5),true,(41061/125000)⟩, ⟨areaIndex (0,2,5),true,(58173/200000)⟩, ⟨areaIndex (0,7,8),true,(150163/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(194839/1000000)⟩, ⟨areaIndex (0,4,7),true,(25739/100000)⟩, ⟨areaIndex (4,7,8),true,(23507/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[347, 366, 397, 399, 402, 29, 17],⟨areaIndex (3,7,8),true,(28269/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[344, 30, 386, 388, 412, 7, 401],⟨areaIndex (0,5,7),true,(88169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 36, 389, 392, 383, 20],⟨areaIndex (2,7,9),true,(2437/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[341, 369, 30, 7, 384, 374, 19],⟨areaIndex (3,8,9),true,(193037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[296, 366, 3, 373, 386, 16],⟨areaIndex (2,5,8),true,(149713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[341, 367, 16, 371, 412, 12, 409],⟨areaIndex (0,2,8),true,(354031/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[411, 7, 383],⟨areaIndex (0,2,5),true,(145433/500000)⟩⟩, .regular ⟨.polynomial 39,[412, 401, 9],⟨areaIndex (0,2,9),true,(66321/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 401, 369],⟨areaIndex (0,5,9),true,(181169/500000)⟩⟩, .regular ⟨.polynomial 46,[378, 8, 371],⟨areaIndex (3,5,7),true,(65469/200000)⟩⟩,
   .regular ⟨.polynomial 47,[379, 6, 370],⟨areaIndex (3,5,9),true,(379037/1000000)⟩⟩, .regular ⟨.polynomial 58,[419, 410, 5, 24, 363],⟨areaIndex (0,3,8),true,(142509/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(142509/1000000)⟩, ⟨areaIndex (3,5,9),true,(379037/1000000)⟩, ⟨areaIndex (3,5,7),true,(65469/200000)⟩,
   ⟨areaIndex (0,5,9),true,(181169/500000)⟩, ⟨areaIndex (0,2,9),true,(66321/200000)⟩, ⟨areaIndex (0,2,5),true,(145433/500000)⟩,
   ⟨areaIndex (0,2,8),true,(354031/1000000)⟩, ⟨areaIndex (2,5,8),true,(149713/1000000)⟩, ⟨areaIndex (3,8,9),true,(193037/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2437/20000)⟩, ⟨areaIndex (0,5,7),true,(88169/500000)⟩, ⟨areaIndex (3,7,8),true,(28269/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[5, 406, 417, 3, 362],⟨areaIndex (0,5,6),true,(104867/1000000)⟩⟩, .regular ⟨.polynomial 8,[425, 387, 19, 32, 355],⟨areaIndex (0,3,4),true,(168441/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 383, 22, 388, 413, 4, 362],⟨areaIndex (4,7,8),true,(2939/25000)⟩⟩, .regular ⟨.polynomial 21,[427, 18, 21, 400, 426, 44, 357],⟨areaIndex (0,4,7),true,(25743/100000)⟩⟩,
   .regular ⟨.polynomial 55,[424, 378, 22, 391, 9, 15, 315],⟨areaIndex (0,7,8),true,(150169/1000000)⟩⟩, .regular ⟨.polynomial 56,[422, 4, 394],⟨areaIndex (0,2,5),true,(290867/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 415, 387],⟨areaIndex (0,3,5),true,(328509/1000000)⟩⟩, .regular ⟨.polynomial 63,[398, 394, 4],⟨areaIndex (2,4,8),true,(7589/25000)⟩⟩,
   .regular ⟨.polynomial 64,[386, 5, 382],⟨areaIndex (4,5,7),true,(7589/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[307, 405, 416, 431, 13, 411, 18],⟨areaIndex (2,6,9),true,(72803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[372, 0, 416, 427, 4, 13],⟨areaIndex (0,5,6),true,(26217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[370, 389, 420, 422, 425, 52, 13],⟨areaIndex (3,7,8),true,(70673/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(70673/500000)⟩, ⟨areaIndex (0,5,6),true,(26217/250000)⟩, ⟨areaIndex (2,6,9),true,(72803/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7589/25000)⟩, ⟨areaIndex (2,4,8),true,(7589/25000)⟩, ⟨areaIndex (0,3,5),true,(328509/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(290867/1000000)⟩, ⟨areaIndex (0,7,8),true,(150169/1000000)⟩, ⟨areaIndex (0,4,7),true,(25743/100000)⟩,
   ⟨areaIndex (4,7,8),true,(2939/25000)⟩, ⟨areaIndex (0,3,4),true,(168441/1000000)⟩, ⟨areaIndex (0,5,6),true,(104867/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[362, 390, 19, 4, 405, 395, 13],⟨areaIndex (3,8,9),true,(24133/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[361, 387, 10, 391, 432, 7, 429],⟨areaIndex (0,2,8),true,(22127/62500)⟩⟩,
   .regular ⟨.polynomial 38,[431, 3, 403],⟨areaIndex (0,2,5),true,(72717/250000)⟩⟩, .regular ⟨.polynomial 39,[432, 421, 5],⟨areaIndex (0,2,9),true,(165803/500000)⟩⟩,
   .regular ⟨.polynomial 46,[397, 4, 390],⟨areaIndex (3,5,7),true,(163673/500000)⟩⟩, .regular ⟨.polynomial 47,[398, 4, 389],⟨areaIndex (3,5,9),true,(47383/125000)⟩⟩,
   .regular ⟨.polynomial 58,[438, 429, 4, 16, 382],⟨areaIndex (0,3,8),true,(28503/200000)⟩⟩, .regular ⟨.polynomial 62,[15, 400, 14, 405, 430, 2, 379],⟨areaIndex (4,7,8),true,(1837/15625)⟩⟩,
   .regular ⟨.polynomial 21,[444, 11, 13, 417, 443, 61, 374],⟨areaIndex (0,4,7),true,(5149/20000)⟩⟩, .regular ⟨.polynomial 25,[2, 430, 402],⟨areaIndex (0,3,5),true,(65703/200000)⟩⟩,
   .regular ⟨.polynomial 63,[413, 409, 2],⟨areaIndex (2,4,8),true,(18973/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[387, 414, 2, 439, 384, 333],⟨areaIndex (3,4,7),false,(234943/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(234943/1000000)⟩, ⟨areaIndex (2,4,8),true,(18973/62500)⟩, ⟨areaIndex (0,3,5),true,(65703/200000)⟩,
   ⟨areaIndex (0,4,7),true,(5149/20000)⟩, ⟨areaIndex (4,7,8),true,(1837/15625)⟩, ⟨areaIndex (0,3,8),true,(28503/200000)⟩,
   ⟨areaIndex (3,5,9),true,(47383/125000)⟩, ⟨areaIndex (3,5,7),true,(163673/500000)⟩, ⟨areaIndex (0,2,9),true,(165803/500000)⟩,
   ⟨areaIndex (0,2,5),true,(72717/250000)⟩, ⟨areaIndex (0,2,8),true,(22127/62500)⟩, ⟨areaIndex (3,8,9),true,(24133/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[379, 65, 421, 423, 447, 2, 436],⟨areaIndex (0,5,7),true,(176343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[375, 403, 32, 2, 418, 408, 7],⟨areaIndex (3,8,9),true,(48269/250000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 431, 399],⟨areaIndex (0,5,9),true,(362343/1000000)⟩⟩, .regular ⟨.polynomial 47,[408, 1, 399],⟨areaIndex (3,5,9),true,(94769/250000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 434, 445, 1, 390],⟨areaIndex (0,5,6),true,(104869/1000000)⟩⟩, .regular ⟨.polynomial 54,[60, 403, 426, 410, 428, 407, 5],⟨areaIndex (1,5,8),true,(194851/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(194851/1000000)⟩, ⟨areaIndex (0,5,6),true,(104869/1000000)⟩, ⟨areaIndex (3,5,9),true,(94769/250000)⟩,
   ⟨areaIndex (0,5,9),true,(362343/1000000)⟩, ⟨areaIndex (3,8,9),true,(48269/250000)⟩, ⟨areaIndex (0,5,7),true,(176343/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(165803/500000)⟩,
   ⟨areaIndex (0,5,6),true,(104869/1000000)⟩, ⟨areaIndex (0,5,9),true,(362343/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(312861/1000000)⟩, ⟨areaIndex (1,3,4),true,(38281/125000)⟩, ⟨areaIndex (1,3,8),true,(231287/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(194851/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(163673/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(94769/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage1
