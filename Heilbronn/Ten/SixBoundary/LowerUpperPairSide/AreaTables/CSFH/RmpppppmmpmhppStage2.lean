module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((84067/200000),(318567/500000)), ((210719/1000000),(281141/500000)), ((128743/200000),(875097/1000000)), ((36913/50000),(907/1000)), ((128743/200000),(173001/200000)), ((391339/500000),(1)), ((180913/1000000),(266439/500000)), ((27099/125000),(128929/250000)), ((235221/500000),(194553/250000)), ((385153/1000000),(628903/1000000)), ((85527/500000),(536821/1000000)), ((65581/100000),(222773/250000)), ((202493/250000),(1)), ((162427/1000000),(545597/1000000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (2,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,4,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(106369145847/200000000000)⟩, ⟨areaIndex (3,5,9),false,(190561401/250000000)⟩, ⟨areaIndex (2,5,9),false,(141498794571/200000000000)⟩,
   ⟨areaIndex (2,4,9),false,(71257/200000)⟩, ⟨areaIndex (2,4,5),false,(108399776703/125000000000)⟩, ⟨areaIndex (2,3,9),false,(53056038261/200000000000)⟩,
   ⟨areaIndex (1,8,9),false,(724963089857/1000000000000)⟩, ⟨areaIndex (1,7,9),false,(227097580511/500000000000)⟩, ⟨areaIndex (1,4,9),false,(179737689677/250000000000)⟩,
   ⟨areaIndex (1,4,5),false,(173001/200000)⟩, ⟨areaIndex (1,3,9),false,(587677322013/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(5870217163/12500000000)⟩, ⟨areaIndex (1,2,5),false,(332189/500000)⟩, ⟨areaIndex (1,2,3),false,(301295423/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(115933/200000)⟩, ⟨areaIndex (0,5,6),false,(30889072587/100000000000)⟩, ⟨areaIndex (0,4,9),false,(40137835477/50000000000)⟩,
   ⟨areaIndex (0,4,5),false,(20056524933/40000000000)⟩, ⟨areaIndex (0,3,9),false,(744573/1000000)⟩, ⟨areaIndex (0,3,5),false,(115933/200000)⟩,
   ⟨areaIndex (0,3,4),false,(3000095269/8000000000)⟩, ⟨areaIndex (0,2,9),false,(115642052009/200000000000)⟩, ⟨areaIndex (0,2,5),false,(101452620501/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(43542748959/50000000000)⟩, ⟨areaIndex (0,2,3),false,(436646463501/500000000000)⟩, ⟨areaIndex (0,1,9),false,(617845414897/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(494090896319/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(32593519553/100000000000)⟩, ⟨areaIndex (0,1,4),false,(377578557941/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(197218698553/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(371903970727/500000000000)⟩, ⟨areaIndex (2,3,4),true,(1654418999/12500000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(68701930411/125000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(189425639531/250000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(352835039707/1000000000000)⟩,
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
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (106369145847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (190561401/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (141498794571/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71257/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (108399776703/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (53056038261/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (724963089857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (227097580511/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (179737689677/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (173001/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (587677322013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (5870217163/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (332189/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (301295423/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (115933/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (30889072587/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (40137835477/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (20056524933/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (744573/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (115933/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (3000095269/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (115642052009/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (101452620501/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (43542748959/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436646463501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (617845414897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (494090896319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (32593519553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (377578557941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (197218698553/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (371903970727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (1654418999/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (68701930411/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (189425639531/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (352835039707/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (0,2,9) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 3 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 2 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 5 0 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,6,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(0,2,7),(0,2,5)]), ((-1023/1000),[(0,2,7)]), ((-1023/1000),[(2,5,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-20164/15625),[(0,1,3)]), ((20164/15625),[(0,1,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (0,2,5) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨1,0,3,6,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 8 1 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 3 2 5 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 8 1 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,2,5,6)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,6) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 5 0 4 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,4,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (4,5,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (2,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .affine (1,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 35],⟨areaIndex (1,7,8),false,(190277/500000)⟩⟩, .regular ⟨.polynomial 1,[25, 81, 54],⟨areaIndex (0,4,7),false,(99771/200000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 83, 72],⟨areaIndex (2,6,9),false,(392211/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 72, 37],⟨areaIndex (0,5,7),false,(78733/200000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 54, 43],⟨areaIndex (2,4,8),false,(681199/1000000)⟩⟩, .regular ⟨.polynomial 5,[93, 67, 92, 70, 16],⟨areaIndex (0,1,4),true,(415523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 66, 69, 68, 18],⟨areaIndex (1,5,7),true,(64723/250000)⟩⟩, .regular ⟨.polynomial 7,[91, 60, 87, 65, 31],⟨areaIndex (2,3,7),true,(29129/250000)⟩⟩,
   .regular ⟨.polynomial 8,[92, 59, 89, 65, 31],⟨areaIndex (2,3,6),true,(263603/1000000)⟩⟩, .regular ⟨.polynomial 9,[64, 57, 62, 59, 4],⟨areaIndex (2,5,7),true,(26861/250000)⟩⟩,
   .regular ⟨.polynomial 10,[98, 57, 89, 75, 21],⟨areaIndex (0,3,4),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 51, 87, 71, 20],⟨areaIndex (0,4,7),true,(164019/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(164019/1000000)⟩, ⟨areaIndex (0,3,4),true,(145229/1000000)⟩, ⟨areaIndex (2,5,7),true,(26861/250000)⟩,
   ⟨areaIndex (2,3,6),true,(263603/1000000)⟩, ⟨areaIndex (2,3,7),true,(29129/250000)⟩, ⟨areaIndex (1,5,7),true,(64723/250000)⟩,
   ⟨areaIndex (0,1,4),true,(415523/1000000)⟩, ⟨areaIndex (2,4,8),false,(681199/1000000)⟩, ⟨areaIndex (0,5,7),false,(78733/200000)⟩,
   ⟨areaIndex (2,6,9),false,(392211/1000000)⟩, ⟨areaIndex (0,4,7),false,(99771/200000)⟩, ⟨areaIndex (1,7,8),false,(190277/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 47, 2, 51, 12],⟨areaIndex (2,5,8),true,(70071/500000)⟩⟩, .regular ⟨.polynomial 13,[94, 49, 83, 64, 29],⟨areaIndex (2,6,9),true,(14/125)⟩⟩,
   .regular ⟨.polynomial 14,[99, 67, 94, 74, 12],⟨areaIndex (1,2,7),true,(52013/500000)⟩⟩, .regular ⟨.polynomial 15,[100, 49, 84, 8, 11],⟨areaIndex (1,7,9),true,(3971/31250)⟩⟩,
   .regular ⟨.polynomial 16,[4, 50, 85, 56, 12],⟨areaIndex (4,7,9),true,(104659/1000000)⟩⟩, .regular ⟨.polynomial 17,[60, 92, 52, 6, 59, 5, 35],⟨areaIndex (3,7,8),true,(21821/200000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 92, 51, 7, 59, 93, 36],⟨areaIndex (3,8,9),true,(72063/500000)⟩⟩, .regular ⟨.polynomial 19,[53, 13, 88, 81, 91, 79, 27],⟨areaIndex (0,5,7),true,(32187/200000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 105, 96, 5, 102, 80, 44],⟨areaIndex (1,5,7),true,(142731/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 8, 66, 103, 96, 78, 25],⟨areaIndex (0,3,8),true,(133157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 63, 90, 69, 96, 64, 42],⟨areaIndex (4,8,9),true,(36533/250000)⟩⟩, .regular ⟨.polynomial 23,[111, 63, 102, 83, 110, 69, 34],⟨areaIndex (0,4,7),true,(232783/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(232783/1000000)⟩, ⟨areaIndex (4,8,9),true,(36533/250000)⟩, ⟨areaIndex (0,3,8),true,(133157/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(142731/500000)⟩, ⟨areaIndex (0,5,7),true,(32187/200000)⟩, ⟨areaIndex (3,8,9),true,(72063/500000)⟩,
   ⟨areaIndex (3,7,8),true,(21821/200000)⟩, ⟨areaIndex (4,7,9),true,(104659/1000000)⟩, ⟨areaIndex (1,7,9),true,(3971/31250)⟩,
   ⟨areaIndex (1,2,7),true,(52013/500000)⟩, ⟨areaIndex (2,6,9),true,(14/125)⟩, ⟨areaIndex (2,5,8),true,(70071/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[112, 63, 88, 99, 111, 69, 44],⟨areaIndex (1,4,8),true,(61957/250000)⟩⟩, .regular ⟨.polynomial 25,[108, 60, 101, 73, 107, 62, 29],⟨areaIndex (0,7,8),true,(67133/500000)⟩⟩,
   .regular ⟨.polynomial 26,[107, 96, 12],⟨areaIndex (0,2,9),true,(149/500)⟩⟩, .regular ⟨.polynomial 27,[5, 100, 69],⟨areaIndex (0,3,5),true,(319157/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 97, 11],⟨areaIndex (0,4,9),true,(215221/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 98, 63],⟨areaIndex (0,5,9),true,(69387/200000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 99, 61],⟨areaIndex (0,8,9),true,(160133/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 91, 84],⟨areaIndex (1,2,4),true,(145013/500000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 14, 67],⟨areaIndex (3,5,7),true,(59021/200000)⟩⟩, .regular ⟨.polynomial 33,[75, 14, 66],⟨areaIndex (3,5,9),true,(165063/500000)⟩⟩,
   .regular ⟨.polynomial 34,[73, 11, 67],⟨areaIndex (4,5,9),true,(83033/250000)⟩⟩, .support 35 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [120, 34] ⟨areaIndex (0,1,8),true,(43803/250000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(43803/250000)⟩, ⟨areaIndex (4,5,9),true,(83033/250000)⟩, ⟨areaIndex (3,5,9),true,(165063/500000)⟩,
   ⟨areaIndex (3,5,7),true,(59021/200000)⟩, ⟨areaIndex (1,2,4),true,(145013/500000)⟩, ⟨areaIndex (0,8,9),true,(160133/500000)⟩,
   ⟨areaIndex (0,5,9),true,(69387/200000)⟩, ⟨areaIndex (0,4,9),true,(215221/500000)⟩, ⟨areaIndex (0,3,5),true,(319157/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(149/500)⟩, ⟨areaIndex (0,7,8),true,(67133/500000)⟩, ⟨areaIndex (1,4,8),true,(61957/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (0,2,7), areaIndex (0,2,5), areaIndex (2,5,7), (1023/1000)⟩ [116, 59] ⟨areaIndex (2,5,7),true,(28131/200000)⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,3),true,(78443/500000)⟩,
   .regular ⟨.polynomial 38,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 39,[94],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[70, 103, 118, 125, 13, 106, 96],⟨areaIndex (2,7,9),true,(117167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[68, 100, 112, 127, 14, 107, 0],⟨areaIndex (2,6,9),true,(68067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[67, 34, 120, 122, 117, 94, 87],⟨areaIndex (4,7,8),true,(112807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, true⟩,[67, 96, 19, 123, 125, 119],⟨areaIndex (0,5,7),true,(81981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[68, 97, 20, 124, 65, 4],⟨areaIndex (3,4,7),false,(236421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[69, 98, 21, 125, 65, 6, 92],⟨areaIndex (3,5,7),false,(551669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[68, 4, 116, 127, 128, 16],⟨areaIndex (0,5,6),true,(25169/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[69, 5, 117, 128, 72, 103],⟨areaIndex (2,3,6),false,(144353/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(144353/250000)⟩, ⟨areaIndex (0,5,6),true,(25169/250000)⟩, ⟨areaIndex (3,5,7),false,(551669/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(236421/1000000)⟩, ⟨areaIndex (0,5,7),true,(81981/500000)⟩, ⟨areaIndex (4,7,8),true,(112807/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(68067/500000)⟩, ⟨areaIndex (2,7,9),true,(117167/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(78443/500000)⟩, ⟨areaIndex (2,5,7),true,(28131/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,4,9, false⟩,[70, 6, 118, 129, 65, 51],⟨areaIndex (4,6,9),false,(60183/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[67, 88, 122, 124, 134, 109, 28],⟨areaIndex (1,7,8),true,(32639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[68, 89, 123, 125, 128, 96, 17],⟨areaIndex (3,7,8),true,(26097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[69, 90, 124, 126, 128, 95, 17],⟨areaIndex (3,8,9),true,(171479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[67, 86, 121, 8, 80, 78],⟨areaIndex (0,1,7),false,(471887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[68, 87, 122, 9, 42, 100, 97],⟨areaIndex (3,4,7),true,(101379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[69, 88, 123, 10, 25, 19],⟨areaIndex (4,7,9),true,(24469/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[67, 1, 115, 118, 142, 27, 131],⟨areaIndex (0,5,7),true,(8731/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[68, 2, 116, 119, 68],⟨areaIndex (1,3,7),false,(275239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[69, 3, 117, 120, 71, 17],⟨areaIndex (2,3,7),false,(424523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[66, 3, 42, 118, 22, 133, 27],⟨areaIndex (0,7,8),true,(34097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[65, 90, 43, 9, 124, 104, 103],⟨areaIndex (3,4,7),true,(5843/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5843/50000)⟩, ⟨areaIndex (0,7,8),true,(34097/250000)⟩, ⟨areaIndex (2,3,7),false,(424523/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(275239/1000000)⟩, ⟨areaIndex (0,5,7),true,(8731/50000)⟩, ⟨areaIndex (4,7,9),true,(24469/200000)⟩,
   ⟨areaIndex (3,4,7),true,(101379/1000000)⟩, ⟨areaIndex (0,1,7),false,(471887/1000000)⟩, ⟨areaIndex (3,8,9),true,(171479/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(26097/200000)⟩, ⟨areaIndex (1,7,8),true,(32639/200000)⟩, ⟨areaIndex (4,6,9),false,(60183/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 95, 9, 102, 148, 147, 145],⟨areaIndex (0,1,8),true,(225671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[15, 96, 10, 103, 72, 4],⟨areaIndex (1,3,8),false,(174063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 97, 11, 104, 119, 25],⟨areaIndex (2,5,8),true,(74551/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,7, false⟩,[17, 98, 12, 105, 17],⟨areaIndex (3,7,8),false,(365669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[15, 96, 9, 102, 32, 131, 130],⟨areaIndex (1,2,7),true,(61723/500000)⟩⟩, .support 40 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (20164/15625)⟩ [153, 77] ⟨areaIndex (0,1,4),true,(8829/20000)⟩,
   .regular ⟨.polynomial 0,[16, 101],⟨areaIndex (1,3,5),true,(152609/200000)⟩⟩, .regular ⟨.polynomial 41,[148, 20, 118],⟨areaIndex (0,2,5),true,(71669/250000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 138, 26],⟨areaIndex (0,2,9),true,(161067/500000)⟩⟩, .regular ⟨.polynomial 42,[45, 138, 14],⟨areaIndex (0,4,9),true,(7002/15625)⟩⟩,
   .regular ⟨.polynomial 3,[14, 139, 104],⟨areaIndex (0,5,9),true,(18031/50000)⟩⟩, .regular ⟨.polynomial 43,[12, 140, 102],⟨areaIndex (0,8,9),true,(80597/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(80597/250000)⟩, ⟨areaIndex (0,5,9),true,(18031/50000)⟩, ⟨areaIndex (0,4,9),true,(7002/15625)⟩,
   ⟨areaIndex (0,2,9),true,(161067/500000)⟩, ⟨areaIndex (0,2,5),true,(71669/250000)⟩, ⟨areaIndex (1,3,5),true,(152609/200000)⟩,
   ⟨areaIndex (0,1,4),true,(8829/20000)⟩, ⟨areaIndex (1,2,7),true,(61723/500000)⟩, ⟨areaIndex (3,7,8),false,(365669/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74551/500000)⟩, ⟨areaIndex (1,3,8),false,(174063/250000)⟩, ⟨areaIndex (0,1,8),true,(225671/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[7, 132, 125],⟨areaIndex (1,2,4),true,(154723/500000)⟩⟩, .regular ⟨.polynomial 45,[136, 133, 13],⟨areaIndex (1,3,4),true,(15143/50000)⟩⟩,
   .regular ⟨.polynomial 45,[86, 134, 14],⟨areaIndex (1,3,7),false,(129879/500000)⟩⟩, .regular ⟨.polynomial 46,[128, 123, 32],⟨areaIndex (2,4,8),true,(298807/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[124, 35, 107],⟨areaIndex (2,8,9),true,(303167/1000000)⟩⟩, .regular ⟨.polynomial 48,[119, 26, 112],⟨areaIndex (3,5,7),true,(63297/200000)⟩⟩,
   .regular ⟨.polynomial 49,[120, 26, 111],⟨areaIndex (3,5,9),true,(357479/1000000)⟩⟩, .regular ⟨.polynomial 50,[118, 36, 114],⟨areaIndex (4,5,7),true,(298807/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 150, 161, 9, 102],⟨areaIndex (0,5,6),true,(104111/1000000)⟩⟩, .regular ⟨.polynomial 52,[169, 140, 167, 144, 28],⟨areaIndex (1,3,6),true,(77551/500000)⟩⟩,
   .regular ⟨.polynomial 10,[170, 129, 54, 8, 93],⟨areaIndex (0,3,4),true,(20553/125000)⟩⟩, .regular ⟨.polynomial 53,[167, 4, 55, 139, 44],⟨areaIndex (0,3,9),true,(306253/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(306253/1000000)⟩, ⟨areaIndex (0,3,4),true,(20553/125000)⟩, ⟨areaIndex (1,3,6),true,(77551/500000)⟩,
   ⟨areaIndex (0,5,6),true,(104111/1000000)⟩, ⟨areaIndex (4,5,7),true,(298807/1000000)⟩, ⟨areaIndex (3,5,9),true,(357479/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(63297/200000)⟩, ⟨areaIndex (2,8,9),true,(303167/1000000)⟩, ⟨areaIndex (2,4,8),true,(298807/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(129879/500000)⟩, ⟨areaIndex (1,3,4),true,(15143/50000)⟩, ⟨areaIndex (1,2,4),true,(154723/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[46, 6, 147, 141, 95],⟨areaIndex (2,3,7),true,(121201/1000000)⟩⟩, .regular ⟨.polynomial 15,[170, 119, 154, 64, 81],⟨areaIndex (1,7,9),true,(133349/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 120, 155, 6, 82],⟨areaIndex (4,7,9),true,(125583/1000000)⟩⟩, .regular ⟨.polynomial 18,[129, 17, 120, 4, 8, 162, 105],⟨areaIndex (3,8,9),true,(179917/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 161, 135, 27, 21, 163, 97],⟨areaIndex (0,3,8),true,(69431/500000)⟩⟩, .regular ⟨.polynomial 56,[124, 51, 137, 22, 26, 152, 27],⟨areaIndex (2,5,7),true,(142793/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 24, 159, 152, 19, 150, 98],⟨areaIndex (0,5,7),true,(174847/1000000)⟩⟩, .regular ⟨.polynomial 57,[13, 66, 126, 17, 133, 151, 100],⟨areaIndex (3,7,8),true,(66617/500000)⟩⟩,
   .regular ⟨.polynomial 20,[147, 177, 168, 27, 24, 152, 116],⟨areaIndex (1,5,7),true,(292503/1000000)⟩⟩, .regular ⟨.polynomial 22,[168, 14, 21, 140, 23, 135, 113],⟨areaIndex (4,8,9),true,(45243/250000)⟩⟩,
   .regular ⟨.polynomial 23,[182, 14, 66, 154, 181, 34, 105],⟨areaIndex (0,4,7),true,(252877/1000000)⟩⟩, .regular ⟨.polynomial 58,[21, 130, 155, 137, 158, 134, 50],⟨areaIndex (1,5,8),true,(1923/10000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1923/10000)⟩, ⟨areaIndex (0,4,7),true,(252877/1000000)⟩, ⟨areaIndex (4,8,9),true,(45243/250000)⟩,
   ⟨areaIndex (1,5,7),true,(292503/1000000)⟩, ⟨areaIndex (3,7,8),true,(66617/500000)⟩, ⟨areaIndex (0,5,7),true,(174847/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142793/1000000)⟩, ⟨areaIndex (0,3,8),true,(69431/500000)⟩, ⟨areaIndex (3,8,9),true,(179917/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(125583/1000000)⟩, ⟨areaIndex (1,7,9),true,(133349/1000000)⟩, ⟨areaIndex (2,3,7),true,(121201/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[180, 131, 68, 144, 28, 4, 57],⟨areaIndex (0,7,8),true,(36499/250000)⟩⟩, .regular ⟨.polynomial 60,[178, 16, 148],⟨areaIndex (0,2,5),true,(290111/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 171, 140],⟨areaIndex (0,3,5),true,(162431/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 168, 12],⟨areaIndex (0,4,9),true,(23573/50000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 169, 134],⟨areaIndex (0,5,9),true,(360847/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 170, 132],⟨areaIndex (0,8,9),true,(82999/250000)⟩⟩,
   .regular ⟨.polynomial 61,[113, 6, 144],⟨areaIndex (1,3,8),false,(10861/15625)⟩⟩, .regular ⟨.polynomial 32,[145, 11, 138],⟨areaIndex (3,5,7),true,(159617/500000)⟩⟩,
   .regular ⟨.polynomial 33,[146, 16, 137],⟨areaIndex (3,5,9),true,(365917/1000000)⟩⟩, .regular ⟨.polynomial 34,[144, 11, 138],⟨areaIndex (4,5,9),true,(91743/250000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [33, 118] ⟨areaIndex (1,2,3),true,(5231/31250)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[137, 170, 185, 192, 38, 173, 163],⟨areaIndex (2,7,9),true,(30003/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30003/250000)⟩, ⟨areaIndex (1,2,3),true,(5231/31250)⟩, ⟨areaIndex (4,5,9),true,(91743/250000)⟩,
   ⟨areaIndex (3,5,9),true,(365917/1000000)⟩, ⟨areaIndex (3,5,7),true,(159617/500000)⟩, ⟨areaIndex (1,3,8),false,(10861/15625)⟩,
   ⟨areaIndex (0,8,9),true,(82999/250000)⟩, ⟨areaIndex (0,5,9),true,(360847/1000000)⟩, ⟨areaIndex (0,4,9),true,(23573/50000)⟩,
   ⟨areaIndex (0,3,5),true,(162431/500000)⟩, ⟨areaIndex (0,2,5),true,(290111/1000000)⟩, ⟨areaIndex (0,7,8),true,(36499/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[55, 167, 179, 194, 39, 174, 0],⟨areaIndex (2,6,9),true,(143481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[56, 168, 180, 195, 26, 35, 49],⟨areaIndex (3,4,6),true,(162891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,5, false⟩,[57, 169, 181, 196, 11, 43, 6],⟨areaIndex (3,5,6),true,(407809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[58, 170, 182, 197, 184, 15, 146],⟨areaIndex (5,6,8),true,(11257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[137, 27, 190, 192, 187, 36, 157],⟨areaIndex (4,7,8),true,(114917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[137, 166, 18, 193, 134, 73],⟨areaIndex (3,4,7),false,(234829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[136, 5, 184, 195, 198, 30],⟨areaIndex (0,3,6),true,(160881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[137, 6, 185, 196, 17, 14],⟨areaIndex (0,5,6),true,(1047/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[134, 155, 189, 191, 201, 176, 23],⟨areaIndex (1,7,8),true,(164501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[135, 156, 190, 192, 2, 7, 6],⟨areaIndex (3,6,8),true,(51763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[136, 157, 191, 193, 196, 58, 14],⟨areaIndex (3,7,8),true,(69693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[134, 153, 188, 28, 19, 13],⟨areaIndex (4,7,9),true,(26903/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(26903/200000)⟩, ⟨areaIndex (3,7,8),true,(69693/500000)⟩, ⟨areaIndex (3,6,8),true,(51763/250000)⟩,
   ⟨areaIndex (1,7,8),true,(164501/1000000)⟩, ⟨areaIndex (0,5,6),true,(1047/10000)⟩, ⟨areaIndex (0,3,6),true,(160881/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(234829/1000000)⟩, ⟨areaIndex (4,7,8),true,(114917/1000000)⟩, ⟨areaIndex (5,6,8),true,(11257/100000)⟩,
   ⟨areaIndex (3,5,6),true,(407809/1000000)⟩, ⟨areaIndex (3,4,6),true,(162891/1000000)⟩, ⟨areaIndex (2,6,9),true,(143481/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[132, 60, 180, 183, 207, 21, 196],⟨areaIndex (0,5,7),true,(703/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[18, 2, 4, 184, 187, 177, 44],⟨areaIndex (2,7,9),true,(60559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[130, 2, 36, 182, 61, 197, 20],⟨areaIndex (0,7,8),true,(148737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[129, 154, 37, 6, 49, 168, 167],⟨areaIndex (3,4,7),true,(119921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[128, 163, 61, 48, 180, 168, 19],⟨areaIndex (3,8,9),true,(187037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[79, 160, 6, 167, 136, 50],⟨areaIndex (1,3,8),false,(346821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[80, 161, 7, 168, 183, 36],⟨areaIndex (2,5,8),true,(74731/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[127, 162, 14, 166, 210, 29, 207],⟨areaIndex (0,2,8),true,(22123/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[79, 160, 8, 166, 55, 195, 194],⟨areaIndex (1,2,7),true,(126447/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 164],⟨areaIndex (1,3,5),true,(764351/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[211, 14, 181],⟨areaIndex (0,2,5),true,(2907/10000)⟩⟩, .regular ⟨.polynomial 2,[212, 201, 22],⟨areaIndex (0,2,9),true,(329481/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(329481/1000000)⟩, ⟨areaIndex (0,2,5),true,(2907/10000)⟩, ⟨areaIndex (1,3,5),true,(764351/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126447/1000000)⟩, ⟨areaIndex (0,2,8),true,(22123/62500)⟩, ⟨areaIndex (2,5,8),true,(74731/500000)⟩,
   ⟨areaIndex (1,3,8),false,(346821/500000)⟩, ⟨areaIndex (3,8,9),true,(187037/1000000)⟩, ⟨areaIndex (3,4,7),true,(119921/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(148737/1000000)⟩, ⟨areaIndex (2,7,9),true,(60559/500000)⟩, ⟨areaIndex (0,5,7),true,(703/4000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[37, 201, 12],⟨areaIndex (0,4,9),true,(60049/125000)⟩⟩, .regular ⟨.polynomial 3,[12, 202, 167],⟨areaIndex (0,5,9),true,(1447/4000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 203, 165],⟨areaIndex (0,8,9),true,(334737/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 195, 188],⟨areaIndex (1,2,4),true,(312447/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[199, 196, 12],⟨areaIndex (1,3,4),true,(305921/1000000)⟩⟩, .regular ⟨.polynomial 47,[185, 15, 168],⟨areaIndex (2,8,9),true,(153559/500000)⟩⟩,
   .regular ⟨.polynomial 62,[180, 20, 26],⟨areaIndex (3,5,6),true,(206311/500000)⟩⟩, .regular ⟨.polynomial 48,[181, 20, 174],⟨areaIndex (3,5,7),true,(162693/500000)⟩⟩,
   .regular ⟨.polynomial 49,[182, 15, 173],⟨areaIndex (3,5,9),true,(373037/1000000)⟩⟩, .regular ⟨.polynomial 50,[180, 28, 176],⟨areaIndex (4,5,7),true,(300917/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[226, 217, 14, 59, 166],⟨areaIndex (0,3,8),true,(28189/200000)⟩⟩, .regular ⟨.polynomial 51,[12, 213, 224, 9, 165],⟨areaIndex (0,5,6),true,(5247/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(5247/50000)⟩, ⟨areaIndex (0,3,8),true,(28189/200000)⟩, ⟨areaIndex (4,5,7),true,(300917/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(373037/1000000)⟩, ⟨areaIndex (3,5,7),true,(162693/500000)⟩, ⟨areaIndex (3,5,6),true,(206311/500000)⟩,
   ⟨areaIndex (2,8,9),true,(153559/500000)⟩, ⟨areaIndex (1,3,4),true,(305921/1000000)⟩, ⟨areaIndex (1,2,4),true,(312447/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(334737/1000000)⟩, ⟨areaIndex (0,5,9),true,(1447/4000)⟩, ⟨areaIndex (0,4,9),true,(60049/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[232, 191, 45, 7, 155],⟨areaIndex (0,3,4),true,(209/1250)⟩⟩, .regular ⟨.polynomial 53,[229, 4, 46, 201, 106],⟨areaIndex (0,3,9),true,(159371/500000)⟩⟩,
   .regular ⟨.polynomial 15,[231, 180, 215, 53, 142],⟨areaIndex (1,7,9),true,(33753/250000)⟩⟩, .regular ⟨.polynomial 64,[14, 181, 216, 41, 162],⟨areaIndex (4,7,9),true,(33987/250000)⟩⟩,
   .regular ⟨.polynomial 18,[190, 15, 181, 3, 7, 223, 166],⟨areaIndex (3,8,9),true,(189301/1000000)⟩⟩, .regular ⟨.polynomial 56,[184, 42, 197, 19, 22, 212, 23],⟨areaIndex (2,5,7),true,(72481/500000)⟩⟩,
   .regular ⟨.polynomial 20,[205, 235, 226, 21, 19, 210, 174],⟨areaIndex (1,5,7),true,(146947/500000)⟩⟩, .regular ⟨.polynomial 65,[56, 193, 28, 198, 226, 11, 171],⟨areaIndex (4,7,8),true,(58319/500000)⟩⟩,
   .regular ⟨.polynomial 22,[227, 11, 17, 199, 19, 194, 172],⟨areaIndex (4,8,9),true,(95313/500000)⟩⟩, .regular ⟨.polynomial 23,[241, 11, 54, 213, 240, 29, 164],⟨areaIndex (0,4,7),true,(127601/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 189, 214, 196, 217, 193, 40],⟨areaIndex (1,5,8),true,(3044/15625)⟩⟩, .regular ⟨.polynomial 59,[239, 190, 56, 203, 24, 36, 116],⟨areaIndex (0,7,8),true,(18643/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(18643/125000)⟩, ⟨areaIndex (1,5,8),true,(3044/15625)⟩, ⟨areaIndex (0,4,7),true,(127601/500000)⟩,
   ⟨areaIndex (4,8,9),true,(95313/500000)⟩, ⟨areaIndex (4,7,8),true,(58319/500000)⟩, ⟨areaIndex (1,5,7),true,(146947/500000)⟩,
   ⟨areaIndex (2,5,7),true,(72481/500000)⟩, ⟨areaIndex (3,8,9),true,(189301/1000000)⟩, ⟨areaIndex (4,7,9),true,(33987/250000)⟩,
   ⟨areaIndex (1,7,9),true,(33753/250000)⟩, ⟨areaIndex (0,3,9),true,(159371/500000)⟩, ⟨areaIndex (0,3,4),true,(209/1250)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 60,[237, 12, 207],⟨areaIndex (0,2,5),true,(14547/50000)⟩⟩, .regular ⟨.polynomial 27,[14, 230, 199],⟨areaIndex (0,3,5),true,(65389/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 227, 10],⟨areaIndex (0,4,9),true,(9683/20000)⟩⟩, .regular ⟨.polynomial 30,[3, 228, 190],⟨areaIndex (0,8,9),true,(41893/125000)⟩⟩,
   .regular ⟨.polynomial 61,[171, 5, 202],⟨areaIndex (1,3,8),false,(173147/250000)⟩⟩, .regular ⟨.polynomial 66,[214, 209, 9],⟨areaIndex (2,4,8),true,(151319/500000)⟩⟩,
   .regular ⟨.polynomial 33,[204, 13, 195],⟨areaIndex (3,5,9),true,(375301/1000000)⟩⟩, .regular ⟨.polynomial 67,[202, 11, 198],⟨areaIndex (4,5,7),true,(151319/500000)⟩⟩,
   .regular ⟨.polynomial 34,[203, 11, 197],⟨areaIndex (4,5,9),true,(188313/500000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [29, 177] ⟨areaIndex (1,2,3),true,(33803/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[113, 225, 237, 252, 34, 232, 44],⟨areaIndex (2,6,9),true,(145147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[114, 226, 238, 253, 22, 30, 43],⟨areaIndex (3,4,6),true,(33179/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(33179/200000)⟩, ⟨areaIndex (2,6,9),true,(145147/1000000)⟩, ⟨areaIndex (1,2,3),true,(33803/200000)⟩,
   ⟨areaIndex (4,5,9),true,(188313/500000)⟩, ⟨areaIndex (4,5,7),true,(151319/500000)⟩, ⟨areaIndex (3,5,9),true,(375301/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151319/500000)⟩, ⟨areaIndex (1,3,8),false,(173147/250000)⟩, ⟨areaIndex (0,8,9),true,(41893/125000)⟩,
   ⟨areaIndex (0,4,9),true,(9683/20000)⟩, ⟨areaIndex (0,3,5),true,(65389/200000)⟩, ⟨areaIndex (0,2,5),true,(14547/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[115, 227, 239, 254, 241, 13, 203],⟨areaIndex (5,6,8),true,(56533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[193, 222, 15, 249, 190, 129],⟨areaIndex (3,4,7),false,(58661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[192, 3, 240, 251, 254, 24],⟨areaIndex (0,3,6),true,(16289/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[193, 4, 241, 252, 14, 37],⟨areaIndex (0,5,6),true,(104979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[190, 211, 245, 247, 260, 35, 42],⟨areaIndex (1,3,8),true,(462927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[191, 212, 246, 248, 258, 233, 22],⟨areaIndex (1,7,8),true,(164759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[192, 213, 247, 249, 3, 6, 35],⟨areaIndex (3,6,8),true,(104883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[193, 214, 248, 250, 253, 51, 35],⟨areaIndex (3,7,8),true,(28219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[191, 210, 245, 55, 17, 11],⟨areaIndex (4,7,9),true,(1381/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[189, 53, 237, 240, 264, 19, 253],⟨areaIndex (0,5,7),true,(176163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 2, 4, 241, 244, 234, 40],⟨areaIndex (2,7,9),true,(121751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[187, 2, 32, 239, 118, 254, 19],⟨areaIndex (0,7,8),true,(74903/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74903/500000)⟩, ⟨areaIndex (2,7,9),true,(121751/1000000)⟩, ⟨areaIndex (0,5,7),true,(176163/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1381/10000)⟩, ⟨areaIndex (3,7,8),true,(28219/200000)⟩, ⟨areaIndex (3,6,8),true,(104883/500000)⟩,
   ⟨areaIndex (1,7,8),true,(164759/1000000)⟩, ⟨areaIndex (1,3,8),true,(462927/1000000)⟩, ⟨areaIndex (0,5,6),true,(104979/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(16289/100000)⟩, ⟨areaIndex (3,4,7),false,(58661/250000)⟩, ⟨areaIndex (5,6,8),true,(56533/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[186, 211, 33, 6, 43, 225, 224],⟨areaIndex (3,4,7),true,(60157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[185, 220, 54, 19, 237, 225, 18],⟨areaIndex (3,8,9),true,(95759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[136, 217, 6, 224, 239, 32],⟨areaIndex (2,5,8),true,(37457/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[183, 218, 31, 222, 266, 26, 263],⟨areaIndex (0,2,8),true,(177093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[135, 216, 7, 222, 48, 251, 250],⟨areaIndex (1,2,7),true,(12691/100000)⟩⟩, .regular ⟨.polynomial 0,[11, 220],⟨areaIndex (1,3,5),true,(764609/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[267, 14, 237],⟨areaIndex (0,2,5),true,(290979/1000000)⟩⟩, .regular ⟨.polynomial 2,[268, 257, 20],⟨areaIndex (0,2,9),true,(331147/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 257, 11],⟨areaIndex (0,4,9),true,(243151/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 258, 223],⟨areaIndex (0,5,9),true,(362163/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 259, 221],⟨areaIndex (0,8,9),true,(167903/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 251, 244],⟨areaIndex (1,2,4),true,(31291/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(31291/100000)⟩, ⟨areaIndex (0,8,9),true,(167903/500000)⟩, ⟨areaIndex (0,5,9),true,(362163/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(243151/500000)⟩, ⟨areaIndex (0,2,9),true,(331147/1000000)⟩, ⟨areaIndex (0,2,5),true,(290979/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(764609/1000000)⟩, ⟨areaIndex (1,2,7),true,(12691/100000)⟩, ⟨areaIndex (0,2,8),true,(177093/500000)⟩,
   ⟨areaIndex (2,5,8),true,(37457/250000)⟩, ⟨areaIndex (3,8,9),true,(95759/500000)⟩, ⟨areaIndex (3,4,7),true,(60157/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[255, 252, 11],⟨areaIndex (1,3,4),true,(153157/500000)⟩⟩, .regular ⟨.polynomial 47,[241, 14, 224],⟨areaIndex (2,8,9),true,(307751/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[236, 19, 25],⟨areaIndex (3,5,6),true,(51979/125000)⟩⟩, .regular ⟨.polynomial 48,[237, 19, 230],⟨areaIndex (3,5,7),true,(65419/200000)⟩⟩,
   .regular ⟨.polynomial 49,[238, 14, 229],⟨areaIndex (3,5,9),true,(188759/500000)⟩⟩, .regular ⟨.polynomial 63,[281, 272, 13, 52, 221],⟨areaIndex (0,3,8),true,(28423/200000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 268, 279, 8, 220],⟨areaIndex (0,5,6),true,(26263/250000)⟩⟩, .regular ⟨.polynomial 10,[287, 246, 41, 6, 210],⟨areaIndex (0,3,4),true,(167981/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[284, 3, 42, 256, 161],⟨areaIndex (0,3,9),true,(64477/200000)⟩⟩, .regular ⟨.polynomial 68,[35, 4, 15, 257, 162],⟨areaIndex (1,3,9),true,(37187/250000)⟩⟩,
   .regular ⟨.polynomial 69,[29, 5, 0, 244, 213],⟨areaIndex (3,8,9),true,(96183/500000)⟩⟩, .regular ⟨.polynomial 15,[288, 237, 272, 52, 199],⟨areaIndex (1,7,9),true,(135341/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(135341/1000000)⟩, ⟨areaIndex (3,8,9),true,(96183/500000)⟩, ⟨areaIndex (1,3,9),true,(37187/250000)⟩,
   ⟨areaIndex (0,3,9),true,(64477/200000)⟩, ⟨areaIndex (0,3,4),true,(167981/1000000)⟩, ⟨areaIndex (0,5,6),true,(26263/250000)⟩,
   ⟨areaIndex (0,3,8),true,(28423/200000)⟩, ⟨areaIndex (3,5,9),true,(188759/500000)⟩, ⟨areaIndex (3,5,7),true,(65419/200000)⟩,
   ⟨areaIndex (3,5,6),true,(51979/125000)⟩, ⟨areaIndex (2,8,9),true,(307751/1000000)⟩, ⟨areaIndex (1,3,4),true,(153157/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 64,[15, 238, 273, 39, 219],⟨areaIndex (4,7,9),true,(69223/500000)⟩⟩, .regular ⟨.polynomial 56,[240, 39, 253, 19, 22, 268, 44],⟨areaIndex (2,5,7),true,(36371/250000)⟩⟩,
   .regular ⟨.polynomial 20,[261, 291, 282, 21, 19, 266, 230],⟨areaIndex (1,5,7),true,(294073/1000000)⟩⟩, .regular ⟨.polynomial 65,[53, 249, 27, 254, 282, 11, 227],⟨areaIndex (4,7,8),true,(7341/62500)⟩⟩,
   .regular ⟨.polynomial 22,[283, 11, 17, 255, 19, 250, 228],⟨areaIndex (4,8,9),true,(12029/62500)⟩⟩, .regular ⟨.polynomial 23,[297, 45, 51, 269, 296, 28, 220],⟨areaIndex (0,4,7),true,(51331/200000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 245, 270, 252, 273, 249, 40],⟨areaIndex (1,5,8),true,(97563/500000)⟩⟩, .regular ⟨.polynomial 59,[295, 246, 53, 259, 24, 35, 172],⟨areaIndex (0,7,8),true,(37487/250000)⟩⟩,
   .regular ⟨.polynomial 60,[293, 13, 263],⟨areaIndex (0,2,5),true,(72763/250000)⟩⟩, .regular ⟨.polynomial 27,[15, 286, 255],⟨areaIndex (0,3,5),true,(65623/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 283, 9],⟨areaIndex (0,4,9),true,(488101/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 284, 246],⟨areaIndex (0,8,9),true,(83987/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(83987/250000)⟩, ⟨areaIndex (0,4,9),true,(488101/1000000)⟩, ⟨areaIndex (0,3,5),true,(65623/200000)⟩,
   ⟨areaIndex (0,2,5),true,(72763/250000)⟩, ⟨areaIndex (0,7,8),true,(37487/250000)⟩, ⟨areaIndex (1,5,8),true,(97563/500000)⟩,
   ⟨areaIndex (0,4,7),true,(51331/200000)⟩, ⟨areaIndex (4,8,9),true,(12029/62500)⟩, ⟨areaIndex (4,7,8),true,(7341/62500)⟩,
   ⟨areaIndex (1,5,7),true,(294073/1000000)⟩, ⟨areaIndex (2,5,7),true,(36371/250000)⟩, ⟨areaIndex (4,7,9),true,(69223/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 61,[227, 5, 258],⟨areaIndex (1,3,8),false,(346139/500000)⟩⟩, .regular ⟨.polynomial 33,[259, 14, 250],⟨areaIndex (3,5,9),true,(189183/500000)⟩⟩,
   .regular ⟨.polynomial 67,[257, 10, 253],⟨areaIndex (4,5,7),true,(9483/31250)⟩⟩, .regular ⟨.polynomial 34,[258, 10, 252],⟨areaIndex (4,5,9),true,(11827/31250)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 232] ⟨areaIndex (1,2,3),true,(33853/200000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[168, 280, 292, 307, 33, 287, 42],⟨areaIndex (2,6,9),true,(91/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[169, 281, 293, 308, 22, 29, 41],⟨areaIndex (3,4,6),true,(33273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[170, 282, 294, 309, 296, 12, 258],⟨areaIndex (5,6,8),true,(113127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[248, 277, 14, 304, 245, 184],⟨areaIndex (3,4,7),false,(234529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[247, 3, 295, 306, 309, 24],⟨areaIndex (0,3,6),true,(40869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[248, 4, 296, 307, 13, 36],⟨areaIndex (0,5,6),true,(105063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[245, 266, 300, 302, 315, 34, 41],⟨areaIndex (1,3,8),true,(463223/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(463223/1000000)⟩, ⟨areaIndex (0,5,6),true,(105063/1000000)⟩, ⟨areaIndex (0,3,6),true,(40869/250000)⟩,
   ⟨areaIndex (3,4,7),false,(234529/1000000)⟩, ⟨areaIndex (5,6,8),true,(113127/1000000)⟩, ⟨areaIndex (3,4,6),true,(33273/200000)⟩,
   ⟨areaIndex (2,6,9),true,(91/625)⟩, ⟨areaIndex (1,2,3),true,(33853/200000)⟩, ⟨areaIndex (4,5,9),true,(11827/31250)⟩,
   ⟨areaIndex (4,5,7),true,(9483/31250)⟩, ⟨areaIndex (3,5,9),true,(189183/500000)⟩, ⟨areaIndex (1,3,8),false,(346139/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[246, 267, 301, 303, 313, 288, 21],⟨areaIndex (1,7,8),true,(20599/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[247, 268, 302, 304, 3, 6, 34],⟨areaIndex (3,6,8),true,(210817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[248, 269, 303, 305, 308, 49, 34],⟨areaIndex (3,7,8),true,(28297/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[246, 265, 300, 53, 16, 11],⟨areaIndex (4,7,9),true,(139029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[244, 51, 292, 295, 319, 18, 308],⟨areaIndex (0,5,7),true,(88197/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[244, 275, 22, 5, 31, 15],⟨areaIndex (3,8,9),true,(192881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 3, 5, 297, 300, 290, 40],⟨areaIndex (2,7,9),true,(121849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[243, 3, 31, 295, 174, 310, 19],⟨areaIndex (0,7,8),true,(75041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[242, 267, 32, 7, 43, 281, 280],⟨areaIndex (3,4,7),true,(30091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[191, 272, 6, 279, 294, 31],⟨areaIndex (2,5,8),true,(37479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[238, 273, 30, 277, 321, 25, 318],⟨areaIndex (0,2,8),true,(354229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[190, 271, 7, 277, 47, 306, 305],⟨areaIndex (1,2,7),true,(63491/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(63491/500000)⟩, ⟨areaIndex (0,2,8),true,(354229/1000000)⟩, ⟨areaIndex (2,5,8),true,(37479/250000)⟩,
   ⟨areaIndex (3,4,7),true,(30091/250000)⟩, ⟨areaIndex (0,7,8),true,(75041/500000)⟩, ⟨areaIndex (2,7,9),true,(121849/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192881/1000000)⟩, ⟨areaIndex (0,5,7),true,(88197/500000)⟩, ⟨areaIndex (4,7,9),true,(139029/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(28297/200000)⟩, ⟨areaIndex (3,6,8),true,(210817/1000000)⟩, ⟨areaIndex (1,7,8),true,(20599/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[11, 275],⟨areaIndex (1,3,5),true,(382321/500000)⟩⟩, .regular ⟨.polynomial 41,[322, 14, 292],⟨areaIndex (0,2,5),true,(291063/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[323, 312, 20],⟨areaIndex (0,2,9),true,(829/2500)⟩⟩, .regular ⟨.polynomial 42,[33, 312, 11],⟨areaIndex (0,4,9),true,(122171/250000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 313, 278],⟨areaIndex (0,5,9),true,(181197/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 314, 276],⟨areaIndex (0,8,9),true,(168041/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 306, 299],⟨areaIndex (1,2,4),true,(156491/500000)⟩⟩, .regular ⟨.polynomial 45,[310, 307, 10],⟨areaIndex (1,3,4),true,(76591/250000)⟩⟩,
   .regular ⟨.polynomial 47,[296, 13, 279],⟨areaIndex (2,8,9),true,(307849/1000000)⟩⟩, .regular ⟨.polynomial 62,[291, 19, 25],⟨areaIndex (3,5,6),true,(26059/62500)⟩⟩,
   .regular ⟨.polynomial 48,[292, 19, 285],⟨areaIndex (3,5,7),true,(65497/200000)⟩⟩, .regular ⟨.polynomial 49,[293, 17, 284],⟨areaIndex (3,5,9),true,(378881/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378881/1000000)⟩, ⟨areaIndex (3,5,7),true,(65497/200000)⟩, ⟨areaIndex (3,5,6),true,(26059/62500)⟩,
   ⟨areaIndex (2,8,9),true,(307849/1000000)⟩, ⟨areaIndex (1,3,4),true,(76591/250000)⟩, ⟨areaIndex (1,2,4),true,(156491/500000)⟩,
   ⟨areaIndex (0,8,9),true,(168041/500000)⟩, ⟨areaIndex (0,5,9),true,(181197/500000)⟩, ⟨areaIndex (0,4,9),true,(122171/250000)⟩,
   ⟨areaIndex (0,2,9),true,(829/2500)⟩, ⟨areaIndex (0,2,5),true,(291063/1000000)⟩, ⟨areaIndex (1,3,5),true,(382321/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 63,[336, 327, 13, 52, 276],⟨areaIndex (0,3,8),true,(142441/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 323, 334, 8, 275],⟨areaIndex (0,5,6),true,(52551/500000)⟩⟩,
   .regular ⟨.polynomial 10,[342, 301, 40, 6, 265],⟨areaIndex (0,3,4),true,(42091/250000)⟩⟩, .regular ⟨.polynomial 53,[339, 3, 41, 311, 216],⟨areaIndex (0,3,9),true,(80887/250000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 4, 15, 312, 217],⟨areaIndex (1,3,9),true,(14911/100000)⟩⟩, .regular ⟨.polynomial 69,[29, 5, 0, 299, 268],⟨areaIndex (3,8,9),true,(96579/500000)⟩⟩,
   .regular ⟨.polynomial 15,[343, 292, 327, 51, 254],⟨areaIndex (1,7,9),true,(135383/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 293, 328, 39, 274],⟨areaIndex (4,7,9),true,(139123/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[295, 39, 308, 19, 22, 323, 43],⟨areaIndex (2,5,7),true,(145599/1000000)⟩⟩, .regular ⟨.polynomial 20,[316, 346, 337, 21, 19, 321, 285],⟨areaIndex (1,5,7),true,(58821/200000)⟩⟩,
   .regular ⟨.polynomial 65,[52, 304, 26, 309, 337, 11, 282],⟨areaIndex (4,7,8),true,(29449/250000)⟩⟩, .regular ⟨.polynomial 22,[338, 11, 17, 310, 19, 305, 283],⟨areaIndex (4,8,9),true,(19311/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(19311/100000)⟩, ⟨areaIndex (4,7,8),true,(29449/250000)⟩, ⟨areaIndex (1,5,7),true,(58821/200000)⟩,
   ⟨areaIndex (2,5,7),true,(145599/1000000)⟩, ⟨areaIndex (4,7,9),true,(139123/1000000)⟩, ⟨areaIndex (1,7,9),true,(135383/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96579/500000)⟩, ⟨areaIndex (1,3,9),true,(14911/100000)⟩, ⟨areaIndex (0,3,9),true,(80887/250000)⟩,
   ⟨areaIndex (0,3,4),true,(42091/250000)⟩, ⟨areaIndex (0,5,6),true,(52551/500000)⟩, ⟨areaIndex (0,3,8),true,(142441/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[352, 45, 50, 324, 351, 27, 275],⟨areaIndex (0,4,7),true,(5147/20000)⟩⟩, .regular ⟨.polynomial 58,[17, 300, 325, 307, 328, 304, 40],⟨areaIndex (1,5,8),true,(195241/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[350, 301, 52, 314, 24, 35, 227],⟨areaIndex (0,7,8),true,(75103/500000)⟩⟩, .regular ⟨.polynomial 60,[348, 13, 318],⟨areaIndex (0,2,5),true,(145551/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 341, 310],⟨areaIndex (0,3,5),true,(328441/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 338, 9],⟨areaIndex (0,4,9),true,(489473/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 339, 301],⟨areaIndex (0,8,9),true,(168103/500000)⟩⟩, .regular ⟨.polynomial 61,[282, 5, 313],⟨areaIndex (1,3,8),false,(692163/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[314, 14, 305],⟨areaIndex (3,5,9),true,(189579/500000)⟩⟩, .regular ⟨.polynomial 67,[312, 10, 308],⟨areaIndex (4,5,7),true,(75949/250000)⟩⟩,
   .regular ⟨.polynomial 34,[313, 10, 307],⟨areaIndex (4,5,9),true,(37911/100000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 287] ⟨areaIndex (1,2,3),true,(21163/125000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21163/125000)⟩, ⟨areaIndex (4,5,9),true,(37911/100000)⟩, ⟨areaIndex (4,5,7),true,(75949/250000)⟩,
   ⟨areaIndex (3,5,9),true,(189579/500000)⟩, ⟨areaIndex (1,3,8),false,(692163/1000000)⟩, ⟨areaIndex (0,8,9),true,(168103/500000)⟩,
   ⟨areaIndex (0,4,9),true,(489473/1000000)⟩, ⟨areaIndex (0,3,5),true,(328441/1000000)⟩, ⟨areaIndex (0,2,5),true,(145551/500000)⟩,
   ⟨areaIndex (0,7,8),true,(75103/500000)⟩, ⟨areaIndex (1,5,8),true,(195241/1000000)⟩, ⟨areaIndex (0,4,7),true,(5147/20000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[223, 335, 347, 362, 33, 342, 41],⟨areaIndex (2,6,9),true,(145709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[224, 336, 348, 363, 22, 29, 40],⟨areaIndex (3,4,6),true,(2081/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[225, 337, 349, 364, 351, 12, 313],⟨areaIndex (5,6,8),true,(113149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[303, 332, 14, 359, 300, 239],⟨areaIndex (3,4,7),false,(117237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[302, 3, 350, 361, 364, 24],⟨areaIndex (0,3,6),true,(163663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[303, 4, 351, 362, 13, 36],⟨areaIndex (0,5,6),true,(105109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[300, 321, 355, 357, 370, 34, 41],⟨areaIndex (1,3,8),true,(23163/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[301, 322, 356, 358, 368, 343, 21],⟨areaIndex (1,7,8),true,(82399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[302, 323, 357, 359, 3, 6, 34],⟨areaIndex (3,6,8),true,(105581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[303, 324, 358, 360, 363, 48, 34],⟨areaIndex (3,7,8),true,(70783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[301, 320, 355, 53, 16, 11],⟨areaIndex (4,7,9),true,(139353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[299, 50, 347, 350, 374, 18, 363],⟨areaIndex (0,5,7),true,(176459/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(176459/1000000)⟩, ⟨areaIndex (4,7,9),true,(139353/1000000)⟩, ⟨areaIndex (3,7,8),true,(70783/500000)⟩,
   ⟨areaIndex (3,6,8),true,(105581/500000)⟩, ⟨areaIndex (1,7,8),true,(82399/500000)⟩, ⟨areaIndex (1,3,8),true,(23163/50000)⟩,
   ⟨areaIndex (0,5,6),true,(105109/1000000)⟩, ⟨areaIndex (0,3,6),true,(163663/1000000)⟩, ⟨areaIndex (3,4,7),false,(117237/500000)⟩,
   ⟨areaIndex (5,6,8),true,(113149/1000000)⟩, ⟨areaIndex (3,4,6),true,(2081/12500)⟩, ⟨areaIndex (2,6,9),true,(145709/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[299, 330, 22, 5, 31, 15],⟨areaIndex (3,8,9),true,(24163/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 3, 5, 352, 355, 345, 40],⟨areaIndex (2,7,9),true,(121867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[296, 321, 31, 6, 42, 335, 334],⟨areaIndex (3,4,7),true,(12037/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[245, 326, 5, 333, 348, 30],⟨areaIndex (2,5,8),true,(29987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[292, 327, 29, 331, 375, 24, 372],⟨areaIndex (0,2,8),true,(44281/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[244, 325, 6, 331, 46, 360, 359],⟨areaIndex (1,2,7),true,(126993/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 329],⟨areaIndex (1,3,5),true,(95581/125000)⟩⟩, .regular ⟨.polynomial 41,[376, 13, 346],⟨areaIndex (0,2,5),true,(291109/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[377, 366, 19],⟨areaIndex (0,2,9),true,(331709/1000000)⟩⟩, .regular ⟨.polynomial 42,[32, 366, 10],⟨areaIndex (0,4,9),true,(489703/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 367, 332],⟨areaIndex (0,5,9),true,(362459/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 359, 352],⟨areaIndex (1,2,4),true,(312993/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(312993/1000000)⟩, ⟨areaIndex (0,5,9),true,(362459/1000000)⟩, ⟨areaIndex (0,4,9),true,(489703/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(331709/1000000)⟩, ⟨areaIndex (0,2,5),true,(291109/1000000)⟩, ⟨areaIndex (1,3,5),true,(95581/125000)⟩,
   ⟨areaIndex (1,2,7),true,(126993/1000000)⟩, ⟨areaIndex (0,2,8),true,(44281/125000)⟩, ⟨areaIndex (2,5,8),true,(29987/200000)⟩,
   ⟨areaIndex (3,4,7),true,(12037/100000)⟩, ⟨areaIndex (2,7,9),true,(121867/1000000)⟩, ⟨areaIndex (3,8,9),true,(24163/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[363, 360, 9],⟨areaIndex (1,3,4),true,(30637/100000)⟩⟩, .regular ⟨.polynomial 47,[349, 11, 332],⟨areaIndex (2,8,9),true,(307867/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[344, 17, 23],⟨areaIndex (3,5,6),true,(417311/1000000)⟩⟩, .regular ⟨.polynomial 48,[345, 17, 338],⟨areaIndex (3,5,7),true,(163783/500000)⟩⟩,
   .regular ⟨.polynomial 49,[346, 15, 337],⟨areaIndex (3,5,9),true,(47413/125000)⟩⟩, .regular ⟨.polynomial 63,[389, 380, 12, 50, 329],⟨areaIndex (0,3,8),true,(713/5000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 376, 387, 7, 328],⟨areaIndex (0,5,6),true,(657/6250)⟩⟩, .regular ⟨.polynomial 10,[395, 354, 38, 6, 318],⟨areaIndex (0,3,4),true,(168467/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[392, 3, 39, 364, 269],⟨areaIndex (0,3,9),true,(64781/200000)⟩⟩, .regular ⟨.polynomial 68,[33, 4, 14, 365, 270],⟨areaIndex (1,3,9),true,(74603/500000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 5, 0, 352, 321],⟨areaIndex (3,8,9),true,(96691/500000)⟩⟩, .regular ⟨.polynomial 15,[396, 345, 380, 49, 307],⟨areaIndex (1,7,9),true,(135391/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(135391/1000000)⟩, ⟨areaIndex (3,8,9),true,(96691/500000)⟩, ⟨areaIndex (1,3,9),true,(74603/500000)⟩,
   ⟨areaIndex (0,3,9),true,(64781/200000)⟩, ⟨areaIndex (0,3,4),true,(168467/1000000)⟩, ⟨areaIndex (0,5,6),true,(657/6250)⟩,
   ⟨areaIndex (0,3,8),true,(713/5000)⟩, ⟨areaIndex (3,5,9),true,(47413/125000)⟩, ⟨areaIndex (3,5,7),true,(163783/500000)⟩,
   ⟨areaIndex (3,5,6),true,(417311/1000000)⟩, ⟨areaIndex (2,8,9),true,(307867/1000000)⟩, ⟨areaIndex (1,3,4),true,(30637/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[14, 346, 381, 37, 327],⟨areaIndex (4,7,9),true,(13939/100000)⟩⟩, .regular ⟨.polynomial 56,[348, 37, 361, 18, 21, 376, 41],⟨areaIndex (2,5,7),true,(4551/31250)⟩⟩,
   .regular ⟨.polynomial 20,[369, 399, 390, 20, 18, 374, 338],⟨areaIndex (1,5,7),true,(294113/1000000)⟩⟩, .regular ⟨.polynomial 65,[50, 357, 48, 362, 390, 11, 335],⟨areaIndex (4,7,8),true,(117941/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[391, 11, 45, 363, 18, 358, 336],⟨areaIndex (4,8,9),true,(193361/1000000)⟩⟩, .regular ⟨.polynomial 23,[405, 43, 48, 377, 404, 26, 328],⟨areaIndex (0,4,7),true,(128811/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 353, 378, 360, 381, 357, 38],⟨areaIndex (1,5,8),true,(195289/1000000)⟩⟩, .regular ⟨.polynomial 59,[403, 354, 50, 367, 23, 33, 280],⟨areaIndex (0,7,8),true,(150273/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[401, 13, 371],⟨areaIndex (0,2,5),true,(3639/12500)⟩⟩, .regular ⟨.polynomial 27,[15, 394, 363],⟨areaIndex (0,3,5),true,(1643/5000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 391, 9],⟨areaIndex (0,4,9),true,(122503/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 392, 354],⟨areaIndex (0,8,9),true,(336273/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(336273/1000000)⟩, ⟨areaIndex (0,4,9),true,(122503/250000)⟩, ⟨areaIndex (0,3,5),true,(1643/5000)⟩,
   ⟨areaIndex (0,2,5),true,(3639/12500)⟩, ⟨areaIndex (0,7,8),true,(150273/1000000)⟩, ⟨areaIndex (1,5,8),true,(195289/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(128811/500000)⟩, ⟨areaIndex (4,8,9),true,(193361/1000000)⟩, ⟨areaIndex (4,7,8),true,(117941/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(294113/1000000)⟩, ⟨areaIndex (2,5,7),true,(4551/31250)⟩, ⟨areaIndex (4,7,9),true,(13939/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[335, 5, 366],⟨areaIndex (1,3,8),false,(138423/200000)⟩⟩, .regular ⟨.polynomial 33,[367, 14, 358],⟨areaIndex (3,5,9),true,(189691/500000)⟩⟩,
   .regular ⟨.polynomial 67,[365, 10, 361],⟨areaIndex (4,5,7),true,(303941/1000000)⟩⟩, .regular ⟨.polynomial 34,[366, 10, 360],⟨areaIndex (4,5,9),true,(379361/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 340] ⟨areaIndex (1,2,3),true,(16931/100000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[276, 388, 400, 415, 32, 395, 39],⟨areaIndex (2,6,9),true,(72867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[277, 389, 401, 416, 22, 29, 39],⟨areaIndex (3,4,6),true,(83253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[278, 390, 402, 417, 404, 12, 366],⟨areaIndex (5,6,8),true,(113159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[356, 385, 14, 412, 353, 292],⟨areaIndex (3,4,7),false,(58613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[355, 3, 403, 414, 417, 24],⟨areaIndex (0,3,6),true,(163721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[356, 4, 404, 415, 13, 35],⟨areaIndex (0,5,6),true,(52561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[353, 374, 408, 410, 423, 34, 40],⟨areaIndex (1,3,8),true,(92653/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(92653/200000)⟩, ⟨areaIndex (0,5,6),true,(52561/500000)⟩, ⟨areaIndex (0,3,6),true,(163721/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(58613/250000)⟩, ⟨areaIndex (5,6,8),true,(113159/1000000)⟩, ⟨areaIndex (3,4,6),true,(83253/500000)⟩,
   ⟨areaIndex (2,6,9),true,(72867/500000)⟩, ⟨areaIndex (1,2,3),true,(16931/100000)⟩, ⟨areaIndex (4,5,9),true,(379361/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(303941/1000000)⟩, ⟨areaIndex (3,5,9),true,(189691/500000)⟩, ⟨areaIndex (1,3,8),false,(138423/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[354, 375, 409, 411, 421, 396, 21],⟨areaIndex (1,7,8),true,(103/625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[355, 376, 410, 412, 3, 6, 34],⟨areaIndex (3,6,8),true,(26409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[356, 377, 411, 413, 416, 47, 34],⟨areaIndex (3,7,8),true,(70791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[354, 373, 408, 51, 16, 11],⟨areaIndex (4,7,9),true,(3487/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[352, 49, 400, 403, 427, 18, 416],⟨areaIndex (0,5,7),true,(17649/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[352, 383, 22, 5, 31, 15],⟨areaIndex (3,8,9),true,(193421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[17, 3, 5, 405, 408, 398, 40],⟨areaIndex (2,7,9),true,(121871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[349, 374, 31, 6, 42, 388, 387],⟨areaIndex (3,4,7),true,(120371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[298, 379, 5, 386, 401, 30],⟨areaIndex (2,5,8),true,(149941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[345, 380, 29, 384, 428, 24, 425],⟨areaIndex (0,2,8),true,(70851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[297, 378, 6, 384, 46, 413, 412],⟨areaIndex (1,2,7),true,(25399/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 382],⟨areaIndex (1,3,5),true,(15293/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(15293/20000)⟩, ⟨areaIndex (1,2,7),true,(25399/200000)⟩, ⟨areaIndex (0,2,8),true,(70851/200000)⟩,
   ⟨areaIndex (2,5,8),true,(149941/1000000)⟩, ⟨areaIndex (3,4,7),true,(120371/1000000)⟩, ⟨areaIndex (2,7,9),true,(121871/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193421/1000000)⟩, ⟨areaIndex (0,5,7),true,(17649/100000)⟩, ⟨areaIndex (4,7,9),true,(3487/25000)⟩,
   ⟨areaIndex (3,7,8),true,(70791/500000)⟩, ⟨areaIndex (3,6,8),true,(26409/125000)⟩, ⟨areaIndex (1,7,8),true,(103/625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[429, 13, 399],⟨areaIndex (0,2,5),true,(145561/500000)⟩⟩, .regular ⟨.polynomial 2,[430, 419, 19],⟨areaIndex (0,2,9),true,(165867/500000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 419, 10],⟨areaIndex (0,4,9),true,(245051/500000)⟩⟩, .regular ⟨.polynomial 3,[10, 420, 385],⟨areaIndex (0,5,9),true,(36249/100000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 412, 405],⟨areaIndex (1,2,4),true,(62599/200000)⟩⟩, .regular ⟨.polynomial 45,[416, 413, 9],⟨areaIndex (1,3,4),true,(306371/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[366, 414, 10],⟨areaIndex (1,3,7),false,(256247/1000000)⟩⟩, .regular ⟨.polynomial 47,[403, 12, 386],⟨areaIndex (2,8,9),true,(307871/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[398, 18, 24],⟨areaIndex (3,5,6),true,(417431/1000000)⟩⟩, .regular ⟨.polynomial 48,[399, 18, 392],⟨areaIndex (3,5,7),true,(163791/500000)⟩⟩,
   .regular ⟨.polynomial 49,[400, 16, 391],⟨areaIndex (3,5,9),true,(379421/1000000)⟩⟩, .regular ⟨.polynomial 63,[443, 434, 13, 51, 383],⟨areaIndex (0,3,8),true,(35661/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(35661/250000)⟩, ⟨areaIndex (3,5,9),true,(379421/1000000)⟩, ⟨areaIndex (3,5,7),true,(163791/500000)⟩,
   ⟨areaIndex (3,5,6),true,(417431/1000000)⟩, ⟨areaIndex (2,8,9),true,(307871/1000000)⟩, ⟨areaIndex (1,3,7),false,(256247/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(306371/1000000)⟩, ⟨areaIndex (1,2,4),true,(62599/200000)⟩, ⟨areaIndex (0,5,9),true,(36249/100000)⟩,
   ⟨areaIndex (0,4,9),true,(245051/500000)⟩, ⟨areaIndex (0,2,9),true,(165867/500000)⟩, ⟨areaIndex (0,2,5),true,(145561/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[11, 430, 441, 8, 382],⟨areaIndex (0,5,6),true,(105127/1000000)⟩⟩, .regular ⟨.polynomial 10,[449, 408, 39, 7, 372],⟨areaIndex (0,3,4),true,(168517/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[446, 3, 40, 418, 323],⟨areaIndex (0,3,9),true,(32401/100000)⟩⟩, .regular ⟨.polynomial 68,[34, 4, 15, 419, 324],⟨areaIndex (1,3,9),true,(14923/100000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 5, 0, 406, 375],⟨areaIndex (3,8,9),true,(193441/1000000)⟩⟩, .regular ⟨.polynomial 15,[450, 399, 434, 50, 361],⟨areaIndex (1,7,9),true,(135393/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 400, 435, 38, 381],⟨areaIndex (4,7,9),true,(69747/500000)⟩⟩, .regular ⟨.polynomial 56,[402, 38, 415, 19, 22, 430, 42],⟨areaIndex (2,5,7),true,(36411/250000)⟩⟩,
   .regular ⟨.polynomial 65,[50, 410, 48, 415, 443, 10, 388],⟨areaIndex (4,7,8),true,(58999/500000)⟩⟩, .regular ⟨.polynomial 22,[444, 10, 45, 416, 18, 411, 389],⟨areaIndex (4,8,9),true,(96727/500000)⟩⟩,
   .regular ⟨.polynomial 23,[458, 43, 48, 430, 457, 26, 381],⟨areaIndex (0,4,7),true,(12887/50000)⟩⟩, .regular ⟨.polynomial 58,[17, 406, 431, 413, 434, 410, 38],⟨areaIndex (1,5,8),true,(48827/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(48827/250000)⟩, ⟨areaIndex (0,4,7),true,(12887/50000)⟩, ⟨areaIndex (4,8,9),true,(96727/500000)⟩,
   ⟨areaIndex (4,7,8),true,(58999/500000)⟩, ⟨areaIndex (2,5,7),true,(36411/250000)⟩, ⟨areaIndex (4,7,9),true,(69747/500000)⟩,
   ⟨areaIndex (1,7,9),true,(135393/1000000)⟩, ⟨areaIndex (3,8,9),true,(193441/1000000)⟩, ⟨areaIndex (1,3,9),true,(14923/100000)⟩,
   ⟨areaIndex (0,3,9),true,(32401/100000)⟩, ⟨areaIndex (0,3,4),true,(168517/1000000)⟩, ⟨areaIndex (0,5,6),true,(105127/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 59,[456, 407, 50, 420, 23, 33, 333],⟨areaIndex (0,7,8),true,(150297/1000000)⟩⟩, .regular ⟨.polynomial 60,[454, 12, 424],⟨areaIndex (0,2,5),true,(291127/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 447, 416],⟨areaIndex (0,3,5),true,(82161/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 444, 8],⟨areaIndex (0,4,9),true,(245117/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 445, 407],⟨areaIndex (0,8,9),true,(336297/1000000)⟩⟩, .regular ⟨.polynomial 61,[388, 5, 419],⟨areaIndex (1,3,8),false,(10814/15625)⟩⟩,
   .regular ⟨.polynomial 33,[420, 13, 411],⟨areaIndex (3,5,9),true,(379441/1000000)⟩⟩, .regular ⟨.polynomial 67,[418, 10, 414],⟨areaIndex (4,5,7),true,(151999/500000)⟩⟩,
   .regular ⟨.polynomial 34,[419, 10, 413],⟨areaIndex (4,5,9),true,(189727/500000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 393] ⟨areaIndex (1,2,3),true,(169311/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[329, 441, 453, 468, 32, 448, 39],⟨areaIndex (2,6,9),true,(145739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[330, 442, 454, 469, 21, 29, 39],⟨areaIndex (3,4,6),true,(41629/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(41629/250000)⟩, ⟨areaIndex (2,6,9),true,(145739/1000000)⟩, ⟨areaIndex (1,2,3),true,(169311/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(189727/500000)⟩, ⟨areaIndex (4,5,7),true,(151999/500000)⟩, ⟨areaIndex (3,5,9),true,(379441/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(10814/15625)⟩, ⟨areaIndex (0,8,9),true,(336297/1000000)⟩, ⟨areaIndex (0,4,9),true,(245117/500000)⟩,
   ⟨areaIndex (0,3,5),true,(82161/250000)⟩, ⟨areaIndex (0,2,5),true,(291127/1000000)⟩, ⟨areaIndex (0,7,8),true,(150297/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[331, 443, 455, 470, 457, 12, 419],⟨areaIndex (5,6,8),true,(56581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[409, 438, 14, 465, 406, 345],⟨areaIndex (3,4,7),false,(234443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[408, 3, 456, 467, 470, 23],⟨areaIndex (0,3,6),true,(163737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[409, 4, 457, 468, 13, 35],⟨areaIndex (0,5,6),true,(13141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[406, 427, 461, 463, 476, 34, 40],⟨areaIndex (1,3,8),true,(231633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[407, 428, 462, 464, 2, 5, 32],⟨areaIndex (3,6,8),true,(105653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[408, 429, 463, 465, 468, 46, 32],⟨areaIndex (3,7,8),true,(28317/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[406, 425, 460, 50, 15, 10],⟨areaIndex (4,7,9),true,(13953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[404, 48, 452, 455, 479, 17, 468],⟨areaIndex (0,5,7),true,(176499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[404, 435, 21, 4, 29, 14],⟨areaIndex (3,8,9),true,(193451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[16, 3, 57, 457, 460, 450, 38],⟨areaIndex (2,7,9),true,(121873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[349, 430, 4, 437, 452, 27],⟨areaIndex (2,5,8),true,(149943/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(149943/1000000)⟩, ⟨areaIndex (2,7,9),true,(121873/1000000)⟩, ⟨areaIndex (3,8,9),true,(193451/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176499/1000000)⟩, ⟨areaIndex (4,7,9),true,(13953/100000)⟩, ⟨areaIndex (3,7,8),true,(28317/200000)⟩,
   ⟨areaIndex (3,6,8),true,(105653/500000)⟩, ⟨areaIndex (1,3,8),true,(231633/500000)⟩, ⟨areaIndex (0,5,6),true,(13141/125000)⟩,
   ⟨areaIndex (0,3,6),true,(163737/1000000)⟩, ⟨areaIndex (3,4,7),false,(234443/1000000)⟩, ⟨areaIndex (5,6,8),true,(56581/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[396, 431, 27, 435, 479, 22, 476],⟨areaIndex (0,2,8),true,(177129/500000)⟩⟩, .regular ⟨.polynomial 41,[478, 9, 448],⟨areaIndex (0,2,5),true,(36391/125000)⟩⟩,
   .regular ⟨.polynomial 2,[479, 468, 15],⟨areaIndex (0,2,9),true,(331739/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 468, 7],⟨areaIndex (0,4,9),true,(49027/100000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 469, 434],⟨areaIndex (0,5,9),true,(362499/1000000)⟩⟩, .regular ⟨.polynomial 70,[362, 5, 443],⟨areaIndex (2,3,8),false,(664057/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[450, 7, 433],⟨areaIndex (2,8,9),true,(307873/1000000)⟩⟩, .regular ⟨.polynomial 62,[445, 13, 18],⟨areaIndex (3,5,6),true,(104367/250000)⟩⟩,
   .regular ⟨.polynomial 48,[446, 13, 439],⟨areaIndex (3,5,7),true,(65517/200000)⟩⟩, .regular ⟨.polynomial 49,[447, 11, 438],⟨areaIndex (3,5,9),true,(379451/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[490, 481, 9, 44, 430],⟨areaIndex (0,3,8),true,(17833/125000)⟩⟩, .regular ⟨.polynomial 51,[9, 477, 488, 6, 429],⟨areaIndex (0,5,6),true,(10513/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(10513/100000)⟩, ⟨areaIndex (0,3,8),true,(17833/125000)⟩, ⟨areaIndex (3,5,9),true,(379451/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(65517/200000)⟩, ⟨areaIndex (3,5,6),true,(104367/250000)⟩, ⟨areaIndex (2,8,9),true,(307873/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(664057/1000000)⟩, ⟨areaIndex (0,5,9),true,(362499/1000000)⟩, ⟨areaIndex (0,4,9),true,(49027/100000)⟩,
   ⟨areaIndex (0,2,9),true,(331739/1000000)⟩, ⟨areaIndex (0,2,5),true,(36391/125000)⟩, ⟨areaIndex (0,2,8),true,(177129/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 10,[496, 455, 33, 54, 419],⟨areaIndex (0,3,4),true,(168531/1000000)⟩⟩, .regular ⟨.polynomial 53,[493, 3, 34, 465, 370],⟨areaIndex (0,3,9),true,(162019/500000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 5, 473, 467, 421],⟨areaIndex (2,3,7),true,(127129/1000000)⟩⟩, .regular ⟨.polynomial 68,[29, 5, 63, 467, 372],⟨areaIndex (1,3,9),true,(37309/250000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 6, 0, 454, 423],⟨areaIndex (3,8,9),true,(12091/62500)⟩⟩, .regular ⟨.polynomial 64,[13, 447, 482, 32, 428],⟨areaIndex (4,7,9),true,(8721/62500)⟩⟩,
   .regular ⟨.polynomial 56,[449, 32, 462, 66, 18, 477, 36],⟨areaIndex (2,5,7),true,(9103/62500)⟩⟩, .regular ⟨.polynomial 20,[470, 500, 491, 68, 17, 475, 439],⟨areaIndex (1,5,7),true,(73529/250000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 458, 43, 463, 491, 11, 436],⟨areaIndex (4,7,8),true,(118021/1000000)⟩⟩, .regular ⟨.polynomial 22,[492, 11, 40, 464, 17, 459, 437],⟨areaIndex (4,8,9),true,(19349/100000)⟩⟩,
   .regular ⟨.polynomial 23,[506, 38, 43, 478, 505, 74, 429],⟨areaIndex (0,4,7),true,(32223/125000)⟩⟩, .regular ⟨.polynomial 58,[65, 454, 479, 461, 482, 458, 33],⟨areaIndex (1,5,8),true,(48829/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(48829/250000)⟩, ⟨areaIndex (0,4,7),true,(32223/125000)⟩, ⟨areaIndex (4,8,9),true,(19349/100000)⟩,
   ⟨areaIndex (4,7,8),true,(118021/1000000)⟩, ⟨areaIndex (1,5,7),true,(73529/250000)⟩, ⟨areaIndex (2,5,7),true,(9103/62500)⟩,
   ⟨areaIndex (4,7,9),true,(8721/62500)⟩, ⟨areaIndex (3,8,9),true,(12091/62500)⟩, ⟨areaIndex (1,3,9),true,(37309/250000)⟩,
   ⟨areaIndex (2,3,7),true,(127129/1000000)⟩, ⟨areaIndex (0,3,9),true,(162019/500000)⟩, ⟨areaIndex (0,3,4),true,(168531/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 59,[504, 455, 45, 468, 22, 29, 381],⟨areaIndex (0,7,8),true,(150303/1000000)⟩⟩, .regular ⟨.polynomial 71,[445, 501, 2],⟨areaIndex (2,4,7),false,(334071/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[503, 14, 473],⟨areaIndex (0,2,5),true,(29113/100000)⟩⟩, .regular ⟨.polynomial 27,[16, 496, 465],⟨areaIndex (0,3,5),true,(41083/125000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 493, 10],⟨areaIndex (0,4,9),true,(6129/12500)⟩⟩, .regular ⟨.polynomial 30,[4, 494, 456],⟨areaIndex (0,8,9),true,(336303/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[437, 6, 468],⟨areaIndex (1,3,8),false,(86511/125000)⟩⟩, .regular ⟨.polynomial 33,[469, 14, 460],⟨areaIndex (3,5,9),true,(5929/15625)⟩⟩,
   .regular ⟨.polynomial 67,[467, 11, 463],⟨areaIndex (4,5,7),true,(304021/1000000)⟩⟩, .regular ⟨.polynomial 34,[468, 11, 462],⟨areaIndex (4,5,9),true,(37949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[377, 489, 501, 516, 31, 496, 35],⟨areaIndex (2,6,9),true,(145741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[378, 490, 502, 517, 22, 77, 87],⟨areaIndex (3,4,6),true,(166519/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(166519/1000000)⟩, ⟨areaIndex (2,6,9),true,(145741/1000000)⟩, ⟨areaIndex (4,5,9),true,(37949/100000)⟩,
   ⟨areaIndex (4,5,7),true,(304021/1000000)⟩, ⟨areaIndex (3,5,9),true,(5929/15625)⟩, ⟨areaIndex (1,3,8),false,(86511/125000)⟩,
   ⟨areaIndex (0,8,9),true,(336303/1000000)⟩, ⟨areaIndex (0,4,9),true,(6129/12500)⟩, ⟨areaIndex (0,3,5),true,(41083/125000)⟩,
   ⟨areaIndex (0,2,5),true,(29113/100000)⟩, ⟨areaIndex (2,4,7),false,(334071/1000000)⟩, ⟨areaIndex (0,7,8),true,(150303/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[379, 491, 503, 518, 505, 12, 467],⟨areaIndex (5,6,8),true,(28291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[457, 486, 14, 513, 454, 393],⟨areaIndex (3,4,7),false,(5861/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[456, 3, 504, 515, 518, 24],⟨areaIndex (0,3,6),true,(81871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[453, 474, 508, 510, 0, 3, 31],⟨areaIndex (3,6,8),true,(211317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[454, 475, 509, 511, 514, 92, 31],⟨areaIndex (3,7,8),true,(70793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[452, 471, 506, 44, 14, 439],⟨areaIndex (2,5,7),false,(433769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[453, 472, 507, 45, 13, 8],⟨areaIndex (4,7,9),true,(2791/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[451, 95, 499, 502, 526, 15, 515],⟨areaIndex (0,5,7),true,(176503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[451, 482, 20, 51, 28, 12],⟨areaIndex (3,8,9),true,(193459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[445, 12, 26, 494, 497, 485, 13],⟨areaIndex (3,7,9),true,(3093/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[396, 477, 5, 484, 500, 446, 20],⟨areaIndex (2,4,8),false,(608821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[443, 478, 26, 482, 526, 20, 523],⟨areaIndex (0,2,8),true,(354259/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(354259/1000000)⟩, ⟨areaIndex (2,4,8),false,(608821/1000000)⟩, ⟨areaIndex (3,7,9),true,(3093/25000)⟩,
   ⟨areaIndex (3,8,9),true,(193459/1000000)⟩, ⟨areaIndex (0,5,7),true,(176503/1000000)⟩, ⟨areaIndex (4,7,9),true,(2791/20000)⟩,
   ⟨areaIndex (2,5,7),false,(433769/1000000)⟩, ⟨areaIndex (3,7,8),true,(70793/500000)⟩, ⟨areaIndex (3,6,8),true,(211317/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(81871/500000)⟩, ⟨areaIndex (3,4,7),false,(5861/25000)⟩, ⟨areaIndex (5,6,8),true,(28291/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 2,[525, 514, 13],⟨areaIndex (0,2,9),true,(331741/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 514, 6],⟨areaIndex (0,4,9),true,(245167/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 515, 480],⟨areaIndex (0,5,9),true,(362503/1000000)⟩⟩, .regular ⟨.polynomial 62,[489, 11, 14],⟨areaIndex (3,5,6),true,(417481/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[490, 11, 483],⟨areaIndex (3,5,7),true,(163793/500000)⟩⟩, .regular ⟨.polynomial 49,[491, 8, 482],⟨areaIndex (3,5,9),true,(379459/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[534, 525, 6, 41, 474],⟨areaIndex (0,3,8),true,(14267/100000)⟩⟩, .regular ⟨.polynomial 72,[534, 521, 532, 5, 473],⟨areaIndex (0,4,6),true,(190489/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 522, 533, 5, 474],⟨areaIndex (0,5,6),true,(105131/1000000)⟩⟩, .regular ⟨.polynomial 10,[541, 500, 29, 99, 464],⟨areaIndex (0,3,4),true,(168537/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[538, 4, 30, 510, 415],⟨areaIndex (0,3,9),true,(162023/500000)⟩⟩, .regular ⟨.polynomial 68,[73, 5, 107, 511, 416],⟨areaIndex (1,3,9),true,(74619/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(74619/500000)⟩, ⟨areaIndex (0,3,9),true,(162023/500000)⟩, ⟨areaIndex (0,3,4),true,(168537/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(105131/1000000)⟩, ⟨areaIndex (0,4,6),true,(190489/1000000)⟩, ⟨areaIndex (0,3,8),true,(14267/100000)⟩,
   ⟨areaIndex (3,5,9),true,(379459/1000000)⟩, ⟨areaIndex (3,5,7),true,(163793/500000)⟩, ⟨areaIndex (3,5,6),true,(417481/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(362503/1000000)⟩, ⟨areaIndex (0,4,9),true,(245167/500000)⟩, ⟨areaIndex (0,2,9),true,(331741/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 69,[67, 6, 0, 498, 467],⟨areaIndex (3,8,9),true,(9673/50000)⟩⟩, .regular ⟨.polynomial 64,[11, 491, 526, 27, 472],⟨areaIndex (4,7,9),true,(4361/31250)⟩⟩,
   .regular ⟨.polynomial 56,[493, 76, 506, 110, 62, 521, 31],⟨areaIndex (2,5,7),true,(2913/20000)⟩⟩, .regular ⟨.polynomial 65,[40, 501, 38, 506, 534, 10, 479],⟨areaIndex (4,7,8),true,(118029/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[535, 10, 34, 507, 14, 502, 480],⟨areaIndex (4,8,9),true,(193503/1000000)⟩⟩, .regular ⟨.polynomial 23,[549, 32, 37, 521, 548, 117, 472],⟨areaIndex (0,4,7),true,(128901/500000)⟩⟩,
   .regular ⟨.polynomial 58,[108, 497, 522, 504, 525, 501, 28],⟨areaIndex (1,5,8),true,(97659/500000)⟩⟩, .regular ⟨.polynomial 59,[547, 498, 39, 511, 40, 26, 424],⟨areaIndex (0,7,8),true,(75153/500000)⟩⟩,
   .regular ⟨.polynomial 71,[488, 544, 2],⟨areaIndex (2,4,7),false,(334053/1000000)⟩⟩, .regular ⟨.polynomial 60,[546, 12, 516],⟨areaIndex (0,2,5),true,(291131/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 539, 508],⟨areaIndex (0,3,5),true,(32867/100000)⟩⟩, .regular ⟨.polynomial 28,[5, 536, 9],⟨areaIndex (0,4,9),true,(245177/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(245177/500000)⟩, ⟨areaIndex (0,3,5),true,(32867/100000)⟩, ⟨areaIndex (0,2,5),true,(291131/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(334053/1000000)⟩, ⟨areaIndex (0,7,8),true,(75153/500000)⟩, ⟨areaIndex (1,5,8),true,(97659/500000)⟩,
   ⟨areaIndex (0,4,7),true,(128901/500000)⟩, ⟨areaIndex (4,8,9),true,(193503/1000000)⟩, ⟨areaIndex (4,7,8),true,(118029/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2913/20000)⟩, ⟨areaIndex (4,7,9),true,(4361/31250)⟩, ⟨areaIndex (3,8,9),true,(9673/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 73,[479, 531, 19],⟨areaIndex (1,5,7),false,(279909/500000)⟩⟩, .regular ⟨.polynomial 61,[480, 6, 511],⟨areaIndex (1,3,8),false,(346043/500000)⟩⟩,
   .regular ⟨.polynomial 33,[512, 13, 503],⟨areaIndex (3,5,9),true,(18973/50000)⟩⟩, .regular ⟨.polynomial 67,[510, 11, 506],⟨areaIndex (4,5,7),true,(304029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[511, 11, 505],⟨areaIndex (4,5,9),true,(379503/1000000)⟩⟩, .support 74 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [70, 30] ⟨areaIndex (2,4,9),true,(124647/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[421, 533, 545, 560, 20, 120, 130],⟨areaIndex (3,4,6),true,(4163/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,5,9, false⟩,[499, 529, 23, 556, 490, 477, 2],⟨areaIndex (5,6,9),false,(550459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[500, 529, 14, 556, 497, 436],⟨areaIndex (3,4,7),false,(117219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[499, 46, 547, 558, 561, 22],⟨areaIndex (0,3,6),true,(163743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,1,3, true⟩,[500, 47, 548, 559, 508, 96, 22],⟨areaIndex (1,3,6),false,(15121/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[501, 48, 549, 560, 503, 5],⟨areaIndex (2,4,6),false,(142667/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(142667/250000)⟩, ⟨areaIndex (1,3,6),false,(15121/31250)⟩, ⟨areaIndex (0,3,6),true,(163743/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(117219/500000)⟩, ⟨areaIndex (5,6,9),false,(550459/1000000)⟩, ⟨areaIndex (3,4,6),true,(4163/25000)⟩,
   ⟨areaIndex (2,4,9),true,(124647/1000000)⟩, ⟨areaIndex (4,5,9),true,(379503/1000000)⟩, ⟨areaIndex (4,5,7),true,(304029/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(18973/50000)⟩, ⟨areaIndex (1,3,8),false,(346043/500000)⟩, ⟨areaIndex (1,5,7),false,(279909/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[498, 519, 553, 555, 2, 5, 32],⟨areaIndex (3,6,8),true,(5283/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[496, 515, 550, 41, 13, 8],⟨areaIndex (4,7,9),true,(139557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[493, 524, 19, 93, 26, 11],⟨areaIndex (3,8,9),true,(193461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[81, 46, 531, 72, 534, 35, 50],⟨areaIndex (5,6,7),true,(142303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[438, 519, 47, 526, 542, 488, 19],⟨areaIndex (2,4,8),false,(304409/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[439, 520, 48, 527, 542, 26],⟨areaIndex (2,5,8),true,(18743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[486, 521, 26, 525, 569, 20, 566],⟨areaIndex (0,2,8),true,(17713/50000)⟩⟩, .regular ⟨.polynomial 42,[25, 556, 5],⟨areaIndex (0,4,9),true,(490359/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[530, 7, 55],⟨areaIndex (3,5,6),true,(104371/250000)⟩⟩, .regular ⟨.polynomial 49,[531, 6, 522],⟨areaIndex (3,5,9),true,(379461/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[574, 565, 3, 36, 514],⟨areaIndex (0,3,8),true,(142673/1000000)⟩⟩, .regular ⟨.polynomial 10,[579, 538, 24, 137, 502],⟨areaIndex (0,3,4),true,(168539/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(168539/1000000)⟩, ⟨areaIndex (0,3,8),true,(142673/1000000)⟩, ⟨areaIndex (3,5,9),true,(379461/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(104371/250000)⟩, ⟨areaIndex (0,4,9),true,(490359/1000000)⟩, ⟨areaIndex (0,2,8),true,(17713/50000)⟩,
   ⟨areaIndex (2,5,8),true,(18743/125000)⟩, ⟨areaIndex (2,4,8),false,(304409/500000)⟩, ⟨areaIndex (5,6,7),true,(142303/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193461/1000000)⟩, ⟨areaIndex (4,7,9),true,(139557/1000000)⟩, ⟨areaIndex (3,6,8),true,(5283/25000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 53,[576, 2, 25, 548, 453],⟨areaIndex (0,3,9),true,(20253/62500)⟩⟩, .regular ⟨.polynomial 64,[5, 527, 562, 20, 508],⟨areaIndex (4,7,9),true,(69779/500000)⟩⟩,
   .regular ⟨.polynomial 56,[529, 112, 542, 146, 8, 557, 24],⟨areaIndex (2,5,7),true,(145651/1000000)⟩⟩, .regular ⟨.polynomial 65,[33, 537, 31, 542, 570, 46, 515],⟨areaIndex (4,7,8),true,(7377/62500)⟩⟩,
   .regular ⟨.polynomial 23,[584, 24, 29, 556, 583, 152, 507],⟨areaIndex (0,4,7),true,(257809/1000000)⟩⟩, .regular ⟨.polynomial 71,[521, 577, 0],⟨areaIndex (2,4,7),false,(167023/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 571, 540],⟨areaIndex (0,3,5),true,(328673/1000000)⟩⟩, .regular ⟨.polynomial 75,[559, 133, 5],⟨areaIndex (1,4,9),true,(367951/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[539, 4, 535],⟨areaIndex (4,5,7),true,(9501/31250)⟩⟩, .support 74 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [98, 16] ⟨areaIndex (2,4,9),true,(15581/125000)⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[463, 53, 7, 91, 516, 515],⟨areaIndex (1,2,7),false,(414499/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(414499/1000000)⟩, ⟨areaIndex (2,4,9),true,(15581/125000)⟩, ⟨areaIndex (4,5,7),true,(9501/31250)⟩,
   ⟨areaIndex (1,4,9),true,(367951/1000000)⟩, ⟨areaIndex (0,3,5),true,(328673/1000000)⟩, ⟨areaIndex (2,4,7),false,(167023/500000)⟩,
   ⟨areaIndex (0,4,7),true,(257809/1000000)⟩, ⟨areaIndex (4,7,8),true,(7377/62500)⟩, ⟨areaIndex (2,5,7),true,(145651/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(69779/500000)⟩, ⟨areaIndex (0,3,9),true,(20253/62500)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,4),false,(377578557941/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(32593519553/100000000000)⟩, ⟨areaIndex (0,1,7),false,(471887/1000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(436646463501/500000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(331741/1000000)⟩, ⟨areaIndex (0,2,9),false,(115642052009/200000000000)⟩, ⟨areaIndex (0,3,4),true,(168539/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(3000095269/8000000000)⟩, ⟨areaIndex (0,3,5),true,(328673/1000000)⟩, ⟨areaIndex (0,3,9),true,(20253/62500)⟩,
   ⟨areaIndex (0,3,9),false,(744573/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(257809/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(40137835477/50000000000)⟩, ⟨areaIndex (0,5,9),false,(115933/200000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(169311/1000000)⟩, ⟨areaIndex (1,2,4),true,(62599/200000)⟩, ⟨areaIndex (1,2,7),false,(414499/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(15293/20000)⟩, ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,6),true,(77551/500000)⟩,
   ⟨areaIndex (1,3,6),false,(15121/31250)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(256247/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(74619/500000)⟩, ⟨areaIndex (1,3,9),false,(587677322013/1000000000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(367951/1000000)⟩, ⟨areaIndex (1,4,9),false,(179737689677/250000000000)⟩,
   ⟨areaIndex (1,5,7),true,(73529/250000)⟩, ⟨areaIndex (1,5,7),false,(279909/500000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),false,(227097580511/500000000000)⟩, ⟨areaIndex (2,3,4),true,(1654418999/12500000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),true,(371903970727/500000000000)⟩, ⟨areaIndex (2,3,6),true,(263603/1000000)⟩, ⟨areaIndex (2,3,6),false,(144353/250000)⟩,
   ⟨areaIndex (2,3,7),true,(127129/1000000)⟩, ⟨areaIndex (2,3,7),false,(424523/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(53056038261/200000000000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,6),false,(142667/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(167023/500000)⟩,
   ⟨areaIndex (2,4,9),true,(15581/125000)⟩, ⟨areaIndex (2,4,9),false,(71257/200000)⟩, ⟨areaIndex (2,5,7),true,(145651/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(433769/1000000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(145741/1000000)⟩,
   ⟨areaIndex (2,6,9),false,(392211/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(117219/500000)⟩,
   ⟨areaIndex (3,5,6),true,(104371/250000)⟩, ⟨areaIndex (3,5,7),true,(163793/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(379461/1000000)⟩, ⟨areaIndex (3,5,9),false,(190561401/250000000)⟩, ⟨areaIndex (3,7,8),false,(365669/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3093/25000)⟩, ⟨areaIndex (4,5,7),true,(9501/31250)⟩, ⟨areaIndex (4,5,7),false,(106369145847/200000000000)⟩,
   ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(142303/1000000)⟩, ⟨areaIndex (5,6,9),false,(550459/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage2
