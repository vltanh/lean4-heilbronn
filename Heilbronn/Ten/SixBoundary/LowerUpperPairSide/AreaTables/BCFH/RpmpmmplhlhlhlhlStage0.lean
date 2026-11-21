module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmpLHLHLHLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhlhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31921/250000),(956703/4000000)), ((26653/250000),(568129/2000000)), ((169011/250000),(834099/1000000)), ((1127541/2000000),(688103/1000000)), ((169011/250000),(834099/1000000)), ((3545591/4000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((216177/500000),(635039/1000000)), ((51091/125000),(59283/100000)), ((845329/2000000),(310807/500000)), ((24339/31250),(444301/500000)), ((435597/500000),(1)), ((127707/1000000),(218679/800000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,6,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,4,6) true, Bracket.fact (1,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (0,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(61647422991/125000000000)⟩, ⟨areaIndex (3,4,5),false,(1530821266391/4000000000000)⟩, ⟨areaIndex (2,5,8),false,(2211343254757/4000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(834099/1000000)⟩, ⟨areaIndex (2,3,5),false,(197285976133/250000000000)⟩, ⟨areaIndex (1,5,9),false,(184506051387/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(834099/1000000)⟩, ⟨areaIndex (1,3,5),false,(241687009259/250000000000)⟩, ⟨areaIndex (1,2,5),false,(727487/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(727487/1000000)⟩, ⟨areaIndex (0,5,9),false,(218079/250000)⟩, ⟨areaIndex (0,5,7),false,(138488670081/250000000000)⟩,
   ⟨areaIndex (0,4,5),false,(181899475821/250000000000)⟩, ⟨areaIndex (0,3,5),false,(218079/250000)⟩, ⟨areaIndex (0,3,4),false,(288751169097/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(267679415127/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(181899475821/250000000000)⟩, ⟨areaIndex (0,2,4),false,(834099/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(123897004191/500000000000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(98249643531/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(1161687/4000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(2469178733609/4000000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(6358006412339/8000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(2779597974769/8000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(783959/2000000)⟩, ⟨areaIndex (1,2,3),true,(883945914819/4000000000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(1545497918809/4000000000000)⟩, ⟨areaIndex (0,2,7),true,(436066747029/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(169011/250000)⟩,
   ⟨areaIndex (0,2,3),true,(211248830903/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(87088026969/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (61647422991/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1530821266391/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (2211343254757/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (834099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (197285976133/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (184506051387/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (834099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (241687009259/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (727487/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (727487/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (138488670081/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (181899475821/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218079/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (288751169097/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (267679415127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (181899475821/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (834099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (123897004191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (98249643531/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (1161687/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (2469178733609/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (6358006412339/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (2779597974769/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (783959/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (883945914819/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1545497918809/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (436066747029/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169011/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (211248830903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (87088026969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,4,5,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 2 5 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 4 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 0 1 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,5)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,5,6)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-105741/100000),[(0,4,5)]), ((-105741/100000),[(0,5,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 0 1 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,6⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 4 2 5 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 7 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 0 1 2 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,2,5)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,3,5)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,5,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 6 1 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 9 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,5,7) 6

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 6 1 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 0 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,4,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,4,6) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 6 1 4 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 53, 25],⟨areaIndex (0,5,8),false,(270799/500000)⟩⟩, .regular ⟨.polynomial 1,[65, 55, 64, 58, 14],⟨areaIndex (0,1,4),true,(179763/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 52, 55, 54, 1],⟨areaIndex (0,4,6),true,(67569/500000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 40, 38, 5],⟨areaIndex (2,4,7),true,(132391/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 31, 60, 43, 8],⟨areaIndex (0,3,9),true,(9491/40000)⟩⟩, .regular ⟨.polynomial 5,[3, 30, 58, 49, 17],⟨areaIndex (1,4,8),true,(55841/500000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 31, 59, 44, 18],⟨areaIndex (2,4,8),true,(43779/250000)⟩⟩, .regular ⟨.polynomial 7,[63, 32, 61, 35, 8],⟨areaIndex (0,5,8),true,(337293/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 44, 50, 46, 16],⟨areaIndex (4,5,6),true,(88719/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 34, 47, 37, 10],⟨areaIndex (2,5,8),true,(318653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 65, 6, 74, 53, 70, 24],⟨areaIndex (1,2,7),true,(171091/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 66, 37, 75, 54, 67, 25],⟨areaIndex (1,5,7),true,(76917/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(76917/250000)⟩, ⟨areaIndex (1,2,7),true,(171091/1000000)⟩, ⟨areaIndex (2,5,8),true,(318653/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(88719/500000)⟩, ⟨areaIndex (0,5,8),true,(337293/1000000)⟩, ⟨areaIndex (2,4,8),true,(43779/250000)⟩,
   ⟨areaIndex (1,4,8),true,(55841/500000)⟩, ⟨areaIndex (0,3,9),true,(9491/40000)⟩, ⟨areaIndex (2,4,7),true,(132391/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(67569/500000)⟩, ⟨areaIndex (0,1,4),true,(179763/1000000)⟩, ⟨areaIndex (0,5,8),false,(270799/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 7, 32, 72, 46, 67, 25],⟨areaIndex (2,7,9),true,(20017/200000)⟩⟩, .regular ⟨.polynomial 13,[60, 10, 49, 11, 55, 72, 25],⟨areaIndex (1,2,6),true,(173919/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 8, 46, 58, 4, 57, 23],⟨areaIndex (5,7,8),true,(143731/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 47, 40, 73, 68, 50, 14],⟨areaIndex (2,4,7),true,(86289/500000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 36, 59, 67, 77, 40, 21],⟨areaIndex (0,4,7),true,(68803/500000)⟩⟩, .regular ⟨.polynomial 17,[77, 32, 56],⟨areaIndex (0,3,9),true,(123909/500000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 72, 19],⟨areaIndex (0,3,4),false,(280511/500000)⟩⟩, .regular ⟨.polynomial 18,[76, 73, 20],⟨areaIndex (0,3,5),true,(697669/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 63, 4],⟨areaIndex (1,2,4),true,(436669/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 63, 57],⟨areaIndex (1,2,5),true,(359919/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[57, 54, 7],⟨areaIndex (2,5,8),true,(329731/1000000)⟩⟩, .regular ⟨.polynomial 22,[58, 10, 43],⟨areaIndex (2,5,9),true,(57217/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(57217/200000)⟩, ⟨areaIndex (2,5,8),true,(329731/1000000)⟩, ⟨areaIndex (1,2,5),true,(359919/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(436669/1000000)⟩, ⟨areaIndex (0,3,5),true,(697669/1000000)⟩, ⟨areaIndex (0,3,4),false,(280511/500000)⟩,
   ⟨areaIndex (0,3,9),true,(123909/500000)⟩, ⟨areaIndex (0,4,7),true,(68803/500000)⟩, ⟨areaIndex (2,4,7),true,(86289/500000)⟩,
   ⟨areaIndex (5,7,8),true,(143731/1000000)⟩, ⟨areaIndex (1,2,6),true,(173919/1000000)⟩, ⟨areaIndex (2,7,9),true,(20017/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[49, 47, 9],⟨areaIndex (4,5,7),true,(329731/1000000)⟩⟩, .support 24 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (105741/100000)⟩ [79, 25] ⟨areaIndex (0,5,7),true,(92579/250000)⟩,
   .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 27] ⟨areaIndex (3,5,7),true,(103189/500000)⟩, .support 26 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [58, 27] ⟨areaIndex (3,4,7),true,(9031/62500)⟩,
   .regular ⟨.polynomial 27,[82],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 28,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[11, 2, 13, 85, 95, 79, 9],⟨areaIndex (1,2,7),true,(181361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[44, 4, 5, 86, 91, 2],⟨areaIndex (0,2,7),true,(63337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,9, false⟩,[45, 5, 6, 87, 14, 83],⟨areaIndex (0,7,9),true,(179193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[46, 6, 7, 88, 97, 78],⟨areaIndex (1,3,7),true,(62969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[46, 25, 86, 31, 99, 13, 12],⟨areaIndex (1,2,6),true,(93251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[47, 60, 27, 88, 6, 38],⟨areaIndex (2,5,8),false,(66521/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(66521/125000)⟩, ⟨areaIndex (1,2,6),true,(93251/500000)⟩, ⟨areaIndex (1,3,7),true,(62969/500000)⟩,
   ⟨areaIndex (0,7,9),true,(179193/1000000)⟩, ⟨areaIndex (0,2,7),true,(63337/250000)⟩, ⟨areaIndex (1,2,7),true,(181361/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(9031/62500)⟩,
   ⟨areaIndex (3,5,7),true,(103189/500000)⟩, ⟨areaIndex (0,5,7),true,(92579/250000)⟩, ⟨areaIndex (4,5,7),true,(329731/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 61, 28, 89, 18, 65, 63],⟨areaIndex (3,8,9),true,(69011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[47, 57, 4, 11, 94, 68, 66],⟨areaIndex (3,4,7),true,(32497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,5, true⟩,[46, 74, 80, 3, 101, 9],⟨areaIndex (0,5,6),true,(100607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,2,4, true⟩,[47, 75, 81, 4, 48, 42],⟨areaIndex (2,4,6),false,(356921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 13, 28, 6, 86, 79, 16],⟨areaIndex (2,7,9),true,(118153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 66, 18, 34, 12, 95],⟨areaIndex (0,5,8),true,(351727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 27, 74, 77, 81, 69, 5],⟨areaIndex (3,7,9),true,(16921/125000)⟩⟩, .regular ⟨.polynomial 29,[98, 26, 5],⟨areaIndex (0,3,4),true,(393091/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 87, 28],⟨areaIndex (1,2,4),true,(446939/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 4, 65],⟨areaIndex (2,5,9),true,(304153/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[110, 100, 109, 2, 59],⟨areaIndex (0,1,4),true,(564/3125)⟩⟩, .regular ⟨.polynomial 2,[101, 97, 100, 8, 46],⟨areaIndex (0,4,6),true,(27289/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(27289/200000)⟩, ⟨areaIndex (0,1,4),true,(564/3125)⟩, ⟨areaIndex (2,5,9),true,(304153/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(446939/1000000)⟩, ⟨areaIndex (0,3,4),true,(393091/1000000)⟩, ⟨areaIndex (3,7,9),true,(16921/125000)⟩,
   ⟨areaIndex (0,5,8),true,(351727/1000000)⟩, ⟨areaIndex (2,7,9),true,(118153/1000000)⟩, ⟨areaIndex (2,4,6),false,(356921/500000)⟩,
   ⟨areaIndex (0,5,6),true,(100607/1000000)⟩, ⟨areaIndex (3,4,7),true,(32497/200000)⟩, ⟨areaIndex (3,8,9),true,(69011/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[113, 2, 19, 94, 56],⟨areaIndex (0,2,9),true,(127601/1000000)⟩⟩, .regular ⟨.polynomial 4,[109, 76, 29, 88, 19],⟨areaIndex (0,3,9),true,(130087/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 25, 104, 93, 56],⟨areaIndex (0,4,7),true,(5949/40000)⟩⟩, .regular ⟨.polynomial 34,[22, 82, 105, 91, 54],⟨areaIndex (0,3,5),true,(745749/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 83, 106, 92, 65],⟨areaIndex (2,4,5),true,(713077/1000000)⟩⟩, .regular ⟨.polynomial 35,[107, 89, 14, 0, 69],⟨areaIndex (4,5,6),true,(23413/125000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 109, 38, 118, 97, 114, 35],⟨areaIndex (1,2,7),true,(24713/125000)⟩⟩, .regular ⟨.polynomial 36,[90, 108, 87, 109, 32, 4, 72],⟨areaIndex (5,7,8),true,(146541/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[111, 10, 13, 27, 6, 91, 26],⟨areaIndex (0,7,9),true,(203089/1000000)⟩⟩, .regular ⟨.polynomial 15,[111, 89, 82, 25, 110, 92, 56],⟨areaIndex (2,4,7),true,(89321/500000)⟩⟩,
   .regular ⟨.polynomial 38,[123, 33, 29, 101, 121, 0, 66],⟨areaIndex (0,4,7),true,(38427/250000)⟩⟩, .regular ⟨.polynomial 39,[119, 84, 99, 112, 30, 89, 72],⟨areaIndex (2,4,8),true,(46211/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(46211/250000)⟩, ⟨areaIndex (0,4,7),true,(38427/250000)⟩, ⟨areaIndex (2,4,7),true,(89321/500000)⟩,
   ⟨areaIndex (0,7,9),true,(203089/1000000)⟩, ⟨areaIndex (5,7,8),true,(146541/1000000)⟩, ⟨areaIndex (1,2,7),true,(24713/125000)⟩,
   ⟨areaIndex (4,5,6),true,(23413/125000)⟩, ⟨areaIndex (2,4,5),true,(713077/1000000)⟩, ⟨areaIndex (0,3,5),true,(745749/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5949/40000)⟩, ⟨areaIndex (0,3,9),true,(130087/500000)⟩, ⟨areaIndex (0,2,9),true,(127601/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[125, 78, 31],⟨areaIndex (1,2,5),true,(107841/200000)⟩⟩, .regular ⟨.polynomial 41,[32, 74, 101],⟨areaIndex (0,2,3),true,(219489/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 77, 101],⟨areaIndex (0,3,9),true,(132149/500000)⟩⟩, .regular ⟨.polynomial 42,[34, 78, 73],⟨areaIndex (2,5,9),false,(111499/250000)⟩⟩,
   .regular ⟨.polynomial 43,[119, 5, 26],⟨areaIndex (0,3,4),true,(409193/1000000)⟩⟩, .regular ⟨.polynomial 44,[77, 17, 26],⟨areaIndex (4,5,6),false,(245273/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 109, 8],⟨areaIndex (1,2,4),true,(234673/500000)⟩⟩, .regular ⟨.polynomial 21,[102, 99, 11],⟨areaIndex (2,5,8),true,(332541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[93, 91, 12],⟨areaIndex (4,5,7),true,(332541/1000000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 70] ⟨areaIndex (3,5,7),true,(208137/1000000)⟩,
   .regular ⟨.polynomial 45,[17],⟨areaIndex (2,3,4),false,(286923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[84, 1, 45, 126, 9, 42],⟨areaIndex (0,2,7),true,(32543/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(32543/125000)⟩, ⟨areaIndex (2,3,4),false,(286923/1000000)⟩, ⟨areaIndex (3,5,7),true,(208137/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(332541/1000000)⟩, ⟨areaIndex (2,5,8),true,(332541/1000000)⟩, ⟨areaIndex (1,2,4),true,(234673/500000)⟩,
   ⟨areaIndex (4,5,6),false,(245273/500000)⟩, ⟨areaIndex (0,3,4),true,(409193/1000000)⟩, ⟨areaIndex (2,5,9),false,(111499/250000)⟩,
   ⟨areaIndex (0,3,9),true,(132149/500000)⟩, ⟨areaIndex (0,2,3),true,(219489/500000)⟩, ⟨areaIndex (1,2,5),true,(107841/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[85, 2, 46, 127, 23, 111, 26],⟨areaIndex (2,7,9),true,(123767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[85, 98, 31, 126, 10, 102, 100],⟨areaIndex (3,8,9),true,(4379/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[84, 94, 17, 48, 9, 105, 103],⟨areaIndex (3,4,7),true,(170013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[78, 100, 7, 15, 46, 129],⟨areaIndex (0,5,8),true,(70813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[40, 20, 108, 111, 115, 103, 2],⟨areaIndex (3,7,9),true,(16967/125000)⟩⟩, .regular ⟨.polynomial 29,[132, 18, 2],⟨areaIndex (0,3,4),true,(416721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[113, 5, 98],⟨areaIndex (2,5,9),true,(309767/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 118, 125, 119, 15],⟨areaIndex (1,2,3),true,(48231/200000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 109, 2, 119, 9],⟨areaIndex (0,3,9),true,(69339/250000)⟩⟩, .regular ⟨.polynomial 48,[121, 110, 120, 112, 10],⟨areaIndex (3,5,9),true,(145257/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 137, 24, 146, 125, 20, 63],⟨areaIndex (1,2,7),true,(206033/1000000)⟩⟩, .regular ⟨.polynomial 36,[118, 136, 115, 137, 15, 24, 100],⟨areaIndex (5,7,8),true,(149029/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(149029/1000000)⟩, ⟨areaIndex (1,2,7),true,(206033/1000000)⟩, ⟨areaIndex (3,5,9),true,(145257/500000)⟩,
   ⟨areaIndex (0,3,9),true,(69339/250000)⟩, ⟨areaIndex (1,2,3),true,(48231/200000)⟩, ⟨areaIndex (2,5,9),true,(309767/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(416721/1000000)⟩, ⟨areaIndex (3,7,9),true,(16967/125000)⟩, ⟨areaIndex (0,5,8),true,(70813/200000)⟩,
   ⟨areaIndex (3,4,7),true,(170013/1000000)⟩, ⟨areaIndex (3,8,9),true,(4379/31250)⟩, ⟨areaIndex (2,7,9),true,(123767/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[139, 5, 7, 55, 3, 119, 54],⟨areaIndex (0,7,9),true,(12899/62500)⟩⟩, .regular ⟨.polynomial 15,[139, 117, 110, 13, 138, 120, 84],⟨areaIndex (2,4,7),true,(179843/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[151, 17, 57, 129, 149, 0, 94],⟨areaIndex (0,4,7),true,(7711/50000)⟩⟩, .regular ⟨.polynomial 39,[25, 112, 127, 140, 58, 117, 100],⟨areaIndex (2,4,8),true,(186601/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[59, 98, 9],⟨areaIndex (0,2,9),true,(131451/1000000)⟩⟩, .regular ⟨.polynomial 43,[144, 2, 14],⟨areaIndex (0,3,4),true,(417233/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 133, 4],⟨areaIndex (1,2,4),true,(119719/250000)⟩⟩, .regular ⟨.polynomial 21,[126, 123, 7],⟨areaIndex (2,5,8),true,(335029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[117, 115, 8],⟨areaIndex (4,5,7),true,(335029/1000000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 94] ⟨areaIndex (3,5,7),true,(104847/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[107, 0, 68, 149, 5, 133, 15],⟨areaIndex (2,7,9),true,(125353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[107, 120, 19, 148, 14, 124, 13],⟨areaIndex (3,8,9),true,(141809/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(141809/1000000)⟩, ⟨areaIndex (2,7,9),true,(125353/1000000)⟩, ⟨areaIndex (3,5,7),true,(104847/500000)⟩,
   ⟨areaIndex (4,5,7),true,(335029/1000000)⟩, ⟨areaIndex (2,5,8),true,(335029/1000000)⟩, ⟨areaIndex (1,2,4),true,(119719/250000)⟩,
   ⟨areaIndex (0,3,4),true,(417233/1000000)⟩, ⟨areaIndex (0,2,9),true,(131451/1000000)⟩, ⟨areaIndex (2,4,8),true,(186601/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7711/50000)⟩, ⟨areaIndex (2,4,7),true,(179843/1000000)⟩, ⟨areaIndex (0,7,9),true,(12899/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[106, 116, 11, 70, 6, 127, 125],⟨areaIndex (3,4,7),true,(171573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[100, 122, 5, 9, 68, 151],⟨areaIndex (0,5,8),true,(71227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[62, 14, 130, 133, 137, 16, 2],⟨areaIndex (3,7,9),true,(68023/500000)⟩⟩, .regular ⟨.polynomial 29,[154, 12, 2],⟨areaIndex (0,3,4),true,(418793/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[135, 5, 120],⟨areaIndex (2,5,9),true,(311353/1000000)⟩⟩, .regular ⟨.polynomial 47,[39, 130, 1, 140, 30],⟨areaIndex (0,3,9),true,(69507/250000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 157, 16, 166, 145, 40, 83],⟨areaIndex (1,2,7),true,(103993/500000)⟩⟩, .regular ⟨.polynomial 36,[138, 156, 135, 157, 11, 16, 120],⟨areaIndex (5,7,8),true,(149693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[159, 3, 5, 75, 2, 139, 74],⟨areaIndex (0,7,9),true,(103487/500000)⟩⟩, .regular ⟨.polynomial 38,[170, 12, 76, 148, 168, 19, 113],⟨areaIndex (0,4,7),true,(77269/500000)⟩⟩,
   .regular ⟨.polynomial 42,[77, 116, 5],⟨areaIndex (0,2,9),true,(133037/1000000)⟩⟩, .regular ⟨.polynomial 43,[162, 1, 10],⟨areaIndex (0,3,4),true,(419111/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(419111/1000000)⟩, ⟨areaIndex (0,2,9),true,(133037/1000000)⟩, ⟨areaIndex (0,4,7),true,(77269/500000)⟩,
   ⟨areaIndex (0,7,9),true,(103487/500000)⟩, ⟨areaIndex (5,7,8),true,(149693/1000000)⟩, ⟨areaIndex (1,2,7),true,(103993/500000)⟩,
   ⟨areaIndex (0,3,9),true,(69507/250000)⟩, ⟨areaIndex (2,5,9),true,(311353/1000000)⟩, ⟨areaIndex (0,3,4),true,(418793/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(68023/500000)⟩, ⟨areaIndex (0,5,8),true,(71227/200000)⟩, ⟨areaIndex (3,4,7),true,(171573/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[5, 151, 22],⟨areaIndex (1,2,4),true,(480829/1000000)⟩⟩, .regular ⟨.polynomial 21,[144, 141, 5],⟨areaIndex (2,5,8),true,(335693/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[135, 133, 6],⟨areaIndex (4,5,7),true,(335693/1000000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 112] ⟨areaIndex (3,5,7),true,(210109/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[125, 0, 86, 167, 5, 151, 11],⟨areaIndex (2,7,9),true,(62961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[125, 138, 15, 166, 11, 142, 31],⟨areaIndex (3,8,9),true,(28379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[124, 134, 9, 88, 6, 145, 143],⟨areaIndex (3,4,7),true,(171899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[118, 140, 5, 27, 86, 169],⟨areaIndex (0,5,8),true,(356687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[80, 12, 148, 151, 155, 34, 2],⟨areaIndex (3,7,9),true,(136061/1000000)⟩⟩, .regular ⟨.polynomial 29,[172, 11, 2],⟨areaIndex (0,3,4),true,(419437/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[153, 5, 138],⟨areaIndex (2,5,9),true,(155961/500000)⟩⟩, .regular ⟨.polynomial 47,[57, 148, 1, 158, 48],⟨areaIndex (0,3,9),true,(278237/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(278237/1000000)⟩, ⟨areaIndex (2,5,9),true,(155961/500000)⟩, ⟨areaIndex (0,3,4),true,(419437/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(136061/1000000)⟩, ⟨areaIndex (0,5,8),true,(356687/1000000)⟩, ⟨areaIndex (3,4,7),true,(171899/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28379/200000)⟩, ⟨areaIndex (2,7,9),true,(62961/500000)⟩, ⟨areaIndex (3,5,7),true,(210109/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(335693/1000000)⟩, ⟨areaIndex (2,5,8),true,(335693/1000000)⟩, ⟨areaIndex (1,2,4),true,(480829/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[11, 175, 34, 184, 163, 58, 101],⟨areaIndex (1,2,7),true,(208309/1000000)⟩⟩, .regular ⟨.polynomial 36,[156, 174, 153, 175, 11, 15, 138],⟨areaIndex (5,7,8),true,(18743/125000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 3, 5, 93, 2, 157, 92],⟨areaIndex (0,7,9),true,(12943/62500)⟩⟩, .regular ⟨.polynomial 38,[188, 12, 94, 166, 186, 37, 131],⟨areaIndex (0,4,7),true,(154623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 134, 5],⟨areaIndex (0,2,9),true,(66803/500000)⟩⟩, .regular ⟨.polynomial 43,[180, 1, 10],⟨areaIndex (0,3,4),true,(209761/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 169, 40],⟨areaIndex (1,2,4),true,(7518/15625)⟩⟩, .regular ⟨.polynomial 21,[162, 159, 5],⟨areaIndex (2,5,8),true,(41993/125000)⟩⟩,
   .regular ⟨.polynomial 23,[153, 151, 6],⟨areaIndex (4,5,7),true,(41993/125000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 130] ⟨areaIndex (3,5,7),true,(210267/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[143, 0, 104, 185, 5, 169, 11],⟨areaIndex (2,7,9),true,(126127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[143, 156, 15, 184, 11, 160, 49],⟨areaIndex (3,8,9),true,(70961/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(70961/500000)⟩, ⟨areaIndex (2,7,9),true,(126127/1000000)⟩, ⟨areaIndex (3,5,7),true,(210267/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(41993/125000)⟩, ⟨areaIndex (2,5,8),true,(41993/125000)⟩, ⟨areaIndex (1,2,4),true,(7518/15625)⟩,
   ⟨areaIndex (0,3,4),true,(209761/500000)⟩, ⟨areaIndex (0,2,9),true,(66803/500000)⟩, ⟨areaIndex (0,4,7),true,(154623/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(12943/62500)⟩, ⟨areaIndex (5,7,8),true,(18743/125000)⟩, ⟨areaIndex (1,2,7),true,(208309/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[142, 152, 9, 106, 6, 163, 161],⟨areaIndex (3,4,7),true,(171967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[136, 158, 5, 45, 104, 187],⟨areaIndex (0,5,8),true,(11153/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[98, 12, 166, 169, 173, 52, 2],⟨areaIndex (3,7,9),true,(68033/500000)⟩⟩, .regular ⟨.polynomial 29,[190, 11, 2],⟨areaIndex (0,3,4),true,(41959/100000)⟩⟩,
   .regular ⟨.polynomial 31,[171, 5, 156],⟨areaIndex (2,5,9),true,(312127/1000000)⟩⟩, .regular ⟨.polynomial 1,[201, 191, 200, 1, 150],⟨areaIndex (0,1,4),true,(36661/200000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 167, 2, 177, 67],⟨areaIndex (0,3,9),true,(139143/500000)⟩⟩, .regular ⟨.polynomial 10,[12, 194, 53, 203, 182, 77, 120],⟨areaIndex (1,2,7),true,(208363/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[175, 193, 172, 194, 12, 16, 157],⟨areaIndex (5,7,8),true,(18753/125000)⟩⟩, .regular ⟨.polynomial 37,[196, 4, 6, 112, 2, 176, 111],⟨areaIndex (0,7,9),true,(103563/500000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 13, 113, 185, 205, 56, 150],⟨areaIndex (0,4,7),true,(30931/200000)⟩⟩, .regular ⟨.polynomial 42,[114, 153, 6],⟨areaIndex (0,2,9),true,(133811/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(133811/1000000)⟩, ⟨areaIndex (0,4,7),true,(30931/200000)⟩, ⟨areaIndex (0,7,9),true,(103563/500000)⟩,
   ⟨areaIndex (5,7,8),true,(18753/125000)⟩, ⟨areaIndex (1,2,7),true,(208363/1000000)⟩, ⟨areaIndex (0,3,9),true,(139143/500000)⟩,
   ⟨areaIndex (0,1,4),true,(36661/200000)⟩, ⟨areaIndex (2,5,9),true,(312127/1000000)⟩, ⟨areaIndex (0,3,4),true,(41959/100000)⟩,
   ⟨areaIndex (3,7,9),true,(68033/500000)⟩, ⟨areaIndex (0,5,8),true,(11153/31250)⟩, ⟨areaIndex (3,4,7),true,(171967/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[199, 1, 11],⟨areaIndex (0,3,4),true,(209811/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 188, 59],⟨areaIndex (1,2,4),true,(240603/500000)⟩⟩,
   .regular ⟨.polynomial 21,[181, 178, 5],⟨areaIndex (2,5,8),true,(42003/125000)⟩⟩, .regular ⟨.polynomial 23,[172, 170, 6],⟨areaIndex (4,5,7),true,(42003/125000)⟩⟩,
   .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 149] ⟨areaIndex (3,5,7),true,(210317/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[162, 0, 123, 204, 5, 188, 12],⟨areaIndex (2,7,9),true,(126201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[162, 175, 16, 203, 11, 179, 68],⟨areaIndex (3,8,9),true,(17741/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,4,7, true⟩,[150, 172, 201, 112, 8, 3, 174],⟨areaIndex (4,6,7),true,(145317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[162, 172, 10, 126, 7, 183, 181],⟨areaIndex (3,4,7),true,(85993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[156, 178, 6, 65, 124, 207],⟨areaIndex (0,5,8),true,(356963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[114, 2, 187, 68, 219, 16, 216],⟨areaIndex (0,1,7),true,(20953/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[119, 14, 187, 190, 194, 73, 4],⟨areaIndex (3,7,9),true,(136067/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(136067/1000000)⟩, ⟨areaIndex (0,1,7),true,(20953/200000)⟩, ⟨areaIndex (0,5,8),true,(356963/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(85993/500000)⟩, ⟨areaIndex (4,6,7),true,(145317/1000000)⟩, ⟨areaIndex (3,8,9),true,(17741/125000)⟩,
   ⟨areaIndex (2,7,9),true,(126201/1000000)⟩, ⟨areaIndex (3,5,7),true,(210317/1000000)⟩, ⟨areaIndex (4,5,7),true,(42003/125000)⟩,
   ⟨areaIndex (2,5,8),true,(42003/125000)⟩, ⟨areaIndex (1,2,4),true,(240603/500000)⟩, ⟨areaIndex (0,3,4),true,(209811/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[211, 13, 3],⟨areaIndex (0,3,4),true,(419641/1000000)⟩⟩, .regular ⟨.polynomial 31,[192, 7, 177],⟨areaIndex (2,5,9),true,(312201/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[96, 187, 1, 197, 87],⟨areaIndex (0,3,9),true,(278303/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 214, 73, 223, 202, 97, 140],⟨areaIndex (1,2,7),true,(52093/250000)⟩⟩,
   .regular ⟨.polynomial 11,[204, 215, 12, 224, 203, 108, 141],⟨areaIndex (1,5,7),true,(85747/250000)⟩⟩, .regular ⟨.polynomial 36,[196, 214, 193, 215, 14, 18, 178],⟨areaIndex (5,7,8),true,(37513/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 123, 109, 224, 101, 114, 168],⟨areaIndex (0,2,6),true,(225753/1000000)⟩⟩, .regular ⟨.polynomial 37,[218, 5, 7, 134, 4, 198, 133],⟨areaIndex (0,7,9),true,(207139/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[229, 16, 135, 207, 227, 78, 172],⟨areaIndex (0,4,7),true,(77333/500000)⟩⟩, .regular ⟨.polynomial 50,[229, 185, 220, 206, 10, 83, 175],⟨areaIndex (1,3,7),true,(127449/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[137, 176, 8],⟨areaIndex (0,2,9),true,(26777/200000)⟩⟩, .regular ⟨.polynomial 43,[222, 2, 14],⟨areaIndex (0,3,4),true,(104913/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(104913/250000)⟩, ⟨areaIndex (0,2,9),true,(26777/200000)⟩, ⟨areaIndex (1,3,7),true,(127449/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(77333/500000)⟩, ⟨areaIndex (0,7,9),true,(207139/1000000)⟩, ⟨areaIndex (0,2,6),true,(225753/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(37513/250000)⟩, ⟨areaIndex (1,5,7),true,(85747/250000)⟩, ⟨areaIndex (1,2,7),true,(52093/250000)⟩,
   ⟨areaIndex (0,3,9),true,(278303/1000000)⟩, ⟨areaIndex (2,5,9),true,(312201/1000000)⟩, ⟨areaIndex (0,3,4),true,(419641/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[8, 211, 82],⟨areaIndex (1,2,4),true,(96243/200000)⟩⟩, .regular ⟨.polynomial 21,[204, 201, 7],⟨areaIndex (2,5,8),true,(84013/250000)⟩⟩,
   .regular ⟨.polynomial 23,[195, 193, 8],⟨areaIndex (4,5,7),true,(84013/250000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 172] ⟨areaIndex (3,5,7),true,(105167/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[185, 0, 146, 227, 5, 211, 14],⟨areaIndex (2,7,9),true,(126227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[185, 198, 19, 226, 18, 216, 12],⟨areaIndex (1,7,8),true,(15807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[184, 194, 10, 148, 6, 205, 203],⟨areaIndex (3,4,7),true,(21499/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[184, 89, 218, 15, 237, 12, 127],⟨areaIndex (0,6,7),true,(61207/500000)⟩⟩,
   .regular ⟨.polynomial 29,[231, 11, 1],⟨areaIndex (0,3,4),true,(209829/500000)⟩⟩, .regular ⟨.polynomial 51,[188, 1, 199],⟨areaIndex (0,5,6),false,(338541/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 221, 3],⟨areaIndex (1,3,4),true,(392441/1000000)⟩⟩, .regular ⟨.polynomial 31,[214, 6, 199],⟨areaIndex (2,5,9),true,(312227/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(312227/1000000)⟩, ⟨areaIndex (1,3,4),true,(392441/1000000)⟩, ⟨areaIndex (0,5,6),false,(338541/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(209829/500000)⟩, ⟨areaIndex (0,6,7),true,(61207/500000)⟩, ⟨areaIndex (3,4,7),true,(21499/125000)⟩,
   ⟨areaIndex (1,7,8),true,(15807/125000)⟩, ⟨areaIndex (2,7,9),true,(126227/1000000)⟩, ⟨areaIndex (3,5,7),true,(105167/500000)⟩,
   ⟨areaIndex (4,5,7),true,(84013/250000)⟩, ⟨areaIndex (2,5,8),true,(84013/250000)⟩, ⟨areaIndex (1,2,4),true,(96243/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[118, 209, 3, 219, 109],⟨areaIndex (0,3,9),true,(69577/250000)⟩⟩, .regular ⟨.polynomial 10,[12, 236, 95, 245, 224, 119, 162],⟨areaIndex (1,2,7),true,(208373/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[217, 235, 214, 236, 12, 17, 199],⟨areaIndex (5,7,8),true,(75031/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 144, 214, 245, 228, 135, 189],⟨areaIndex (0,3,6),true,(208451/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[239, 4, 28, 155, 3, 219, 154],⟨areaIndex (0,7,9),true,(207143/1000000)⟩⟩, .regular ⟨.polynomial 38,[250, 14, 156, 228, 248, 99, 193],⟨areaIndex (0,4,7),true,(154669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[157, 201, 6],⟨areaIndex (0,5,9),true,(738547/1000000)⟩⟩, .regular ⟨.polynomial 42,[158, 197, 7],⟨areaIndex (0,2,9),true,(133911/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[243, 2, 13],⟨areaIndex (0,3,4),true,(419661/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 15, 221],⟨areaIndex (1,2,8),true,(427829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[225, 222, 7],⟨areaIndex (2,5,8),true,(168031/500000)⟩⟩, .regular ⟨.polynomial 23,[216, 214, 8],⟨areaIndex (4,5,7),true,(168031/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(168031/500000)⟩, ⟨areaIndex (2,5,8),true,(168031/500000)⟩, ⟨areaIndex (1,2,8),true,(427829/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(419661/1000000)⟩, ⟨areaIndex (0,2,9),true,(133911/1000000)⟩, ⟨areaIndex (0,5,9),true,(738547/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(154669/1000000)⟩, ⟨areaIndex (0,7,9),true,(207143/1000000)⟩, ⟨areaIndex (0,3,6),true,(208451/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(75031/500000)⟩, ⟨areaIndex (1,2,7),true,(208373/1000000)⟩, ⟨areaIndex (0,3,9),true,(69577/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 193] ⟨areaIndex (3,5,7),true,(10517/50000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[206, 0, 167, 248, 5, 232, 13],⟨areaIndex (2,7,9),true,(126237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[193, 215, 244, 155, 259, 133, 4],⟨areaIndex (1,2,6),true,(231817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[205, 215, 10, 169, 6, 226, 224],⟨areaIndex (3,4,7),true,(85997/500000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 10, 0],⟨areaIndex (0,3,4),true,(419663/1000000)⟩⟩, .regular ⟨.polynomial 52,[31, 240, 1],⟨areaIndex (1,3,4),true,(392443/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[233, 4, 218],⟨areaIndex (2,5,9),true,(312237/1000000)⟩⟩, .regular ⟨.polynomial 55,[264, 12, 262, 11, 215],⟨areaIndex (0,1,9),true,(22303/200000)⟩⟩,
   .regular ⟨.polynomial 47,[138, 229, 3, 239, 129],⟨areaIndex (0,3,9),true,(27831/100000)⟩⟩, .regular ⟨.polynomial 56,[121, 230, 3, 240, 130],⟨areaIndex (1,3,9),true,(205367/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[237, 255, 234, 256, 11, 16, 219],⟨areaIndex (5,7,8),true,(30013/200000)⟩⟩, .regular ⟨.polynomial 37,[258, 4, 47, 174, 2, 238, 173],⟨areaIndex (0,7,9),true,(25893/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(25893/125000)⟩, ⟨areaIndex (5,7,8),true,(30013/200000)⟩, ⟨areaIndex (1,3,9),true,(205367/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(27831/100000)⟩, ⟨areaIndex (0,1,9),true,(22303/200000)⟩, ⟨areaIndex (2,5,9),true,(312237/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(392443/1000000)⟩, ⟨areaIndex (0,3,4),true,(419663/1000000)⟩, ⟨areaIndex (3,4,7),true,(85997/500000)⟩,
   ⟨areaIndex (1,2,6),true,(231817/1000000)⟩, ⟨areaIndex (2,7,9),true,(126237/1000000)⟩, ⟨areaIndex (3,5,7),true,(10517/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[269, 12, 175, 247, 267, 118, 212],⟨areaIndex (0,4,7),true,(154671/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 225, 236, 1, 259, 49, 218],⟨areaIndex (4,7,9),true,(109623/500000)⟩⟩,
   .regular ⟨.polynomial 42,[177, 216, 7],⟨areaIndex (0,2,9),true,(133921/1000000)⟩⟩, .regular ⟨.polynomial 43,[262, 2, 11],⟨areaIndex (0,3,4),true,(83933/200000)⟩⟩,
   .regular ⟨.polynomial 23,[233, 231, 5],⟨areaIndex (4,5,7),true,(67213/200000)⟩⟩, .support 25 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 210] ⟨areaIndex (3,5,7),true,(105171/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[223, 0, 184, 265, 10, 8, 251],⟨areaIndex (1,7,9),true,(213457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[224, 1, 185, 266, 4, 250, 12],⟨areaIndex (2,7,9),true,(789/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[223, 234, 36, 173, 11, 130, 56],⟨areaIndex (3,6,9),true,(194077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,4,7, true⟩,[212, 234, 263, 174, 8, 4, 236],⟨areaIndex (4,6,7),true,(145327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[224, 234, 10, 188, 6, 245, 243],⟨areaIndex (3,4,7),true,(34399/200000)⟩⟩, .regular ⟨.polynomial 29,[270, 10, 0],⟨areaIndex (0,3,4),true,(209833/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(209833/500000)⟩, ⟨areaIndex (3,4,7),true,(34399/200000)⟩, ⟨areaIndex (4,6,7),true,(145327/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(194077/1000000)⟩, ⟨areaIndex (2,7,9),true,(789/6250)⟩, ⟨areaIndex (1,7,9),true,(213457/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(105171/500000)⟩, ⟨areaIndex (4,5,7),true,(67213/200000)⟩, ⟨areaIndex (0,3,4),true,(83933/200000)⟩,
   ⟨areaIndex (0,2,9),true,(133921/1000000)⟩, ⟨areaIndex (4,7,9),true,(109623/500000)⟩, ⟨areaIndex (0,4,7),true,(154671/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[259, 5, 10],⟨areaIndex (1,4,9),true,(525703/1000000)⟩⟩, .regular ⟨.polynomial 59,[131, 250, 3],⟨areaIndex (2,4,6),true,(41817/100000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 6, 238],⟨areaIndex (2,5,9),true,(3903/12500)⟩⟩, .regular ⟨.polynomial 60,[243, 281, 260, 171, 2, 180, 225],⟨areaIndex (0,6,9),true,(231709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,4, false⟩,[231, 242, 44, 181, 4, 251, 5],⟨areaIndex (3,4,6),true,(237221/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(237221/1000000)⟩, ⟨areaIndex (0,6,9),true,(231709/1000000)⟩, ⟨areaIndex (2,5,9),true,(3903/12500)⟩,
   ⟨areaIndex (2,4,6),true,(41817/100000)⟩, ⟨areaIndex (1,4,9),true,(525703/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,6),true,(208451/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(27289/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(100607/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(338541/1000000)⟩, ⟨areaIndex (0,6,7),true,(61207/500000)⟩, ⟨areaIndex (0,6,9),true,(231709/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(231817/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(41817/100000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(3903/12500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(237221/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(194077/1000000)⟩, ⟨areaIndex (4,5,6),true,(23413/125000)⟩, ⟨areaIndex (4,5,6),false,(245273/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhlhlStage0
