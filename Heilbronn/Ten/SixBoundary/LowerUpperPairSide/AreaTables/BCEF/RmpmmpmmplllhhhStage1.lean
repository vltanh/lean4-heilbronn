module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((937383/4000000),(697543/2000000)), ((123163/1000000),(16637/62500)), ((1388479/2000000),(440717/500000)), ((679837/1000000),(907/1000)), ((123163/1000000),(16637/62500)), ((160893/200000),(197881/200000)), ((216163/1000000),(255743/500000)), ((195649/1000000),(320669/500000)), ((123789/250000),(14403/20000)), ((49381/200000),(511461/1000000)), ((34917/62500),(352143/500000)), ((37049/62500),(423883/500000)), ((167623/200000),(1)), ((122647/1000000),(680741/2000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (1,6,8) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(4382295423/12500000000)⟩, ⟨areaIndex (2,6,8),false,(264667652767/500000000000)⟩, ⟨areaIndex (2,4,8),false,(494185740099/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(98315339389/250000000000)⟩, ⟨areaIndex (2,3,4),false,(1647453771/2000000000)⟩, ⟨areaIndex (1,4,8),false,(581123/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(195851150597/200000000000)⟩, ⟨areaIndex (1,3,4),false,(876837/1000000)⟩, ⟨areaIndex (1,2,3),false,(687751797/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(3020237/4000000)⟩, ⟨areaIndex (0,4,8),false,(1980372955723/4000000000000)⟩, ⟨areaIndex (0,3,4),false,(568628968941/800000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(43034439183/250000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(123163/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1506425827/1953125000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,7),true,(8454965439/80000000000)⟩,
   ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(911387/2000000)⟩, ⟨areaIndex (0,3,4),true,(62829067391/125000000000)⟩,
   ⟨areaIndex (0,2,8),true,(1457007949767/4000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1980257169921/4000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(133340299681/800000000000)⟩, ⟨areaIndex (0,1,8),true,(140054991223/800000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(123163/1000000)⟩, ⟨areaIndex (0,1,3),true,(231371031059/800000000000)⟩, ⟨areaIndex (0,1,2),true,(160497779877/1600000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (4382295423/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (264667652767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (494185740099/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (98315339389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1647453771/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (581123/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (195851150597/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (876837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (687751797/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (3020237/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (1980372955723/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (568628968941/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (43034439183/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (123163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1506425827/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (45863/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (8454965439/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (171219/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (911387/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62829067391/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1457007949767/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1980257169921/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (133340299681/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (140054991223/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (123163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (231371031059/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (160497779877/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,6,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,6,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,6,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,2,5) 6

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,6) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,6,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,5,6) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 4 3 5 6 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 2 3 5 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 6 7 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,4,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 5 0 2 4 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 30, 21],⟨areaIndex (1,2,8),true,(291687/1000000)⟩⟩, .regular ⟨.polynomial 1,[41, 32, 38, 36, 6],⟨areaIndex (1,3,6),true,(66159/500000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 23, 50, 29, 4],⟨areaIndex (0,2,7),true,(161713/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 24, 2, 30, 5],⟨areaIndex (1,2,7),true,(27089/200000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 25, 32, 31, 6],⟨areaIndex (2,3,7),true,(162997/1000000)⟩⟩, .regular ⟨.polynomial 5,[60, 24, 50, 45, 16],⟨areaIndex (1,3,8),true,(133853/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 23, 28, 25, 9],⟨areaIndex (4,6,8),true,(65979/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 24, 29, 25, 10],⟨areaIndex (5,6,8),true,(65979/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 21, 51, 41, 17],⟨areaIndex (1,7,9),true,(13251/125000)⟩⟩, .regular ⟨.polynomial 9,[6, 3, 30, 64, 57, 47, 17],⟨areaIndex (0,7,8),true,(29959/250000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 4, 31, 50, 36, 48, 18],⟨areaIndex (4,7,8),true,(31011/200000)⟩⟩, .regular ⟨.polynomial 11,[49, 37, 27, 53, 5, 38, 15],⟨areaIndex (1,7,8),true,(47469/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(47469/500000)⟩, ⟨areaIndex (4,7,8),true,(31011/200000)⟩, ⟨areaIndex (0,7,8),true,(29959/250000)⟩,
   ⟨areaIndex (1,7,9),true,(13251/125000)⟩, ⟨areaIndex (5,6,8),true,(65979/500000)⟩, ⟨areaIndex (4,6,8),true,(65979/500000)⟩,
   ⟨areaIndex (1,3,8),true,(133853/1000000)⟩, ⟨areaIndex (2,3,7),true,(162997/1000000)⟩, ⟨areaIndex (1,2,7),true,(27089/200000)⟩,
   ⟨areaIndex (0,2,7),true,(161713/1000000)⟩, ⟨areaIndex (1,3,6),true,(66159/500000)⟩, ⟨areaIndex (1,2,8),true,(291687/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 2, 33],⟨areaIndex (0,2,8),true,(374549/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 51, 8],⟨areaIndex (1,2,3),true,(195721/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 2, 35],⟨areaIndex (1,2,8),true,(323383/1000000)⟩⟩, .regular ⟨.polynomial 15,[42, 36, 4],⟨areaIndex (2,4,8),true,(68211/200000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 33, 9],⟨areaIndex (3,4,6),true,(158979/500000)⟩⟩, .regular ⟨.polynomial 17,[36, 33, 6],⟨areaIndex (3,4,7),true,(68211/200000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 35, 10],⟨areaIndex (3,5,6),true,(158979/500000)⟩⟩, .support 19 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 20] ⟨areaIndex (4,6,8),true,(164581/1000000)⟩,
   .support 20 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [42, 22] ⟨areaIndex (2,4,6),true,(72111/500000)⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(195721/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[31, 18, 61, 19, 75, 10, 68],⟨areaIndex (0,7,8),true,(75261/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(75261/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(195721/500000)⟩,
   ⟨areaIndex (2,4,6),true,(72111/500000)⟩, ⟨areaIndex (4,6,8),true,(164581/1000000)⟩, ⟨areaIndex (3,5,6),true,(158979/500000)⟩,
   ⟨areaIndex (3,4,7),true,(68211/200000)⟩, ⟨areaIndex (3,4,6),true,(158979/500000)⟩, ⟨areaIndex (2,4,8),true,(68211/200000)⟩,
   ⟨areaIndex (1,2,8),true,(323383/1000000)⟩, ⟨areaIndex (1,2,3),true,(195721/500000)⟩, ⟨areaIndex (0,2,8),true,(374549/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[32, 19, 62, 20, 55, 46, 41],⟨areaIndex (6,7,8),true,(118151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[32, 8, 60, 23, 78, 71, 69],⟨areaIndex (0,5,6),true,(32867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,1,3, false⟩,[31, 6, 57, 61, 66, 20],⟨areaIndex (1,3,6),true,(17357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,5, true⟩,[32, 7, 58, 62, 33, 47, 27],⟨areaIndex (3,5,6),false,(88381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[33, 8, 59, 63, 66, 10, 44],⟨areaIndex (3,6,7),true,(132697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[33, 11, 56, 24, 85, 84, 83],⟨areaIndex (0,1,7),true,(1577/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[34, 12, 57, 25, 8, 69, 66],⟨areaIndex (1,5,7),true,(61483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[35, 13, 58, 26, 56, 12, 46],⟨areaIndex (5,6,7),true,(59199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 51, 16, 60, 88, 87, 86],⟨areaIndex (0,1,8),true,(183299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[37, 52, 17, 61, 83, 80],⟨areaIndex (0,4,8),true,(132001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[38, 53, 18, 62, 59, 15, 49],⟨areaIndex (5,6,8),true,(186141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[37, 24, 56, 62, 85, 22],⟨areaIndex (0,2,7),true,(163651/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(163651/1000000)⟩, ⟨areaIndex (5,6,8),true,(186141/1000000)⟩, ⟨areaIndex (0,4,8),true,(132001/500000)⟩,
   ⟨areaIndex (0,1,8),true,(183299/1000000)⟩, ⟨areaIndex (5,6,7),true,(59199/500000)⟩, ⟨areaIndex (1,5,7),true,(61483/200000)⟩,
   ⟨areaIndex (0,1,7),true,(1577/12500)⟩, ⟨areaIndex (3,6,7),true,(132697/1000000)⟩, ⟨areaIndex (3,5,6),false,(88381/125000)⟩,
   ⟨areaIndex (1,3,6),true,(17357/125000)⟩, ⟨areaIndex (0,5,6),true,(32867/250000)⟩, ⟨areaIndex (6,7,8),true,(118151/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[38, 25, 57, 63, 78, 21],⟨areaIndex (1,2,7),true,(14141/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[9, 2, 54, 55, 75, 6, 69],⟨areaIndex (1,7,8),true,(60601/500000)⟩⟩,
   .regular ⟨.polynomial 23,[87, 12, 63],⟨areaIndex (0,2,5),true,(79367/250000)⟩⟩, .regular ⟨.polynomial 24,[3, 15, 60],⟨areaIndex (0,2,8),true,(407173/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 2, 61],⟨areaIndex (1,2,8),true,(88903/250000)⟩⟩, .regular ⟨.polynomial 25,[36, 64, 12],⟨areaIndex (2,3,6),true,(194347/500000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 63, 17],⟨areaIndex (2,6,8),true,(304151/1000000)⟩⟩, .regular ⟨.polynomial 27,[61, 60, 8],⟨areaIndex (3,5,6),true,(372141/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[94, 65, 4, 71, 46],⟨areaIndex (0,2,7),true,(16979/100000)⟩⟩, .regular ⟨.polynomial 3,[87, 66, 4, 72, 47],⟨areaIndex (1,2,7),true,(5899/40000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 60, 90, 30, 56],⟨areaIndex (2,4,5),true,(157059/1000000)⟩⟩, .regular ⟨.polynomial 10,[74, 41, 68, 87, 31, 85, 55],⟨areaIndex (4,7,8),true,(81723/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(81723/500000)⟩, ⟨areaIndex (2,4,5),true,(157059/1000000)⟩, ⟨areaIndex (1,2,7),true,(5899/40000)⟩,
   ⟨areaIndex (0,2,7),true,(16979/100000)⟩, ⟨areaIndex (3,5,6),true,(372141/1000000)⟩, ⟨areaIndex (2,6,8),true,(304151/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(194347/500000)⟩, ⟨areaIndex (1,2,8),true,(88903/250000)⟩, ⟨areaIndex (0,2,8),true,(407173/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(79367/250000)⟩, ⟨areaIndex (1,7,8),true,(60601/500000)⟩, ⟨areaIndex (1,2,7),true,(14141/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[4, 32, 65, 1, 66, 27, 52],⟨areaIndex (5,6,8),true,(37619/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 33, 74, 68, 7, 63, 26],⟨areaIndex (4,6,8),true,(7573/40000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 18, 70, 73, 3, 21, 27],⟨areaIndex (4,6,7),true,(123107/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 27, 72],⟨areaIndex (0,2,8),true,(6458/15625)⟩⟩,
   .regular ⟨.polynomial 14,[6, 14, 73],⟨areaIndex (1,2,8),true,(361677/1000000)⟩⟩, .regular ⟨.polynomial 32,[88, 85, 2],⟨areaIndex (1,4,7),true,(309107/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[81, 75, 6],⟨areaIndex (2,4,8),true,(174723/500000)⟩⟩, .regular ⟨.polynomial 17,[74, 71, 7],⟨areaIndex (3,4,7),true,(174723/500000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 73, 7],⟨areaIndex (3,5,6),true,(74819/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[68, 76, 23, 102, 27, 95, 3],⟨areaIndex (1,7,8),true,(62807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[66, 53, 96, 12, 25, 6, 103],⟨areaIndex (0,7,8),true,(78857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[67, 54, 97, 13, 90, 16, 76],⟨areaIndex (6,7,8),true,(7597/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(7597/62500)⟩, ⟨areaIndex (0,7,8),true,(78857/500000)⟩, ⟨areaIndex (1,7,8),true,(62807/500000)⟩,
   ⟨areaIndex (3,5,6),true,(74819/200000)⟩, ⟨areaIndex (3,4,7),true,(174723/500000)⟩, ⟨areaIndex (2,4,8),true,(174723/500000)⟩,
   ⟨areaIndex (1,4,7),true,(309107/1000000)⟩, ⟨areaIndex (1,2,8),true,(361677/1000000)⟩, ⟨areaIndex (0,2,8),true,(6458/15625)⟩,
   ⟨areaIndex (4,6,7),true,(123107/1000000)⟩, ⟨areaIndex (4,6,8),true,(7573/40000)⟩, ⟨areaIndex (5,6,8),true,(37619/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[65, 10, 91, 95, 98, 4, 76],⟨areaIndex (3,6,7),true,(3351/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[65, 5, 88, 56, 86, 4, 76],⟨areaIndex (5,6,7),true,(1949/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[66, 81, 7, 90, 118, 117, 116],⟨areaIndex (0,1,8),true,(185223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[67, 82, 8, 91, 24, 109, 107],⟨areaIndex (0,5,8),true,(136103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[68, 83, 9, 92, 89, 7, 79],⟨areaIndex (5,6,8),true,(212247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[67, 17, 86, 92, 115, 13],⟨areaIndex (0,2,7),true,(34189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[68, 18, 87, 93, 108, 13],⟨areaIndex (1,2,7),true,(18577/125000)⟩⟩, .regular ⟨.polynomial 24,[1, 8, 88],⟨areaIndex (0,2,8),true,(421659/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[113, 4, 86],⟨areaIndex (0,3,5),true,(229103/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 11, 90],⟨areaIndex (1,2,8),true,(36723/100000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 93, 9],⟨areaIndex (2,3,6),true,(390037/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 92, 11],⟨areaIndex (2,6,8),true,(9611/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(9611/31250)⟩, ⟨areaIndex (2,3,6),true,(390037/1000000)⟩, ⟨areaIndex (1,2,8),true,(36723/100000)⟩,
   ⟨areaIndex (0,3,5),true,(229103/500000)⟩, ⟨areaIndex (0,2,8),true,(421659/1000000)⟩, ⟨areaIndex (1,2,7),true,(18577/125000)⟩,
   ⟨areaIndex (0,2,7),true,(34189/200000)⟩, ⟨areaIndex (5,6,8),true,(212247/1000000)⟩, ⟨areaIndex (0,5,8),true,(136103/500000)⟩,
   ⟨areaIndex (0,1,8),true,(185223/1000000)⟩, ⟨areaIndex (5,6,7),true,(1949/15625)⟩, ⟨areaIndex (3,6,7),true,(3351/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[90, 89, 7],⟨areaIndex (3,5,6),true,(398247/1000000)⟩⟩, .regular ⟨.polynomial 2,[123, 94, 5, 100, 75],⟨areaIndex (0,2,7),true,(43129/250000)⟩⟩,
   .regular ⟨.polynomial 3,[116, 95, 4, 101, 76],⟨areaIndex (1,2,7),true,(149661/1000000)⟩⟩, .regular ⟨.polynomial 28,[125, 89, 119, 20, 85],⟨areaIndex (2,4,5),true,(31727/200000)⟩⟩,
   .regular ⟨.polynomial 10,[103, 70, 97, 116, 21, 114, 84],⟨areaIndex (4,7,8),true,(164581/1000000)⟩⟩, .regular ⟨.polynomial 34,[127, 95, 22, 8, 9, 97, 54],⟨areaIndex (0,4,8),true,(270533/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 23, 103, 97, 7, 92, 55],⟨areaIndex (4,6,8),true,(202963/1000000)⟩⟩, .regular ⟨.polynomial 31,[108, 17, 99, 102, 3, 18, 56],⟨areaIndex (4,6,7),true,(64211/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 21, 101],⟨areaIndex (0,2,8),true,(42323/100000)⟩⟩, .regular ⟨.polynomial 14,[6, 23, 102],⟨areaIndex (1,2,8),true,(14731/40000)⟩⟩,
   .regular ⟨.polynomial 32,[117, 114, 2],⟨areaIndex (1,4,7),true,(157211/500000)⟩⟩, .regular ⟨.polynomial 15,[110, 104, 6],⟨areaIndex (2,4,8),true,(350581/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(350581/1000000)⟩, ⟨areaIndex (1,4,7),true,(157211/500000)⟩, ⟨areaIndex (1,2,8),true,(14731/40000)⟩,
   ⟨areaIndex (0,2,8),true,(42323/100000)⟩, ⟨areaIndex (4,6,7),true,(64211/500000)⟩, ⟨areaIndex (4,6,8),true,(202963/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(270533/1000000)⟩, ⟨areaIndex (4,7,8),true,(164581/1000000)⟩, ⟨areaIndex (2,4,5),true,(31727/200000)⟩,
   ⟨areaIndex (1,2,7),true,(149661/1000000)⟩, ⟨areaIndex (0,2,7),true,(43129/250000)⟩, ⟨areaIndex (3,5,6),true,(398247/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[103, 101, 5],⟨areaIndex (3,4,6),true,(388963/1000000)⟩⟩, .regular ⟨.polynomial 17,[104, 101, 8],⟨areaIndex (3,4,7),true,(350581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[97, 105, 8, 131, 56, 124, 3],⟨areaIndex (1,7,8),true,(126309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 82, 125, 12, 24, 6, 132],⟨areaIndex (0,7,8),true,(159511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[96, 83, 126, 13, 119, 16, 105],⟨areaIndex (6,7,8),true,(30503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[96, 4, 124, 62, 142, 20, 133],⟨areaIndex (0,5,6),true,(65867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[95, 11, 121, 125, 128, 4, 106],⟨areaIndex (3,6,7),true,(134221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[95, 5, 118, 86, 116, 18, 106],⟨areaIndex (5,6,7),true,(63731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[96, 111, 8, 120, 148, 147, 146],⟨areaIndex (0,1,8),true,(46371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[97, 112, 9, 121, 54, 24, 137],⟨areaIndex (0,5,8),true,(10951/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[98, 113, 10, 122, 119, 21, 109],⟨areaIndex (5,6,8),true,(111457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[97, 18, 116, 122, 145, 14],⟨areaIndex (0,2,7),true,(43203/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(43203/250000)⟩, ⟨areaIndex (5,6,8),true,(111457/500000)⟩, ⟨areaIndex (0,5,8),true,(10951/40000)⟩,
   ⟨areaIndex (0,1,8),true,(46371/250000)⟩, ⟨areaIndex (5,6,7),true,(63731/500000)⟩, ⟨areaIndex (3,6,7),true,(134221/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(65867/500000)⟩, ⟨areaIndex (6,7,8),true,(30503/250000)⟩, ⟨areaIndex (0,7,8),true,(159511/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(126309/1000000)⟩, ⟨areaIndex (3,4,7),true,(350581/1000000)⟩, ⟨areaIndex (3,4,6),true,(388963/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[98, 19, 117, 123, 138, 14],⟨areaIndex (1,2,7),true,(74929/500000)⟩⟩, .regular ⟨.polynomial 23,[146, 7, 122],⟨areaIndex (0,2,5),true,(158867/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 10, 119],⟨areaIndex (0,2,8),true,(425323/1000000)⟩⟩, .regular ⟨.polynomial 33,[144, 5, 117],⟨areaIndex (0,3,5),true,(18391/40000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 13, 121],⟨areaIndex (1,2,8),true,(369167/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 124, 10],⟨areaIndex (2,3,6),true,(195109/500000)⟩⟩,
   .regular ⟨.polynomial 26,[125, 123, 13],⟨areaIndex (2,6,8),true,(77003/250000)⟩⟩, .regular ⟨.polynomial 27,[121, 120, 8],⟨areaIndex (3,5,6),true,(204457/500000)⟩⟩,
   .regular ⟨.polynomial 2,[154, 125, 5, 131, 106],⟨areaIndex (0,2,7),true,(86603/500000)⟩⟩, .regular ⟨.polynomial 3,[147, 126, 4, 132, 107],⟨areaIndex (1,2,7),true,(75013/500000)⟩⟩,
   .regular ⟨.polynomial 28,[156, 120, 150, 22, 116],⟨areaIndex (2,4,5),true,(2482/15625)⟩⟩, .regular ⟨.polynomial 10,[134, 101, 128, 147, 23, 145, 115],⟨areaIndex (4,7,8),true,(82367/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(82367/500000)⟩, ⟨areaIndex (2,4,5),true,(2482/15625)⟩, ⟨areaIndex (1,2,7),true,(75013/500000)⟩,
   ⟨areaIndex (0,2,7),true,(86603/500000)⟩, ⟨areaIndex (3,5,6),true,(204457/500000)⟩, ⟨areaIndex (2,6,8),true,(77003/250000)⟩,
   ⟨areaIndex (2,3,6),true,(195109/500000)⟩, ⟨areaIndex (1,2,8),true,(369167/1000000)⟩, ⟨areaIndex (0,3,5),true,(18391/40000)⟩,
   ⟨areaIndex (0,2,8),true,(425323/1000000)⟩, ⟨areaIndex (0,2,5),true,(158867/500000)⟩, ⟨areaIndex (1,2,7),true,(74929/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[158, 126, 24, 8, 9, 128, 85],⟨areaIndex (0,4,8),true,(34011/125000)⟩⟩, .regular ⟨.polynomial 30,[5, 25, 134, 128, 7, 123, 86],⟨areaIndex (4,6,8),true,(207603/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 18, 130, 133, 3, 19, 87],⟨areaIndex (4,6,7),true,(130571/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 23, 132],⟨areaIndex (0,2,8),true,(425717/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 25, 133],⟨areaIndex (1,2,8),true,(73867/200000)⟩⟩, .regular ⟨.polynomial 32,[148, 145, 2],⟨areaIndex (1,4,7),true,(316571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[141, 135, 6],⟨areaIndex (2,4,8),true,(175367/500000)⟩⟩, .regular ⟨.polynomial 16,[134, 132, 5],⟨areaIndex (3,4,6),true,(393603/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[135, 132, 8],⟨areaIndex (3,4,7),true,(175367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[128, 136, 8, 162, 87, 155, 3],⟨areaIndex (1,7,8),true,(12659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 113, 156, 12, 25, 6, 163],⟨areaIndex (0,7,8),true,(159909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[127, 114, 157, 13, 150, 16, 136],⟨areaIndex (6,7,8),true,(61037/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(61037/500000)⟩, ⟨areaIndex (0,7,8),true,(159909/1000000)⟩, ⟨areaIndex (1,7,8),true,(12659/100000)⟩,
   ⟨areaIndex (3,4,7),true,(175367/500000)⟩, ⟨areaIndex (3,4,6),true,(393603/1000000)⟩, ⟨areaIndex (2,4,8),true,(175367/500000)⟩,
   ⟨areaIndex (1,4,7),true,(316571/1000000)⟩, ⟨areaIndex (1,2,8),true,(73867/200000)⟩, ⟨areaIndex (0,2,8),true,(425717/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(130571/1000000)⟩, ⟨areaIndex (4,6,8),true,(207603/1000000)⟩, ⟨areaIndex (0,4,8),true,(34011/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[127, 4, 155, 93, 173, 20, 164],⟨areaIndex (0,5,6),true,(131901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[126, 11, 152, 156, 159, 4, 137],⟨areaIndex (3,6,7),true,(67123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[126, 5, 149, 117, 147, 18, 137],⟨areaIndex (5,6,7),true,(128667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[127, 142, 8, 151, 179, 178, 177],⟨areaIndex (0,1,8),true,(185519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[128, 143, 9, 152, 26, 24, 168],⟨areaIndex (0,5,8),true,(274541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[129, 144, 10, 153, 150, 21, 140],⟨areaIndex (5,6,8),true,(28439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[128, 18, 147, 153, 176, 14],⟨areaIndex (0,2,7),true,(1083/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[129, 19, 148, 154, 169, 14],⟨areaIndex (1,2,7),true,(75029/500000)⟩⟩,
   .regular ⟨.polynomial 23,[177, 7, 153],⟨areaIndex (0,2,5),true,(317901/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 10, 150],⟨areaIndex (0,2,8),true,(426189/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[175, 5, 148],⟨areaIndex (0,3,5),true,(460541/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 13, 152],⟨areaIndex (1,2,8),true,(23103/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(23103/62500)⟩, ⟨areaIndex (0,3,5),true,(460541/1000000)⟩, ⟨areaIndex (0,2,8),true,(426189/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(317901/1000000)⟩, ⟨areaIndex (1,2,7),true,(75029/500000)⟩, ⟨areaIndex (0,2,7),true,(1083/6250)⟩,
   ⟨areaIndex (5,6,8),true,(28439/125000)⟩, ⟨areaIndex (0,5,8),true,(274541/1000000)⟩, ⟨areaIndex (0,1,8),true,(185519/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(128667/1000000)⟩, ⟨areaIndex (3,6,7),true,(67123/500000)⟩, ⟨areaIndex (0,5,6),true,(131901/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[127, 155, 10],⟨areaIndex (2,3,6),true,(390243/1000000)⟩⟩, .regular ⟨.polynomial 26,[156, 154, 13],⟨areaIndex (2,6,8),true,(154037/500000)⟩⟩,
   .regular ⟨.polynomial 27,[152, 151, 8],⟨areaIndex (3,5,6),true,(51689/125000)⟩⟩, .regular ⟨.polynomial 2,[185, 156, 5, 162, 137],⟨areaIndex (0,2,7),true,(173369/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[178, 157, 4, 163, 138],⟨areaIndex (1,2,7),true,(150117/1000000)⟩⟩, .regular ⟨.polynomial 28,[187, 151, 181, 22, 147],⟨areaIndex (2,4,5),true,(158877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[165, 132, 159, 178, 23, 176, 146],⟨areaIndex (4,7,8),true,(32951/200000)⟩⟩, .regular ⟨.polynomial 34,[189, 157, 24, 8, 9, 159, 116],⟨areaIndex (0,4,8),true,(272551/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 25, 165, 159, 7, 154, 117],⟨areaIndex (4,6,8),true,(209453/1000000)⟩⟩, .regular ⟨.polynomial 31,[170, 18, 161, 164, 3, 19, 118],⟨areaIndex (4,6,7),true,(65751/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 23, 163],⟨areaIndex (0,2,8),true,(213139/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 25, 164],⟨areaIndex (1,2,8),true,(369707/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(369707/1000000)⟩, ⟨areaIndex (0,2,8),true,(213139/500000)⟩, ⟨areaIndex (4,6,7),true,(65751/500000)⟩,
   ⟨areaIndex (4,6,8),true,(209453/1000000)⟩, ⟨areaIndex (0,4,8),true,(272551/1000000)⟩, ⟨areaIndex (4,7,8),true,(32951/200000)⟩,
   ⟨areaIndex (2,4,5),true,(158877/1000000)⟩, ⟨areaIndex (1,2,7),true,(150117/1000000)⟩, ⟨areaIndex (0,2,7),true,(173369/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(51689/125000)⟩, ⟨areaIndex (2,6,8),true,(154037/500000)⟩, ⟨areaIndex (2,3,6),true,(390243/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[179, 176, 2],⟨areaIndex (1,4,7),true,(158751/500000)⟩⟩, .regular ⟨.polynomial 15,[172, 166, 6],⟨areaIndex (2,4,8),true,(70151/200000)⟩⟩,
   .regular ⟨.polynomial 16,[165, 163, 5],⟨areaIndex (3,4,6),true,(395453/1000000)⟩⟩, .regular ⟨.polynomial 17,[166, 163, 8],⟨areaIndex (3,4,7),true,(70151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[159, 167, 8, 193, 118, 186, 3],⟨areaIndex (1,7,8),true,(15839/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[157, 144, 187, 12, 25, 6, 194],⟨areaIndex (0,7,8),true,(159993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[158, 145, 188, 13, 181, 16, 167],⟨areaIndex (6,7,8),true,(61041/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[158, 4, 186, 124, 204, 20, 195],⟨areaIndex (0,5,6),true,(65991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[157, 11, 183, 187, 190, 4, 168],⟨areaIndex (3,6,7),true,(134249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[157, 5, 180, 148, 178, 18, 168],⟨areaIndex (5,6,7),true,(64593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[158, 173, 8, 182, 210, 209, 208],⟨areaIndex (0,1,8),true,(46381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[159, 174, 9, 183, 26, 24, 199],⟨areaIndex (0,5,8),true,(17181/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17181/62500)⟩, ⟨areaIndex (0,1,8),true,(46381/250000)⟩, ⟨areaIndex (5,6,7),true,(64593/500000)⟩,
   ⟨areaIndex (3,6,7),true,(134249/1000000)⟩, ⟨areaIndex (0,5,6),true,(65991/500000)⟩, ⟨areaIndex (6,7,8),true,(61041/500000)⟩,
   ⟨areaIndex (0,7,8),true,(159993/1000000)⟩, ⟨areaIndex (1,7,8),true,(15839/125000)⟩, ⟨areaIndex (3,4,7),true,(70151/200000)⟩,
   ⟨areaIndex (3,4,6),true,(395453/1000000)⟩, ⟨areaIndex (2,4,8),true,(70151/200000)⟩, ⟨areaIndex (1,4,7),true,(158751/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[160, 175, 10, 184, 181, 21, 171],⟨areaIndex (5,6,8),true,(114739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[159, 18, 178, 184, 207, 14],⟨areaIndex (0,2,7),true,(34677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[160, 19, 179, 185, 200, 14],⟨areaIndex (1,2,7),true,(9383/62500)⟩⟩, .regular ⟨.polynomial 23,[208, 7, 184],⟨areaIndex (0,2,5),true,(158991/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 10, 181],⟨areaIndex (0,2,8),true,(213189/500000)⟩⟩, .regular ⟨.polynomial 33,[206, 5, 179],⟨areaIndex (0,3,5),true,(14403/31250)⟩⟩,
   .regular ⟨.polynomial 0,[3, 13, 183],⟨areaIndex (1,2,8),true,(4623/12500)⟩⟩, .regular ⟨.polynomial 25,[158, 186, 10],⟨areaIndex (2,3,6),true,(195123/500000)⟩⟩,
   .regular ⟨.polynomial 26,[187, 185, 13],⟨areaIndex (2,6,8),true,(154041/500000)⟩⟩, .regular ⟨.polynomial 27,[183, 182, 8],⟨areaIndex (3,5,6),true,(207739/500000)⟩⟩,
   .regular ⟨.polynomial 2,[216, 187, 5, 193, 168],⟨areaIndex (0,2,7),true,(43351/250000)⟩⟩, .regular ⟨.polynomial 3,[209, 188, 4, 194, 169],⟨areaIndex (1,2,7),true,(150153/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(150153/1000000)⟩, ⟨areaIndex (0,2,7),true,(43351/250000)⟩, ⟨areaIndex (3,5,6),true,(207739/500000)⟩,
   ⟨areaIndex (2,6,8),true,(154041/500000)⟩, ⟨areaIndex (2,3,6),true,(195123/500000)⟩, ⟨areaIndex (1,2,8),true,(4623/12500)⟩,
   ⟨areaIndex (0,3,5),true,(14403/31250)⟩, ⟨areaIndex (0,2,8),true,(213189/500000)⟩, ⟨areaIndex (0,2,5),true,(158991/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9383/62500)⟩, ⟨areaIndex (0,2,7),true,(34677/200000)⟩, ⟨areaIndex (5,6,8),true,(114739/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[218, 182, 212, 22, 178],⟨areaIndex (2,4,5),true,(158881/1000000)⟩⟩, .regular ⟨.polynomial 10,[196, 163, 190, 209, 23, 207, 177],⟨areaIndex (4,7,8),true,(82379/500000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 188, 24, 8, 9, 190, 147],⟨areaIndex (0,4,8),true,(136359/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 25, 196, 190, 7, 185, 148],⟨areaIndex (4,6,8),true,(210223/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[201, 18, 192, 195, 3, 19, 149],⟨areaIndex (4,6,7),true,(1319/10000)⟩⟩, .regular ⟨.polynomial 12,[6, 23, 194],⟨areaIndex (0,2,8),true,(426397/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 25, 195],⟨areaIndex (1,2,8),true,(73973/200000)⟩⟩, .regular ⟨.polynomial 32,[210, 207, 2],⟨areaIndex (1,4,7),true,(3179/10000)⟩⟩,
   .regular ⟨.polynomial 15,[203, 197, 6],⟨areaIndex (2,4,8),true,(175379/500000)⟩⟩, .regular ⟨.polynomial 16,[196, 194, 5],⟨areaIndex (3,4,6),true,(396223/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[197, 194, 8],⟨areaIndex (3,4,7),true,(175379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[190, 198, 8, 224, 149, 217, 3],⟨areaIndex (1,7,8),true,(31691/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(31691/250000)⟩, ⟨areaIndex (3,4,7),true,(175379/500000)⟩, ⟨areaIndex (3,4,6),true,(396223/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(175379/500000)⟩, ⟨areaIndex (1,4,7),true,(3179/10000)⟩, ⟨areaIndex (1,2,8),true,(73973/200000)⟩,
   ⟨areaIndex (0,2,8),true,(426397/1000000)⟩, ⟨areaIndex (4,6,7),true,(1319/10000)⟩, ⟨areaIndex (4,6,8),true,(210223/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(136359/500000)⟩, ⟨areaIndex (4,7,8),true,(82379/500000)⟩, ⟨areaIndex (2,4,5),true,(158881/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[188, 175, 218, 12, 25, 6, 225],⟨areaIndex (0,7,8),true,(160011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[189, 176, 219, 13, 212, 16, 198],⟨areaIndex (6,7,8),true,(30521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[189, 4, 217, 155, 235, 20, 226],⟨areaIndex (0,5,6),true,(6601/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[188, 11, 214, 218, 221, 4, 199],⟨areaIndex (3,6,7),true,(537/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[188, 203, 7, 212, 24, 22, 228],⟨areaIndex (0,5,8),true,(275057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[189, 204, 8, 213, 210, 19, 200],⟨areaIndex (5,6,8),true,(230317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[188, 16, 207, 213, 236, 12],⟨areaIndex (0,2,7),true,(5419/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[189, 17, 208, 214, 229, 12],⟨areaIndex (1,2,7),true,(150157/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[237, 5, 213],⟨areaIndex (0,2,5),true,(15901/50000)⟩⟩, .regular ⟨.polynomial 24,[2, 8, 210],⟨areaIndex (0,2,8),true,(426419/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[235, 5, 208],⟨areaIndex (0,3,5),true,(461057/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 11, 212],⟨areaIndex (1,2,8),true,(369921/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(369921/1000000)⟩, ⟨areaIndex (0,3,5),true,(461057/1000000)⟩, ⟨areaIndex (0,2,8),true,(426419/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(15901/50000)⟩, ⟨areaIndex (1,2,7),true,(150157/1000000)⟩, ⟨areaIndex (0,2,7),true,(5419/31250)⟩,
   ⟨areaIndex (5,6,8),true,(230317/1000000)⟩, ⟨areaIndex (0,5,8),true,(275057/1000000)⟩, ⟨areaIndex (3,6,7),true,(537/4000)⟩,
   ⟨areaIndex (0,5,6),true,(6601/50000)⟩, ⟨areaIndex (6,7,8),true,(30521/250000)⟩, ⟨areaIndex (0,7,8),true,(160011/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[187, 215, 8],⟨areaIndex (2,3,6),true,(390247/1000000)⟩⟩, .regular ⟨.polynomial 26,[216, 214, 11],⟨areaIndex (2,6,8),true,(77021/250000)⟩⟩,
   .regular ⟨.polynomial 27,[212, 211, 8],⟨areaIndex (3,5,6),true,(416317/1000000)⟩⟩, .regular ⟨.polynomial 2,[245, 216, 5, 222, 197],⟨areaIndex (0,2,7),true,(43353/250000)⟩⟩,
   .regular ⟨.polynomial 3,[238, 217, 4, 223, 198],⟨areaIndex (1,2,7),true,(18771/125000)⟩⟩, .regular ⟨.polynomial 28,[247, 211, 241, 20, 207],⟨areaIndex (2,4,5),true,(79441/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 17, 219],⟨areaIndex (0,2,8),true,(426423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[207, 194, 237, 2, 44, 0, 244],⟨areaIndex (0,7,8),true,(80007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[204, 21, 227, 195, 225, 5, 215],⟨areaIndex (5,6,7),true,(64751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[205, 220, 24, 229, 12, 10, 245],⟨areaIndex (0,5,8),true,(27513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[206, 221, 25, 230, 227, 7, 217],⟨areaIndex (5,6,8),true,(115337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[205, 33, 224, 230, 253, 4],⟨areaIndex (0,2,7),true,(173413/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(173413/1000000)⟩, ⟨areaIndex (5,6,8),true,(115337/500000)⟩, ⟨areaIndex (0,5,8),true,(27513/100000)⟩,
   ⟨areaIndex (5,6,7),true,(64751/500000)⟩, ⟨areaIndex (0,7,8),true,(80007/500000)⟩, ⟨areaIndex (0,2,8),true,(426423/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(79441/500000)⟩, ⟨areaIndex (1,2,7),true,(18771/125000)⟩, ⟨areaIndex (0,2,7),true,(43353/250000)⟩,
   ⟨areaIndex (3,5,6),true,(416317/1000000)⟩, ⟨areaIndex (2,6,8),true,(77021/250000)⟩, ⟨areaIndex (2,3,6),true,(390247/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[0, 4, 225],⟨areaIndex (0,2,8),true,(426427/1000000)⟩⟩, .regular ⟨.polynomial 33,[250, 3, 223],⟨areaIndex (0,3,5),true,(46113/100000)⟩⟩,
   .regular ⟨.polynomial 27,[224, 223, 3],⟨areaIndex (3,5,6),true,(208337/500000)⟩⟩, .regular ⟨.polynomial 34,[257, 225, 30, 1, 2, 227, 184],⟨areaIndex (0,4,8),true,(54563/200000)⟩⟩,
   .regular ⟨.polynomial 31,[237, 7, 228, 231, 10, 24, 185],⟨areaIndex (4,6,7),true,(66071/500000)⟩⟩, .regular ⟨.polynomial 32,[244, 241, 0],⟨areaIndex (1,4,7),true,(159071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[221, 229, 2, 255, 180, 248, 0],⟨areaIndex (1,7,8),true,(31699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[215, 230, 34, 239, 236, 4, 226],⟨areaIndex (5,6,8),true,(115413/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 203, 224],⟨areaIndex (1,8,9),true,(81451/250000)⟩⟩, .regular ⟨.polynomial 27,[231, 230, 1],⟨areaIndex (3,5,6),true,(208413/500000)⟩⟩,
   .regular ⟨.polynomial 36,[249, 1, 248, 245, 219],⟨areaIndex (1,6,9),true,(40801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[219, 234, 38, 243, 240, 1, 230],⟨areaIndex (5,6,8),true,(230891/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(230891/1000000)⟩, ⟨areaIndex (1,6,9),true,(40801/250000)⟩, ⟨areaIndex (3,5,6),true,(208413/500000)⟩,
   ⟨areaIndex (1,8,9),true,(81451/250000)⟩, ⟨areaIndex (5,6,8),true,(115413/500000)⟩, ⟨areaIndex (1,7,8),true,(31699/250000)⟩,
   ⟨areaIndex (1,4,7),true,(159071/500000)⟩, ⟨areaIndex (4,6,7),true,(66071/500000)⟩, ⟨areaIndex (0,4,8),true,(54563/200000)⟩,
   ⟨areaIndex (3,5,6),true,(208337/500000)⟩, ⟨areaIndex (0,3,5),true,(46113/100000)⟩, ⟨areaIndex (0,2,8),true,(426427/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[234, 233, 0],⟨areaIndex (3,5,6),true,(416891/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 40, 242, 236, 24, 231, 194],⟨areaIndex (4,6,8),true,(210771/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[237, 235, 0],⟨areaIndex (3,4,6),true,(396771/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(396771/1000000)⟩, ⟨areaIndex (4,6,8),true,(210771/1000000)⟩, ⟨areaIndex (3,5,6),true,(416891/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(40801/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(175379/500000)⟩, ⟨areaIndex (2,6,8),true,(77021/250000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(396771/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhStage1
