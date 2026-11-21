module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1913/15625),(198221/1000000)), ((26493/250000),(396603/1000000)), ((790821/1000000),(173099/200000)), ((657519/1000000),(452163/500000)), ((790821/1000000),(173099/200000)), ((924211/1000000),(1)), ((26493/250000),(96117/200000)), ((67463/200000),(770107/1000000)), ((273053/500000),(772541/1000000)), ((278441/1000000),(570311/1000000)), ((679461/2000000),(543879/1000000)), ((623933/1000000),(874503/1000000)), ((235727/250000),(1)), ((212977/1000000),(459749/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (3,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(572758163929/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(209179/1000000)⟩, ⟨areaIndex (2,4,8),false,(1051529/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(173099/200000)⟩, ⟨areaIndex (2,3,4),false,(209179/1000000)⟩, ⟨areaIndex (1,4,5),false,(173099/200000)⟩,
   ⟨areaIndex (0,8,9),false,(288524040751/400000000000)⟩, ⟨areaIndex (0,5,9),false,(13712/15625)⟩, ⟨areaIndex (0,4,9),false,(161192622511/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(13712/15625)⟩, ⟨areaIndex (0,2,5),false,(148345843/195312500)⟩, ⟨areaIndex (0,2,4),false,(173099/200000)⟩,
   ⟨areaIndex (0,2,3),false,(32374053879/40000000000)⟩, ⟨areaIndex (0,1,7),false,(300705859831/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(339888771/976562500)⟩,
   ⟨areaIndex (0,1,4),false,(122386810283/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(427241836071/1000000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(790821/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(26901/200000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(738916979139/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(22420721651/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(49328189139/200000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(72599/100000)⟩,
   ⟨areaIndex (0,2,9),true,(187046999701/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(161601483597/400000000000)⟩, ⟨areaIndex (0,2,4),true,(790821/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(545590036427/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (572758163929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (209179/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1051529/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (173099/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (209179/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (173099/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (288524040751/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (13712/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (161192622511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (13712/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (148345843/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (173099/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (32374053879/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (300705859831/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (339888771/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (122386810283/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (427241836071/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (790821/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (26901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (738916979139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (22420721651/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (49328189139/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (72599/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (187046999701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (161601483597/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (790821/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (545590036427/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 7 0 1 2 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 8 0 2 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 3 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,2,4)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 7 0 1 2 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,2,5)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 0 1 2 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 8 1 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 8 9 0 2 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 43, 36],⟨areaIndex (0,1,6),false,(162047/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 53, 37],⟨areaIndex (0,5,6),false,(162047/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 49, 55, 53, 12],⟨areaIndex (0,1,3),true,(57861/200000)⟩⟩, .regular ⟨.polynomial 2,[57, 49, 56, 53, 13],⟨areaIndex (0,1,4),true,(37547/100000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 50, 57, 54, 19],⟨areaIndex (0,2,5),true,(29127/50000)⟩⟩, .regular ⟨.polynomial 3,[55, 39, 53, 40, 17],⟨areaIndex (2,4,9),true,(24391/200000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 35, 55, 38, 8],⟨areaIndex (0,2,7),true,(105673/500000)⟩⟩, .regular ⟨.polynomial 5,[42, 35, 41, 39, 8],⟨areaIndex (2,3,7),true,(101147/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 37, 40, 38, 10],⟨areaIndex (2,5,7),true,(78167/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 14, 5, 42, 55],⟨areaIndex (1,2,4),false,(162879/250000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 36, 56, 45, 13],⟨areaIndex (0,3,4),true,(192829/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 34, 5, 35, 15],⟨areaIndex (4,8,9),true,(89131/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(89131/500000)⟩, ⟨areaIndex (0,3,4),true,(192829/1000000)⟩, ⟨areaIndex (1,2,4),false,(162879/250000)⟩,
   ⟨areaIndex (2,5,7),true,(78167/500000)⟩, ⟨areaIndex (2,3,7),true,(101147/1000000)⟩, ⟨areaIndex (0,2,7),true,(105673/500000)⟩,
   ⟨areaIndex (2,4,9),true,(24391/200000)⟩, ⟨areaIndex (0,2,5),true,(29127/50000)⟩, ⟨areaIndex (0,1,4),true,(37547/100000)⟩,
   ⟨areaIndex (0,1,3),true,(57861/200000)⟩, ⟨areaIndex (0,5,6),false,(162047/1000000)⟩, ⟨areaIndex (0,1,6),false,(162047/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[22, 17, 65, 45, 58],⟨areaIndex (1,2,5),false,(39331/62500)⟩⟩, .regular ⟨.polynomial 11,[59, 49, 56, 50, 27],⟨areaIndex (4,5,6),true,(382883/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[60, 36, 56, 40, 23],⟨areaIndex (4,5,8),true,(24921/250000)⟩⟩, .regular ⟨.polynomial 13,[49, 3, 42, 38, 16],⟨areaIndex (3,8,9),true,(6353/31250)⟩⟩,
   .regular ⟨.polynomial 14,[70, 41, 66, 54, 12, 8, 6],⟨areaIndex (0,3,7),true,(184451/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 34, 11, 59, 65, 2, 25],⟨areaIndex (2,5,8),true,(151707/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 35, 47, 38, 49, 36, 18],⟨areaIndex (4,7,8),true,(64887/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 38, 65, 48, 14, 0, 22],⟨areaIndex (0,7,8),true,(49379/200000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 36, 43, 49, 54, 1, 21],⟨areaIndex (3,7,8),true,(39711/250000)⟩⟩, .regular ⟨.polynomial 19,[10, 39, 47, 62, 67, 42, 30],⟨areaIndex (4,7,9),true,(103837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 37, 72],⟨areaIndex (1,2,4),true,(394273/1000000)⟩⟩, .regular ⟨.polynomial 21,[55, 52, 4],⟨areaIndex (2,4,8),true,(157887/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(157887/500000)⟩, ⟨areaIndex (1,2,4),true,(394273/1000000)⟩, ⟨areaIndex (4,7,9),true,(103837/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(39711/250000)⟩, ⟨areaIndex (0,7,8),true,(49379/200000)⟩, ⟨areaIndex (4,7,8),true,(64887/500000)⟩,
   ⟨areaIndex (2,5,8),true,(151707/1000000)⟩, ⟨areaIndex (0,3,7),true,(184451/1000000)⟩, ⟨areaIndex (3,8,9),true,(6353/31250)⟩,
   ⟨areaIndex (4,5,8),true,(24921/250000)⟩, ⟨areaIndex (4,5,6),true,(382883/1000000)⟩, ⟨areaIndex (1,2,5),false,(39331/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[46, 3, 43],⟨areaIndex (3,5,7),true,(86211/250000)⟩⟩, .regular ⟨.polynomial 23,[47, 9, 42],⟨areaIndex (3,5,9),true,(24331/62500)⟩⟩,
   .support 24 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [22, 39] ⟨areaIndex (0,4,7),true,(132551/500000)⟩, .support 25 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [54, 29] ⟨areaIndex (2,4,9),true,(135609/1000000)⟩,
   .regular ⟨.polynomial 26,[15],⟨areaIndex (1,2,3),false,(39331/62500)⟩⟩, .regular ⟨.polynomial 27,[75],⟨areaIndex (0,2,5),true,(347/500)⟩⟩,
   .regular ⟨.polynomial 28,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[43, 23, 14, 24, 77, 64, 57],⟨areaIndex (4,5,7),true,(327141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[44, 24, 15, 25, 76, 8, 56],⟨areaIndex (4,7,8),true,(14377/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[41, 11, 74, 6, 87, 10, 73],⟨areaIndex (1,2,7),true,(127763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[40, 50, 75, 14, 23, 58, 57],⟨areaIndex (3,4,7),true,(105871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[6, 27, 73, 1, 31, 85, 24],⟨areaIndex (0,4,7),true,(155279/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(155279/500000)⟩, ⟨areaIndex (3,4,7),true,(105871/1000000)⟩, ⟨areaIndex (1,2,7),true,(127763/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(14377/100000)⟩, ⟨areaIndex (4,5,7),true,(327141/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (1,2,3),false,(39331/62500)⟩, ⟨areaIndex (2,4,9),true,(135609/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(132551/500000)⟩, ⟨areaIndex (3,5,9),true,(24331/62500)⟩, ⟨areaIndex (3,5,7),true,(86211/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 4, 27, 68, 70, 59, 10],⟨areaIndex (3,7,9),true,(124837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[39, 4, 66, 69, 70, 19],⟨areaIndex (2,5,7),true,(166719/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 67, 5],⟨areaIndex (2,4,8),true,(32977/100000)⟩⟩, .regular ⟨.polynomial 30,[1, 67, 57],⟨areaIndex (2,5,9),true,(352719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 2, 10, 72, 43],⟨areaIndex (0,2,7),true,(226907/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 58, 83, 1, 48],⟨areaIndex (2,5,8),true,(86339/500000)⟩⟩,
   .regular ⟨.polynomial 33,[96, 17, 12, 80, 95, 34, 29],⟨areaIndex (0,3,7),true,(6199/31250)⟩⟩, .regular ⟨.polynomial 18,[78, 59, 66, 72, 77, 10, 44],⟨areaIndex (3,7,8),true,(165067/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 58, 14],⟨areaIndex (1,2,5),true,(438953/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 86, 8],⟨areaIndex (0,3,9),true,(83241/200000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 2, 65],⟨areaIndex (3,5,7),true,(351067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[61, 83, 90, 99, 17, 2],⟨areaIndex (2,5,6),true,(302731/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(302731/1000000)⟩, ⟨areaIndex (3,5,7),true,(351067/1000000)⟩, ⟨areaIndex (0,3,9),true,(83241/200000)⟩,
   ⟨areaIndex (1,2,5),true,(438953/1000000)⟩, ⟨areaIndex (3,7,8),true,(165067/1000000)⟩, ⟨areaIndex (0,3,7),true,(6199/31250)⟩,
   ⟨areaIndex (2,5,8),true,(86339/500000)⟩, ⟨areaIndex (0,2,7),true,(226907/1000000)⟩, ⟨areaIndex (2,5,9),true,(352719/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32977/100000)⟩, ⟨areaIndex (2,5,7),true,(166719/1000000)⟩, ⟨areaIndex (3,7,9),true,(124837/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[60, 40, 5, 7, 92, 9, 72],⟨areaIndex (4,7,8),true,(151031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[60, 81, 13, 8, 3, 83, 72],⟨areaIndex (3,7,9),true,(127729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[52, 1, 79, 82, 83, 8],⟨areaIndex (2,5,7),true,(42607/250000)⟩⟩, .regular ⟨.polynomial 29,[83, 80, 2],⟨areaIndex (2,4,8),true,(337031/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 80, 70],⟨areaIndex (2,5,9),true,(89107/250000)⟩⟩, .regular ⟨.polynomial 31,[103, 2, 23, 85, 56],⟨areaIndex (0,2,7),true,(28787/125000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 71, 96, 1, 61],⟨areaIndex (2,5,8),true,(4343/25000)⟩⟩, .regular ⟨.polynomial 33,[109, 8, 25, 93, 108, 47, 42],⟨areaIndex (0,3,7),true,(24911/125000)⟩⟩,
   .regular ⟨.polynomial 18,[91, 72, 79, 85, 90, 7, 57],⟨areaIndex (3,7,8),true,(33659/200000)⟩⟩, .regular ⟨.polynomial 36,[111, 75, 12, 98, 110, 85, 67],⟨areaIndex (1,7,9),true,(3103/31250)⟩⟩,
   .regular ⟨.polynomial 35,[2, 99, 8],⟨areaIndex (0,3,9),true,(420017/1000000)⟩⟩, .regular ⟨.polynomial 22,[81, 2, 78],⟨areaIndex (3,5,7),true,(70859/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70859/200000)⟩, ⟨areaIndex (0,3,9),true,(420017/1000000)⟩, ⟨areaIndex (1,7,9),true,(3103/31250)⟩,
   ⟨areaIndex (3,7,8),true,(33659/200000)⟩, ⟨areaIndex (0,3,7),true,(24911/125000)⟩, ⟨areaIndex (2,5,8),true,(4343/25000)⟩,
   ⟨areaIndex (0,2,7),true,(28787/125000)⟩, ⟨areaIndex (2,5,9),true,(89107/250000)⟩, ⟨areaIndex (2,4,8),true,(337031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(42607/250000)⟩, ⟨areaIndex (3,7,9),true,(127729/1000000)⟩, ⟨areaIndex (4,7,8),true,(151031/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[72, 52, 4, 6, 104, 8, 84],⟨areaIndex (4,7,8),true,(2392/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[72, 93, 25, 7, 2, 95, 84],⟨areaIndex (3,7,9),true,(64069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[64, 1, 91, 94, 95, 7],⟨areaIndex (2,5,7),true,(170613/1000000)⟩⟩, .regular ⟨.polynomial 29,[95, 92, 2],⟨areaIndex (2,4,8),true,(21193/62500)⟩⟩,
   .regular ⟨.polynomial 30,[1, 92, 82],⟨areaIndex (2,5,9),true,(356613/1000000)⟩⟩, .regular ⟨.polynomial 31,[115, 2, 35, 97, 68],⟨areaIndex (0,2,7),true,(46093/200000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 83, 108, 1, 73],⟨areaIndex (2,5,8),true,(43443/250000)⟩⟩, .regular ⟨.polynomial 33,[121, 7, 37, 105, 120, 59, 54],⟨areaIndex (0,3,7),true,(39953/200000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 84, 91, 97, 102, 7, 69],⟨areaIndex (3,7,8),true,(169209/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 110, 7],⟨areaIndex (0,3,9),true,(420903/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[92, 1, 89],⟨areaIndex (3,5,7),true,(355209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[83, 63, 3, 5, 115, 7, 95],⟨areaIndex (4,7,8),true,(153739/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(153739/1000000)⟩, ⟨areaIndex (3,5,7),true,(355209/1000000)⟩, ⟨areaIndex (0,3,9),true,(420903/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(169209/1000000)⟩, ⟨areaIndex (0,3,7),true,(39953/200000)⟩, ⟨areaIndex (2,5,8),true,(43443/250000)⟩,
   ⟨areaIndex (0,2,7),true,(46093/200000)⟩, ⟨areaIndex (2,5,9),true,(356613/1000000)⟩, ⟨areaIndex (2,4,8),true,(21193/62500)⟩,
   ⟨areaIndex (2,5,7),true,(170613/1000000)⟩, ⟨areaIndex (3,7,9),true,(64069/500000)⟩, ⟨areaIndex (4,7,8),true,(2392/15625)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[83, 104, 36, 6, 2, 106, 95],⟨areaIndex (3,7,9),true,(64117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[75, 1, 102, 105, 106, 6],⟨areaIndex (2,5,7),true,(85311/500000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 103, 2],⟨areaIndex (2,4,8),true,(339739/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 103, 93],⟨areaIndex (2,5,9),true,(178311/500000)⟩⟩,
   .regular ⟨.polynomial 31,[126, 2, 46, 108, 79],⟨areaIndex (0,2,7),true,(230473/1000000)⟩⟩, .regular ⟨.polynomial 37,[116, 3, 42, 32, 115, 110, 46],⟨areaIndex (1,4,7),true,(83033/500000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 7, 48, 116, 131, 70, 65],⟨areaIndex (0,3,7),true,(1999/10000)⟩⟩, .regular ⟨.polynomial 18,[114, 95, 102, 108, 113, 7, 80],⟨areaIndex (3,7,8),true,(169499/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 121, 7],⟨areaIndex (0,3,9),true,(210567/500000)⟩⟩, .regular ⟨.polynomial 22,[103, 1, 100],⟨areaIndex (3,5,7),true,(355499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[94, 74, 3, 5, 126, 7, 106],⟨areaIndex (4,7,8),true,(153941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[94, 115, 47, 6, 2, 117, 106],⟨areaIndex (3,7,9),true,(64129/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(64129/500000)⟩, ⟨areaIndex (4,7,8),true,(153941/1000000)⟩, ⟨areaIndex (3,5,7),true,(355499/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(210567/500000)⟩, ⟨areaIndex (3,7,8),true,(169499/1000000)⟩, ⟨areaIndex (0,3,7),true,(1999/10000)⟩,
   ⟨areaIndex (1,4,7),true,(83033/500000)⟩, ⟨areaIndex (0,2,7),true,(230473/1000000)⟩, ⟨areaIndex (2,5,9),true,(178311/500000)⟩,
   ⟨areaIndex (2,4,8),true,(339739/1000000)⟩, ⟨areaIndex (2,5,7),true,(85311/500000)⟩, ⟨areaIndex (3,7,9),true,(64117/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[116, 113, 1],⟨areaIndex (2,4,8),true,(339941/1000000)⟩⟩, .regular ⟨.polynomial 33,[139, 3, 55, 123, 138, 77, 72],⟨areaIndex (0,3,7),true,(199943/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 102, 109, 115, 120, 3, 87],⟨areaIndex (3,7,8),true,(169589/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 128, 3],⟨areaIndex (0,3,9),true,(421201/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[110, 1, 107],⟨areaIndex (3,5,7),true,(355589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[101, 81, 3, 12, 133, 4, 113],⟨areaIndex (4,7,8),true,(38501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[101, 122, 54, 13, 2, 124, 113],⟨areaIndex (3,7,9),true,(64133/500000)⟩⟩, .regular ⟨.polynomial 29,[123, 120, 1],⟨areaIndex (2,4,8),true,(85001/250000)⟩⟩,
   .regular ⟨.polynomial 33,[146, 3, 62, 130, 145, 84, 79],⟨areaIndex (0,3,7),true,(49989/250000)⟩⟩, .regular ⟨.polynomial 18,[128, 109, 116, 122, 127, 3, 94],⟨areaIndex (3,7,8),true,(169617/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 135, 3],⟨areaIndex (0,3,9),true,(210611/500000)⟩⟩, .regular ⟨.polynomial 22,[117, 1, 114],⟨areaIndex (3,5,7),true,(355617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(355617/1000000)⟩, ⟨areaIndex (0,3,9),true,(210611/500000)⟩, ⟨areaIndex (3,7,8),true,(169617/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(49989/250000)⟩, ⟨areaIndex (2,4,8),true,(85001/250000)⟩, ⟨areaIndex (3,7,9),true,(64133/500000)⟩,
   ⟨areaIndex (4,7,8),true,(38501/250000)⟩, ⟨areaIndex (3,5,7),true,(355589/1000000)⟩, ⟨areaIndex (0,3,9),true,(421201/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(169589/1000000)⟩, ⟨areaIndex (0,3,7),true,(199943/1000000)⟩, ⟨areaIndex (2,4,8),true,(339941/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[108, 88, 3, 19, 140, 4, 120],⟨areaIndex (4,7,8),true,(19253/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[108, 129, 61, 20, 2, 131, 120],⟨areaIndex (3,7,9),true,(32067/250000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 127, 1],⟨areaIndex (2,4,8),true,(42503/125000)⟩⟩, .regular ⟨.polynomial 33,[153, 3, 69, 137, 152, 91, 86],⟨areaIndex (0,3,7),true,(4999/25000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 116, 123, 129, 134, 3, 101],⟨areaIndex (3,7,8),true,(1357/8000)⟩⟩, .regular ⟨.polynomial 35,[1, 142, 3],⟨areaIndex (0,3,9),true,(105307/250000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 1, 121],⟨areaIndex (3,5,7),true,(569/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[115, 95, 3, 26, 147, 4, 127],⟨areaIndex (4,7,8),true,(15403/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[115, 136, 68, 27, 2, 138, 127],⟨areaIndex (3,7,9),true,(128269/1000000)⟩⟩, .regular ⟨.polynomial 38,[143, 47, 0],⟨areaIndex (1,3,9),true,(64113/200000)⟩⟩,
   .regular ⟨.polynomial 29,[138, 135, 2],⟨areaIndex (2,4,8),true,(34003/100000)⟩⟩, .regular ⟨.polynomial 9,[0, 130, 79, 131, 111],⟨areaIndex (4,8,9),true,(105733/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(105733/500000)⟩, ⟨areaIndex (2,4,8),true,(34003/100000)⟩, ⟨areaIndex (1,3,9),true,(64113/200000)⟩,
   ⟨areaIndex (3,7,9),true,(128269/1000000)⟩, ⟨areaIndex (4,7,8),true,(15403/100000)⟩, ⟨areaIndex (3,5,7),true,(569/1600)⟩,
   ⟨areaIndex (0,3,9),true,(105307/250000)⟩, ⟨areaIndex (3,7,8),true,(1357/8000)⟩, ⟨areaIndex (0,3,7),true,(4999/25000)⟩,
   ⟨areaIndex (2,4,8),true,(42503/125000)⟩, ⟨areaIndex (3,7,9),true,(32067/250000)⟩, ⟨areaIndex (4,7,8),true,(19253/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[142, 0, 135, 131, 109],⟨areaIndex (3,8,9),true,(109029/500000)⟩⟩, .regular ⟨.polynomial 33,[163, 6, 79, 147, 162, 101, 96],⟨areaIndex (0,3,7),true,(199961/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[145, 126, 133, 139, 144, 6, 111],⟨areaIndex (3,7,8),true,(42407/250000)⟩⟩, .regular ⟨.polynomial 35,[1, 152, 6],⟨areaIndex (0,3,9),true,(42123/100000)⟩⟩,
   .regular ⟨.polynomial 22,[134, 1, 131],⟨areaIndex (3,5,7),true,(88907/250000)⟩⟩, .regular ⟨.polynomial 23,[135, 4, 130],⟨areaIndex (3,5,9),true,(202029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,9, true⟩,[128, 150, 157, 166, 2, 8, 0],⟨areaIndex (3,6,9),true,(369773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[127, 107, 5, 38, 159, 8, 139],⟨areaIndex (4,7,8),true,(9627/62500)⟩⟩,
   .regular ⟨.polynomial 29,[148, 145, 0],⟨areaIndex (2,4,8),true,(5313/15625)⟩⟩, .regular ⟨.polynomial 9,[0, 140, 89, 141, 121],⟨areaIndex (4,8,9),true,(211467/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[172, 5, 88, 156, 171, 110, 105],⟨areaIndex (0,3,7),true,(99981/500000)⟩⟩, .regular ⟨.polynomial 39,[96, 138, 156, 148, 74, 3, 122],⟨areaIndex (1,7,8),true,(39977/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(39977/200000)⟩, ⟨areaIndex (0,3,7),true,(99981/500000)⟩, ⟨areaIndex (4,8,9),true,(211467/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(5313/15625)⟩, ⟨areaIndex (4,7,8),true,(9627/62500)⟩, ⟨areaIndex (3,6,9),true,(369773/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(202029/500000)⟩, ⟨areaIndex (3,5,7),true,(88907/250000)⟩, ⟨areaIndex (0,3,9),true,(42123/100000)⟩,
   ⟨areaIndex (3,7,8),true,(42407/250000)⟩, ⟨areaIndex (0,3,7),true,(199961/1000000)⟩, ⟨areaIndex (3,8,9),true,(109029/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[170, 137, 166, 147, 90, 2, 123],⟨areaIndex (0,8,9),true,(239129/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(239129/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(57861/200000)⟩, ⟨areaIndex (0,1,4),true,(37547/100000)⟩,
   ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,6),false,(162047/1000000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(230473/1000000)⟩, ⟨areaIndex (0,3,7),true,(99981/500000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(162047/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(239129/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(64113/200000)⟩, ⟨areaIndex (1,4,7),true,(83033/500000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(39977/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(5313/15625)⟩, ⟨areaIndex (2,5,6),true,(302731/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(178311/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(369773/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(382883/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhppStage0
