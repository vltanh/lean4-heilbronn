module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(142701/500000)), ((253451/500000),(1388479/2000000)), ((606061/1000000),(907/1000)), ((21139/200000),(142701/500000)), ((160893/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(182147/250000)), ((212863/1000000),(8246/15625)), ((504801/1000000),(352143/500000)), ((479239/1000000),(854507/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(1717752721203494167/3177965500000000000)⟩, ⟨areaIndex (2,4,8),false,(540218189949/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(476429057/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(856992749/1000000000)⟩, ⟨areaIndex (1,4,8),false,(598591/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(1177089/2000000)⟩, ⟨areaIndex (1,2,4),false,(1177089/2000000)⟩, ⟨areaIndex (1,2,3),false,(1067619723/2000000000)⟩,
   ⟨areaIndex (0,5,8),false,(309934083591/500000000000)⟩, ⟨areaIndex (0,4,8),false,(290941960431/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(477389156241/800000000000)⟩,
   ⟨areaIndex (0,2,5),false,(1222051741623/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(51618800859/80000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(93480012699/125000000000)⟩, ⟨areaIndex (1,3,4),true,(357299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(733944865599/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(91579434649/250000000000)⟩, ⟨areaIndex (0,1,8),true,(98491208583/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (1717752721203494167/3177965500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (540218189949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476429057/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (856992749/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (598591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (1177089/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1177089/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (1067619723/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (309934083591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (290941960431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (477389156241/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1222051741623/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (51618800859/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (93480012699/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (357299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (733944865599/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (91579434649/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (98491208583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,8) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 4 5 6

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 3 5 6

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 6 1 2 3 4

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 3 5 6

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 6 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 6 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 7 0 1 2 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 6 1 2 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 6 1 2 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 1 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,5,6)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,6)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,6,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,6,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,6,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,5) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,5,7) 6

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 6 1 2 4 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 7 0 1 3 4

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,4) 6

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,4,6)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,4,8) 6

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 3 4 5 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,5,7) 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((-1),[(1,2,8),(2,6,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,6)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 6) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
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
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 26],⟨areaIndex (4,7,8),false,(354219/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 51, 57, 55, 11],⟨areaIndex (0,3,6),true,(62891/500000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 28, 61, 33, 3],⟨areaIndex (0,2,7),true,(22241/200000)⟩⟩, .regular ⟨.polynomial 3,[51, 35, 50, 40, 5],⟨areaIndex (1,2,4),true,(234153/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 30, 38, 35, 5],⟨areaIndex (2,3,7),true,(33871/250000)⟩⟩, .regular ⟨.polynomial 5,[72, 29, 61, 48, 18],⟨areaIndex (1,3,8),true,(99407/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 1, 47, 43, 14],⟨areaIndex (3,4,7),true,(302277/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 32, 62, 44, 20],⟨areaIndex (2,4,5),true,(119059/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 25, 61, 26, 18],⟨areaIndex (4,5,9),true,(62891/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 7, 28, 70, 38, 67, 21],⟨areaIndex (2,4,6),true,(129053/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 64, 39, 68, 45, 65, 26],⟨areaIndex (3,5,6),true,(24027/100000)⟩⟩, .regular ⟨.polynomial 11,[59, 65, 48, 75, 7, 9, 16],⟨areaIndex (0,2,6),true,(33529/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(33529/250000)⟩, ⟨areaIndex (3,5,6),true,(24027/100000)⟩, ⟨areaIndex (2,4,6),true,(129053/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(62891/500000)⟩, ⟨areaIndex (2,4,5),true,(119059/1000000)⟩, ⟨areaIndex (3,4,7),true,(302277/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(99407/1000000)⟩, ⟨areaIndex (2,3,7),true,(33871/250000)⟩, ⟨areaIndex (1,2,4),true,(234153/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(22241/200000)⟩, ⟨areaIndex (0,3,6),true,(62891/500000)⟩, ⟨areaIndex (4,7,8),false,(354219/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 62, 1, 74, 52, 68, 21],⟨areaIndex (1,3,6),true,(164329/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 7, 39, 56, 43, 54, 21],⟨areaIndex (4,7,8),true,(95211/500000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 8, 40, 57, 44, 55, 13],⟨areaIndex (1,2,3),true,(286967/1000000)⟩⟩, .regular ⟨.polynomial 14,[43, 9, 41, 2, 42, 56, 23],⟨areaIndex (6,7,8),true,(18911/200000)⟩⟩,
   .regular ⟨.polynomial 15,[74, 42, 40, 13, 72, 47, 26],⟨areaIndex (2,3,7),true,(35889/250000)⟩⟩, .regular ⟨.polynomial 16,[7, 39, 44, 42, 47, 6, 19],⟨areaIndex (4,6,8),true,(55089/500000)⟩⟩,
   .regular ⟨.polynomial 17,[86, 11, 78, 59, 84, 1, 25],⟨areaIndex (0,3,7),true,(131533/1000000)⟩⟩, .regular ⟨.polynomial 18,[50, 39, 5, 52, 45, 42, 20],⟨areaIndex (3,7,9),true,(48411/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 38, 62, 50, 67, 44, 22],⟨areaIndex (1,4,8),true,(274209/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 40, 58, 61, 64, 50, 28],⟨areaIndex (3,5,6),true,(267927/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 62, 1, 51, 67, 41, 29],⟨areaIndex (5,6,8),true,(131503/1000000)⟩⟩, .regular ⟨.polynomial 22,[90, 9, 81, 61, 89, 44, 28],⟨areaIndex (0,7,8),true,(957/8000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(957/8000)⟩, ⟨areaIndex (5,6,8),true,(131503/1000000)⟩, ⟨areaIndex (3,5,6),true,(267927/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(274209/1000000)⟩, ⟨areaIndex (3,7,9),true,(48411/500000)⟩, ⟨areaIndex (0,3,7),true,(131533/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(55089/500000)⟩, ⟨areaIndex (2,3,7),true,(35889/250000)⟩, ⟨areaIndex (6,7,8),true,(18911/200000)⟩,
   ⟨areaIndex (1,2,3),true,(286967/1000000)⟩, ⟨areaIndex (4,7,8),true,(95211/500000)⟩, ⟨areaIndex (1,3,6),true,(164329/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[21, 5, 7],⟨areaIndex (0,2,3),true,(193147/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 77, 54],⟨areaIndex (0,2,5),true,(80029/250000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 24, 80],⟨areaIndex (3,4,6),false,(609967/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 76, 7],⟨areaIndex (0,3,9),true,(64271/200000)⟩⟩,
   .regular ⟨.polynomial 27,[82, 78, 10],⟨areaIndex (0,4,8),true,(148089/500000)⟩⟩, .regular ⟨.polynomial 28,[81, 79, 6],⟨areaIndex (0,5,8),true,(317503/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 71, 13],⟨areaIndex (1,2,3),true,(82389/250000)⟩⟩, .regular ⟨.polynomial 30,[34, 14, 62],⟨areaIndex (3,4,7),false,(620437/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[63, 58, 18],⟨areaIndex (2,4,8),true,(188211/500000)⟩⟩, .regular ⟨.polynomial 32,[61, 59, 17],⟨areaIndex (2,6,8),true,(56111/200000)⟩⟩,
   .regular ⟨.polynomial 33,[58, 55, 20],⟨areaIndex (3,4,7),true,(188211/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 56, 21],⟨areaIndex (3,4,8),false,(67403/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(67403/200000)⟩, ⟨areaIndex (3,4,7),true,(188211/500000)⟩, ⟨areaIndex (2,6,8),true,(56111/200000)⟩,
   ⟨areaIndex (2,4,8),true,(188211/500000)⟩, ⟨areaIndex (3,4,7),false,(620437/1000000)⟩, ⟨areaIndex (1,2,3),true,(82389/250000)⟩,
   ⟨areaIndex (0,5,8),true,(317503/1000000)⟩, ⟨areaIndex (0,4,8),true,(148089/500000)⟩, ⟨areaIndex (0,3,9),true,(64271/200000)⟩,
   ⟨areaIndex (3,4,6),false,(609967/1000000)⟩, ⟨areaIndex (0,2,5),true,(80029/250000)⟩, ⟨areaIndex (0,2,3),true,(193147/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [3, 36] ⟨areaIndex (4,6,8),true,(44383/250000)⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 38] ⟨areaIndex (2,4,6),true,(132401/1000000)⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(82389/250000)⟩⟩, .regular ⟨.polynomial 37,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 66, 16, 37, 12, 73, 60],⟨areaIndex (3,7,9),true,(32147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[54, 65, 12, 97, 16, 78],⟨areaIndex (2,3,8),true,(121227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[54, 64, 12, 98, 105, 83, 81],⟨areaIndex (1,7,8),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 2, 92, 24, 111, 12, 87],⟨areaIndex (1,2,7),true,(120949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[54, 7, 94, 98, 111, 87, 38],⟨areaIndex (1,3,6),true,(4393/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,2,8, true⟩,[55, 8, 95, 99, 59, 46],⟨areaIndex (2,6,8),false,(49233/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[55, 23, 96, 98, 114, 7, 91],⟨areaIndex (1,2,6),true,(39099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[56, 24, 97, 99, 110, 86, 4],⟨areaIndex (1,6,7),true,(61927/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(61927/500000)⟩, ⟨areaIndex (1,2,6),true,(39099/250000)⟩, ⟨areaIndex (2,6,8),false,(49233/100000)⟩,
   ⟨areaIndex (1,3,6),true,(4393/20000)⟩, ⟨areaIndex (1,2,7),true,(120949/1000000)⟩, ⟨areaIndex (1,7,8),true,(112653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(121227/1000000)⟩, ⟨areaIndex (3,7,9),true,(32147/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(82389/250000)⟩, ⟨areaIndex (2,4,6),true,(132401/1000000)⟩, ⟨areaIndex (4,6,8),true,(44383/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[54, 77, 88, 1, 91, 85, 73],⟨areaIndex (3,4,6),true,(286191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[52, 14, 80, 32, 117, 116, 115],⟨areaIndex (0,1,7),true,(51809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[53, 15, 81, 33, 79, 28, 69],⟨areaIndex (5,6,7),true,(55991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[54, 75, 18, 9, 119, 118, 117],⟨areaIndex (0,1,8),true,(64583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[55, 76, 19, 10, 26, 109, 107],⟨areaIndex (0,5,8),true,(381627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[54, 39, 79, 84, 56, 17],⟨areaIndex (3,4,7),false,(77493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[0, 40, 75, 78, 91, 37],⟨areaIndex (2,3,8),true,(31411/250000)⟩⟩, .regular ⟨.polynomial 38,[11, 96, 38],⟨areaIndex (1,2,3),true,(71501/200000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 96, 85],⟨areaIndex (1,2,5),true,(85599/250000)⟩⟩, .regular ⟨.polynomial 40,[13, 14, 83],⟨areaIndex (1,2,8),true,(163301/500000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 10, 7],⟨areaIndex (1,5,7),true,(82209/250000)⟩⟩, .regular ⟨.polynomial 42,[127, 102, 125, 3, 66],⟨areaIndex (0,1,3),true,(177121/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(177121/1000000)⟩, ⟨areaIndex (1,5,7),true,(82209/250000)⟩, ⟨areaIndex (1,2,8),true,(163301/500000)⟩,
   ⟨areaIndex (1,2,5),true,(85599/250000)⟩, ⟨areaIndex (1,2,3),true,(71501/200000)⟩, ⟨areaIndex (2,3,8),true,(31411/250000)⟩,
   ⟨areaIndex (3,4,7),false,(77493/125000)⟩, ⟨areaIndex (0,5,8),true,(381627/1000000)⟩, ⟨areaIndex (0,1,8),true,(64583/500000)⟩,
   ⟨areaIndex (5,6,7),true,(55991/500000)⟩, ⟨areaIndex (0,1,7),true,(51809/500000)⟩, ⟨areaIndex (3,4,6),true,(286191/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[4, 52, 3, 97, 20],⟨areaIndex (1,2,4),true,(77229/250000)⟩⟩, .regular ⟨.polynomial 43,[1, 26, 119, 102, 66],⟨areaIndex (0,3,7),true,(73361/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 86, 118, 105, 75],⟨areaIndex (1,3,8),true,(50033/500000)⟩⟩, .regular ⟨.polynomial 44,[100, 82, 25, 88, 36],⟨areaIndex (2,4,5),true,(125999/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 114, 31, 128, 6, 118, 68],⟨areaIndex (0,2,6),true,(157219/1000000)⟩⟩, .regular ⟨.polynomial 13,[96, 2, 91, 108, 32, 106, 73],⟨areaIndex (4,7,8),true,(20751/100000)⟩⟩,
   .regular ⟨.polynomial 14,[94, 3, 92, 21, 32, 107, 74],⟨areaIndex (6,7,8),true,(52289/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 98, 125, 23, 133, 50, 72],⟨areaIndex (0,2,7),true,(32311/250000)⟩⟩,
   .regular ⟨.polynomial 15,[126, 94, 92, 0, 124, 99, 78],⟨areaIndex (2,3,7),true,(146439/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 87, 111, 36, 12, 93, 29],⟨areaIndex (1,4,8),true,(95533/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 89, 107, 110, 113, 99, 77],⟨areaIndex (3,5,6),true,(139537/500000)⟩⟩, .regular ⟨.polynomial 21,[38, 111, 1, 100, 13, 90, 78],⟨areaIndex (5,6,8),true,(171473/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(171473/1000000)⟩, ⟨areaIndex (3,5,6),true,(139537/500000)⟩, ⟨areaIndex (1,4,8),true,(95533/250000)⟩,
   ⟨areaIndex (2,3,7),true,(146439/1000000)⟩, ⟨areaIndex (0,2,7),true,(32311/250000)⟩, ⟨areaIndex (6,7,8),true,(52289/500000)⟩,
   ⟨areaIndex (4,7,8),true,(20751/100000)⟩, ⟨areaIndex (0,2,6),true,(157219/1000000)⟩, ⟨areaIndex (2,4,5),true,(125999/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(50033/500000)⟩, ⟨areaIndex (0,3,7),true,(73361/500000)⟩, ⟨areaIndex (1,2,4),true,(77229/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[12, 6, 130, 29, 138, 93, 77],⟨areaIndex (0,7,8),true,(13951/100000)⟩⟩, .regular ⟨.polynomial 24,[8, 125, 102],⟨areaIndex (0,2,5),true,(343219/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 1, 100],⟨areaIndex (0,2,8),true,(180877/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 124, 34],⟨areaIndex (0,3,9),true,(36831/100000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 117, 7],⟨areaIndex (1,2,3),true,(90097/250000)⟩⟩, .regular ⟨.polynomial 31,[108, 103, 11],⟨areaIndex (2,4,8),true,(39351/100000)⟩⟩,
   .regular ⟨.polynomial 32,[106, 104, 11],⟨areaIndex (2,6,8),true,(145289/500000)⟩⟩, .regular ⟨.polynomial 33,[103, 100, 13],⟨areaIndex (3,4,7),true,(39351/100000)⟩⟩,
   .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 34] ⟨areaIndex (4,6,8),true,(6379/31250)⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 82] ⟨areaIndex (2,4,6),true,(137131/1000000)⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(90097/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[97, 109, 10, 15, 7, 116, 103],⟨areaIndex (3,7,9),true,(67953/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(67953/500000)⟩, ⟨areaIndex (1,2,5),true,(90097/250000)⟩, ⟨areaIndex (2,4,6),true,(137131/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(6379/31250)⟩, ⟨areaIndex (3,4,7),true,(39351/100000)⟩, ⟨areaIndex (2,6,8),true,(145289/500000)⟩,
   ⟨areaIndex (2,4,8),true,(39351/100000)⟩, ⟨areaIndex (1,2,3),true,(90097/250000)⟩, ⟨areaIndex (0,3,9),true,(36831/100000)⟩,
   ⟨areaIndex (0,2,8),true,(180877/500000)⟩, ⟨areaIndex (0,2,5),true,(343219/1000000)⟩, ⟨areaIndex (0,7,8),true,(13951/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[96, 106, 31, 140, 34, 125, 25],⟨areaIndex (1,7,8),true,(119041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 1, 134, 23, 153, 8, 129],⟨areaIndex (1,2,7),true,(124591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[96, 5, 136, 140, 26, 129, 23],⟨areaIndex (1,3,6),true,(45063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[96, 15, 137, 139, 37, 28, 2],⟨areaIndex (1,6,7),true,(139721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 19, 129, 2, 36, 13, 144],⟨areaIndex (0,7,8),true,(149743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[92, 9, 120, 20, 157, 29, 155],⟨areaIndex (0,1,7),true,(104297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[93, 10, 121, 21, 119, 19, 109],⟨areaIndex (5,6,7),true,(14149/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[94, 115, 13, 36, 159, 31, 157],⟨areaIndex (0,1,8),true,(133487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[95, 116, 14, 37, 18, 149, 147],⟨areaIndex (0,5,8),true,(396117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[96, 117, 15, 38, 122, 22, 112],⟨areaIndex (5,6,8),true,(4461/25000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 135, 25],⟨areaIndex (1,2,3),true,(36403/100000)⟩⟩, .regular ⟨.polynomial 40,[9, 10, 121],⟨areaIndex (1,2,8),true,(42079/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(42079/125000)⟩, ⟨areaIndex (1,2,3),true,(36403/100000)⟩, ⟨areaIndex (5,6,8),true,(4461/25000)⟩,
   ⟨areaIndex (0,5,8),true,(396117/1000000)⟩, ⟨areaIndex (0,1,8),true,(133487/1000000)⟩, ⟨areaIndex (5,6,7),true,(14149/125000)⟩,
   ⟨areaIndex (0,1,7),true,(104297/1000000)⟩, ⟨areaIndex (0,7,8),true,(149743/1000000)⟩, ⟨areaIndex (1,6,7),true,(139721/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(45063/200000)⟩, ⟨areaIndex (1,2,7),true,(124591/1000000)⟩, ⟨areaIndex (1,7,8),true,(119041/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[136, 8, 5],⟨areaIndex (1,5,7),true,(345913/1000000)⟩⟩, .regular ⟨.polynomial 42,[165, 140, 163, 2, 104],⟨areaIndex (0,1,3),true,(178293/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 34, 15, 135, 58],⟨areaIndex (1,2,4),true,(81581/250000)⟩⟩, .regular ⟨.polynomial 43,[1, 19, 157, 140, 104],⟨areaIndex (0,3,7),true,(75311/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 124, 156, 143, 113],⟨areaIndex (1,3,8),true,(100197/1000000)⟩⟩, .regular ⟨.polynomial 44,[138, 120, 19, 126, 74],⟨areaIndex (2,4,5),true,(396/3125)⟩⟩,
   .regular ⟨.polynomial 48,[24, 123, 128, 126, 101],⟨areaIndex (2,3,8),true,(31933/250000)⟩⟩, .regular ⟨.polynomial 45,[4, 153, 25, 167, 7, 157, 107],⟨areaIndex (0,2,6),true,(164137/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 3, 130, 147, 26, 145, 112],⟨areaIndex (4,7,8),true,(21051/100000)⟩⟩, .regular ⟨.polynomial 14,[133, 4, 131, 18, 26, 146, 113],⟨areaIndex (6,7,8),true,(53667/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 137, 164, 20, 172, 37, 111],⟨areaIndex (0,2,7),true,(132533/1000000)⟩⟩, .regular ⟨.polynomial 15,[165, 133, 131, 0, 163, 138, 117],⟨areaIndex (2,3,7),true,(36741/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(36741/250000)⟩, ⟨areaIndex (0,2,7),true,(132533/1000000)⟩, ⟨areaIndex (6,7,8),true,(53667/500000)⟩,
   ⟨areaIndex (4,7,8),true,(21051/100000)⟩, ⟨areaIndex (0,2,6),true,(164137/1000000)⟩, ⟨areaIndex (2,3,8),true,(31933/250000)⟩,
   ⟨areaIndex (2,4,5),true,(396/3125)⟩, ⟨areaIndex (1,3,8),true,(100197/1000000)⟩, ⟨areaIndex (0,3,7),true,(75311/500000)⟩,
   ⟨areaIndex (1,2,4),true,(81581/250000)⟩, ⟨areaIndex (0,1,3),true,(178293/1000000)⟩, ⟨areaIndex (1,5,7),true,(345913/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[13, 127, 145, 148, 151, 137, 115],⟨areaIndex (3,5,6),true,(56021/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 161, 138],⟨areaIndex (0,2,5),true,(350137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 21, 136],⟨areaIndex (0,2,8),true,(93819/250000)⟩⟩, .regular ⟨.polynomial 26,[11, 160, 27],⟨areaIndex (0,3,9),true,(47441/125000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 153, 4],⟨areaIndex (1,2,3),true,(72911/200000)⟩⟩, .regular ⟨.polynomial 31,[144, 139, 8],⟨areaIndex (2,4,8),true,(39651/100000)⟩⟩,
   .regular ⟨.polynomial 32,[142, 140, 8],⟨areaIndex (2,6,8),true,(146667/500000)⟩⟩, .regular ⟨.polynomial 33,[139, 136, 10],⟨areaIndex (3,4,7),true,(39651/100000)⟩⟩,
   .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 70] ⟨areaIndex (4,6,8),true,(41137/200000)⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 118] ⟨areaIndex (2,4,6),true,(2163/15625)⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(72911/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[133, 145, 30, 12, 7, 152, 139],⟨areaIndex (3,7,9),true,(68827/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(68827/500000)⟩, ⟨areaIndex (1,2,5),true,(72911/200000)⟩, ⟨areaIndex (2,4,6),true,(2163/15625)⟩,
   ⟨areaIndex (4,6,8),true,(41137/200000)⟩, ⟨areaIndex (3,4,7),true,(39651/100000)⟩, ⟨areaIndex (2,6,8),true,(146667/500000)⟩,
   ⟨areaIndex (2,4,8),true,(39651/100000)⟩, ⟨areaIndex (1,2,3),true,(72911/200000)⟩, ⟨areaIndex (0,3,9),true,(47441/125000)⟩,
   ⟨areaIndex (0,2,8),true,(93819/250000)⟩, ⟨areaIndex (0,2,5),true,(350137/1000000)⟩, ⟨areaIndex (3,5,6),true,(56021/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[132, 142, 27, 176, 30, 161, 23],⟨areaIndex (1,7,8),true,(120917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[132, 1, 170, 21, 189, 8, 165],⟨areaIndex (1,2,7),true,(31271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[132, 5, 172, 176, 24, 165, 21],⟨areaIndex (1,3,6),true,(225999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[132, 29, 173, 175, 33, 26, 2],⟨areaIndex (1,6,7),true,(447/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[132, 16, 165, 2, 32, 13, 180],⟨areaIndex (0,7,8),true,(38331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[128, 9, 156, 17, 193, 27, 191],⟨areaIndex (0,1,7),true,(6527/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[129, 10, 157, 18, 155, 17, 145],⟨areaIndex (5,6,7),true,(14163/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[130, 151, 13, 24, 195, 29, 193],⟨areaIndex (0,1,8),true,(26871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[131, 152, 14, 25, 18, 185, 183],⟨areaIndex (0,5,8),true,(99743/250000)⟩⟩, .regular ⟨.polynomial 49,[25, 183, 11],⟨areaIndex (0,2,4),true,(395569/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 5, 156],⟨areaIndex (0,2,8),true,(378857/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 172, 23],⟨areaIndex (1,2,3),true,(45631/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(45631/125000)⟩, ⟨areaIndex (0,2,8),true,(378857/1000000)⟩, ⟨areaIndex (0,2,4),true,(395569/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99743/250000)⟩, ⟨areaIndex (0,1,8),true,(26871/200000)⟩, ⟨areaIndex (5,6,7),true,(14163/125000)⟩,
   ⟨areaIndex (0,1,7),true,(6527/62500)⟩, ⟨areaIndex (0,7,8),true,(38331/250000)⟩, ⟨areaIndex (1,6,7),true,(447/3125)⟩,
   ⟨areaIndex (1,3,6),true,(225999/1000000)⟩, ⟨areaIndex (1,2,7),true,(31271/250000)⟩, ⟨areaIndex (1,7,8),true,(120917/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[10, 11, 158],⟨areaIndex (1,2,8),true,(339001/1000000)⟩⟩, .regular ⟨.polynomial 41,[173, 9, 6],⟨areaIndex (1,5,7),true,(10917/31250)⟩⟩,
   .regular ⟨.polynomial 42,[202, 177, 200, 2, 141],⟨areaIndex (0,1,3),true,(44619/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 161, 4, 166, 136],⟨areaIndex (0,2,7),true,(133319/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 34, 17, 173, 96],⟨areaIndex (1,2,4),true,(41243/125000)⟩⟩, .regular ⟨.polynomial 5,[2, 161, 193, 180, 150],⟨areaIndex (1,3,8),true,(50109/500000)⟩⟩,
   .regular ⟨.polynomial 44,[175, 157, 20, 163, 111],⟨areaIndex (2,4,5),true,(63459/500000)⟩⟩, .regular ⟨.polynomial 48,[25, 160, 165, 163, 138],⟨areaIndex (2,3,8),true,(3213/25000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 190, 26, 204, 7, 194, 144],⟨areaIndex (0,2,6),true,(82767/500000)⟩⟩, .regular ⟨.polynomial 13,[172, 3, 167, 184, 27, 182, 149],⟨areaIndex (4,7,8),true,(52759/250000)⟩⟩,
   .regular ⟨.polynomial 14,[170, 4, 168, 19, 27, 183, 150],⟨areaIndex (6,7,8),true,(107937/1000000)⟩⟩, .regular ⟨.polynomial 15,[201, 169, 167, 7, 199, 174, 153],⟨areaIndex (2,3,7),true,(14709/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14709/100000)⟩, ⟨areaIndex (6,7,8),true,(107937/1000000)⟩, ⟨areaIndex (4,7,8),true,(52759/250000)⟩,
   ⟨areaIndex (0,2,6),true,(82767/500000)⟩, ⟨areaIndex (2,3,8),true,(3213/25000)⟩, ⟨areaIndex (2,4,5),true,(63459/500000)⟩,
   ⟨areaIndex (1,3,8),true,(50109/500000)⟩, ⟨areaIndex (1,2,4),true,(41243/125000)⟩, ⟨areaIndex (0,2,7),true,(133319/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(44619/250000)⟩, ⟨areaIndex (1,5,7),true,(10917/31250)⟩, ⟨areaIndex (1,2,8),true,(339001/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[212, 28, 14, 185, 210, 0, 151],⟨areaIndex (0,3,7),true,(151577/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 163, 187, 31, 26, 169, 105],⟨areaIndex (1,4,8),true,(401741/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 165, 183, 186, 189, 175, 153],⟨areaIndex (3,5,6),true,(140133/500000)⟩⟩, .regular ⟨.polynomial 21,[33, 187, 1, 176, 14, 166, 154],⟨areaIndex (5,6,8),true,(35941/200000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 202, 30],⟨areaIndex (0,2,4),true,(198483/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 201, 178],⟨areaIndex (0,2,5),true,(175767/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 25, 176],⟨areaIndex (0,2,8),true,(379643/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 200, 31],⟨areaIndex (0,3,9),true,(382231/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 193, 8],⟨areaIndex (1,2,3),true,(182587/500000)⟩⟩, .regular ⟨.polynomial 31,[184, 179, 11],⟨areaIndex (2,4,8),true,(99259/250000)⟩⟩,
   .regular ⟨.polynomial 32,[182, 180, 11],⟨areaIndex (2,6,8),true,(293937/1000000)⟩⟩, .regular ⟨.polynomial 33,[179, 176, 13],⟨areaIndex (3,4,7),true,(99259/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(99259/250000)⟩, ⟨areaIndex (2,6,8),true,(293937/1000000)⟩, ⟨areaIndex (2,4,8),true,(99259/250000)⟩,
   ⟨areaIndex (1,2,3),true,(182587/500000)⟩, ⟨areaIndex (0,3,9),true,(382231/1000000)⟩, ⟨areaIndex (0,2,8),true,(379643/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(175767/500000)⟩, ⟨areaIndex (0,2,4),true,(198483/500000)⟩, ⟨areaIndex (5,6,8),true,(35941/200000)⟩,
   ⟨areaIndex (3,5,6),true,(140133/500000)⟩, ⟨areaIndex (1,4,8),true,(401741/1000000)⟩, ⟨areaIndex (0,3,7),true,(151577/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 110] ⟨areaIndex (4,6,8),true,(102979/500000)⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 158] ⟨areaIndex (2,4,6),true,(34679/250000)⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(182587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[173, 185, 34, 23, 7, 192, 179],⟨areaIndex (3,7,9),true,(5523/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[172, 182, 31, 216, 34, 201, 26],⟨areaIndex (1,7,8),true,(60647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[172, 1, 210, 16, 229, 8, 205],⟨areaIndex (1,2,7),true,(125157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[172, 5, 212, 216, 27, 205, 24],⟨areaIndex (1,3,6),true,(226111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[172, 15, 213, 215, 37, 29, 2],⟨areaIndex (1,6,7),true,(71853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[172, 20, 205, 2, 36, 13, 220],⟨areaIndex (0,7,8),true,(77167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[168, 9, 196, 21, 233, 30, 231],⟨areaIndex (0,1,7),true,(52227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[169, 10, 197, 22, 195, 19, 185],⟨areaIndex (5,6,7),true,(113321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[170, 191, 13, 27, 235, 32, 233],⟨areaIndex (0,1,8),true,(134503/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(134503/1000000)⟩, ⟨areaIndex (5,6,7),true,(113321/1000000)⟩, ⟨areaIndex (0,1,7),true,(52227/500000)⟩,
   ⟨areaIndex (0,7,8),true,(77167/500000)⟩, ⟨areaIndex (1,6,7),true,(71853/500000)⟩, ⟨areaIndex (1,3,6),true,(226111/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125157/1000000)⟩, ⟨areaIndex (1,7,8),true,(60647/500000)⟩, ⟨areaIndex (3,7,9),true,(5523/40000)⟩,
   ⟨areaIndex (1,2,5),true,(182587/500000)⟩, ⟨areaIndex (2,4,6),true,(34679/250000)⟩, ⟨areaIndex (4,6,8),true,(102979/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[171, 192, 14, 28, 18, 225, 223],⟨areaIndex (0,5,8),true,(399493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[170, 27, 195, 200, 20, 18],⟨areaIndex (0,2,7),true,(26739/200000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 224, 12],⟨areaIndex (0,2,4),true,(1589/4000)⟩⟩, .regular ⟨.polynomial 50,[1, 6, 197],⟨areaIndex (0,2,8),true,(381029/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 213, 28],⟨areaIndex (1,2,3),true,(365247/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 12, 199],⟨areaIndex (1,2,8),true,(339451/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[214, 10, 7],⟨areaIndex (1,5,7),true,(350027/1000000)⟩⟩, .regular ⟨.polynomial 42,[243, 218, 241, 2, 182],⟨areaIndex (0,1,3),true,(11157/62500)⟩⟩,
   .regular ⟨.polynomial 2,[5, 202, 4, 207, 177],⟨areaIndex (0,2,7),true,(66991/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 38, 18, 214, 137],⟨areaIndex (1,2,4),true,(165263/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 202, 234, 221, 191],⟨areaIndex (1,3,8),true,(50111/500000)⟩⟩, .regular ⟨.polynomial 44,[216, 198, 21, 204, 152],⟨areaIndex (2,4,5),true,(126961/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(126961/1000000)⟩, ⟨areaIndex (1,3,8),true,(50111/500000)⟩, ⟨areaIndex (1,2,4),true,(165263/500000)⟩,
   ⟨areaIndex (0,2,7),true,(66991/500000)⟩, ⟨areaIndex (0,1,3),true,(11157/62500)⟩, ⟨areaIndex (1,5,7),true,(350027/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(339451/1000000)⟩, ⟨areaIndex (1,2,3),true,(365247/1000000)⟩, ⟨areaIndex (0,2,8),true,(381029/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(1589/4000)⟩, ⟨areaIndex (0,2,7),true,(26739/200000)⟩, ⟨areaIndex (0,5,8),true,(399493/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[26, 201, 206, 204, 179],⟨areaIndex (2,3,8),true,(64329/500000)⟩⟩, .regular ⟨.polynomial 45,[3, 231, 27, 245, 7, 235, 185],⟨areaIndex (0,2,6),true,(10361/62500)⟩⟩,
   .regular ⟨.polynomial 13,[213, 3, 208, 225, 28, 223, 190],⟨areaIndex (4,7,8),true,(26391/125000)⟩⟩, .regular ⟨.polynomial 14,[211, 4, 209, 20, 28, 224, 191],⟨areaIndex (6,7,8),true,(108063/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[242, 210, 208, 7, 240, 215, 194],⟨areaIndex (2,3,7),true,(36799/250000)⟩⟩, .regular ⟨.polynomial 17,[253, 29, 14, 226, 251, 0, 192],⟨areaIndex (0,3,7),true,(30389/200000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 204, 228, 32, 27, 210, 146],⟨areaIndex (1,4,8),true,(201129/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 206, 224, 227, 230, 216, 194],⟨areaIndex (3,5,6),true,(280297/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 228, 1, 217, 14, 207, 195],⟨areaIndex (5,6,8),true,(8997/50000)⟩⟩, .regular ⟨.polynomial 51,[7, 243, 31],⟨areaIndex (0,2,4),true,(99373/250000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 242, 219],⟨areaIndex (0,2,5),true,(10993/31250)⟩⟩, .regular ⟨.polynomial 47,[14, 26, 217],⟨areaIndex (0,2,8),true,(95329/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(95329/250000)⟩, ⟨areaIndex (0,2,5),true,(10993/31250)⟩, ⟨areaIndex (0,2,4),true,(99373/250000)⟩,
   ⟨areaIndex (5,6,8),true,(8997/50000)⟩, ⟨areaIndex (3,5,6),true,(280297/1000000)⟩, ⟨areaIndex (1,4,8),true,(201129/500000)⟩,
   ⟨areaIndex (0,3,7),true,(30389/200000)⟩, ⟨areaIndex (2,3,7),true,(36799/250000)⟩, ⟨areaIndex (6,7,8),true,(108063/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(26391/125000)⟩, ⟨areaIndex (0,2,6),true,(10361/62500)⟩, ⟨areaIndex (2,3,8),true,(64329/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[6, 241, 32],⟨areaIndex (0,3,9),true,(19151/50000)⟩⟩, .regular ⟨.polynomial 29,[31, 234, 8],⟨areaIndex (1,2,3),true,(365353/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[225, 220, 11],⟨areaIndex (2,4,8),true,(49641/125000)⟩⟩, .regular ⟨.polynomial 32,[223, 221, 11],⟨areaIndex (2,6,8),true,(294063/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 217, 13],⟨areaIndex (3,4,7),true,(49641/125000)⟩⟩, .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 151] ⟨areaIndex (4,6,8),true,(41201/200000)⟩,
   .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 199] ⟨areaIndex (2,4,6),true,(17347/125000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(365353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[214, 226, 35, 23, 7, 233, 220],⟨areaIndex (3,7,9),true,(69099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[213, 223, 32, 257, 35, 242, 26],⟨areaIndex (1,7,8),true,(121369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[213, 1, 251, 16, 270, 8, 246],⟨areaIndex (1,2,7),true,(62589/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[213, 5, 253, 257, 27, 246, 24],⟨areaIndex (1,3,6),true,(56533/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(56533/250000)⟩, ⟨areaIndex (1,2,7),true,(62589/500000)⟩, ⟨areaIndex (1,7,8),true,(121369/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(69099/500000)⟩, ⟨areaIndex (1,2,5),true,(365353/1000000)⟩, ⟨areaIndex (2,4,6),true,(17347/125000)⟩,
   ⟨areaIndex (4,6,8),true,(41201/200000)⟩, ⟨areaIndex (3,4,7),true,(49641/125000)⟩, ⟨areaIndex (2,6,8),true,(294063/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(49641/125000)⟩, ⟨areaIndex (1,2,3),true,(365353/1000000)⟩, ⟨areaIndex (0,3,9),true,(19151/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[213, 15, 254, 256, 38, 29, 2],⟨areaIndex (1,6,7),true,(28767/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[213, 20, 246, 2, 37, 13, 261],⟨areaIndex (0,7,8),true,(77337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[209, 9, 237, 21, 274, 30, 272],⟨areaIndex (0,1,7),true,(5223/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[210, 10, 238, 22, 236, 19, 226],⟨areaIndex (5,6,7),true,(4533/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[211, 232, 13, 27, 276, 32, 274],⟨areaIndex (0,1,8),true,(134531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[212, 233, 14, 28, 18, 266, 264],⟨areaIndex (0,5,8),true,(399583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[211, 27, 236, 241, 20, 18],⟨areaIndex (0,2,7),true,(134073/1000000)⟩⟩, .regular ⟨.polynomial 49,[29, 265, 12],⟨areaIndex (0,2,4),true,(24847/62500)⟩⟩,
   .regular ⟨.polynomial 50,[1, 6, 238],⟨areaIndex (0,2,8),true,(381747/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 254, 28],⟨areaIndex (1,2,3),true,(182687/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 12, 240],⟨areaIndex (1,2,8),true,(339547/1000000)⟩⟩, .regular ⟨.polynomial 41,[255, 10, 7],⟨areaIndex (1,5,7),true,(4377/12500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(4377/12500)⟩, ⟨areaIndex (1,2,8),true,(339547/1000000)⟩, ⟨areaIndex (1,2,3),true,(182687/500000)⟩,
   ⟨areaIndex (0,2,8),true,(381747/1000000)⟩, ⟨areaIndex (0,2,4),true,(24847/62500)⟩, ⟨areaIndex (0,2,7),true,(134073/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(399583/1000000)⟩, ⟨areaIndex (0,1,8),true,(134531/1000000)⟩, ⟨areaIndex (5,6,7),true,(4533/40000)⟩,
   ⟨areaIndex (0,1,7),true,(5223/50000)⟩, ⟨areaIndex (0,7,8),true,(77337/500000)⟩, ⟨areaIndex (1,6,7),true,(28767/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[284, 259, 282, 2, 223],⟨areaIndex (0,1,3),true,(35707/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 243, 4, 248, 218],⟨areaIndex (0,2,7),true,(67079/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 38, 18, 255, 178],⟨areaIndex (1,2,4),true,(165349/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 243, 275, 262, 232],⟨areaIndex (1,3,8),true,(4009/40000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 238, 275, 25, 230],⟨areaIndex (2,4,5),true,(12701/100000)⟩⟩, .regular ⟨.polynomial 48,[26, 242, 247, 245, 220],⟨areaIndex (2,3,8),true,(64341/500000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 272, 27, 286, 7, 276, 226],⟨areaIndex (0,2,6),true,(20729/125000)⟩⟩, .regular ⟨.polynomial 13,[254, 3, 249, 266, 28, 264, 231],⟨areaIndex (4,7,8),true,(42229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[252, 4, 250, 20, 28, 265, 232],⟨areaIndex (6,7,8),true,(108089/1000000)⟩⟩, .regular ⟨.polynomial 15,[283, 251, 249, 7, 281, 256, 235],⟨areaIndex (2,3,7),true,(18403/125000)⟩⟩,
   .regular ⟨.polynomial 17,[294, 29, 14, 267, 292, 0, 233],⟨areaIndex (0,3,7),true,(38003/250000)⟩⟩, .regular ⟨.polynomial 19,[13, 245, 269, 32, 27, 251, 187],⟨areaIndex (1,4,8),true,(80473/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(80473/200000)⟩, ⟨areaIndex (0,3,7),true,(38003/250000)⟩, ⟨areaIndex (2,3,7),true,(18403/125000)⟩,
   ⟨areaIndex (6,7,8),true,(108089/1000000)⟩, ⟨areaIndex (4,7,8),true,(42229/200000)⟩, ⟨areaIndex (0,2,6),true,(20729/125000)⟩,
   ⟨areaIndex (2,3,8),true,(64341/500000)⟩, ⟨areaIndex (2,4,5),true,(12701/100000)⟩, ⟨areaIndex (1,3,8),true,(4009/40000)⟩,
   ⟨areaIndex (1,2,4),true,(165349/500000)⟩, ⟨areaIndex (0,2,7),true,(67079/500000)⟩, ⟨areaIndex (0,1,3),true,(35707/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[14, 247, 265, 268, 271, 257, 235],⟨areaIndex (3,5,6),true,(280317/1000000)⟩⟩, .regular ⟨.polynomial 21,[34, 269, 1, 258, 14, 248, 236],⟨areaIndex (5,6,8),true,(179987/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 284, 31],⟨areaIndex (0,2,4),true,(49701/125000)⟩⟩, .regular ⟨.polynomial 24,[8, 283, 260],⟨areaIndex (0,2,5),true,(43979/125000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 26, 258],⟨areaIndex (0,2,8),true,(47729/125000)⟩⟩, .regular ⟨.polynomial 26,[6, 282, 32],⟨areaIndex (0,3,9),true,(38321/100000)⟩⟩,
   .regular ⟨.polynomial 29,[31, 275, 8],⟨areaIndex (1,2,3),true,(182701/500000)⟩⟩, .regular ⟨.polynomial 31,[266, 261, 11],⟨areaIndex (2,4,8),true,(79429/200000)⟩⟩,
   .regular ⟨.polynomial 32,[264, 262, 11],⟨areaIndex (2,6,8),true,(294089/1000000)⟩⟩, .regular ⟨.polynomial 33,[261, 258, 13],⟨areaIndex (3,4,7),true,(79429/200000)⟩⟩,
   .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 192] ⟨areaIndex (4,6,8),true,(103007/500000)⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 240] ⟨areaIndex (2,4,6),true,(34697/250000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(34697/250000)⟩, ⟨areaIndex (4,6,8),true,(103007/500000)⟩, ⟨areaIndex (3,4,7),true,(79429/200000)⟩,
   ⟨areaIndex (2,6,8),true,(294089/1000000)⟩, ⟨areaIndex (2,4,8),true,(79429/200000)⟩, ⟨areaIndex (1,2,3),true,(182701/500000)⟩,
   ⟨areaIndex (0,3,9),true,(38321/100000)⟩, ⟨areaIndex (0,2,8),true,(47729/125000)⟩, ⟨areaIndex (0,2,5),true,(43979/125000)⟩,
   ⟨areaIndex (0,2,4),true,(49701/125000)⟩, ⟨areaIndex (5,6,8),true,(179987/1000000)⟩, ⟨areaIndex (3,5,6),true,(280317/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(182701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[255, 267, 35, 23, 7, 274, 261],⟨areaIndex (3,7,9),true,(34557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[254, 264, 32, 298, 35, 283, 26],⟨areaIndex (1,7,8),true,(121383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[254, 1, 292, 16, 311, 8, 287],⟨areaIndex (1,2,7),true,(1956/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[254, 5, 294, 298, 27, 287, 24],⟨areaIndex (1,3,6),true,(113071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[254, 15, 295, 297, 38, 29, 2],⟨areaIndex (1,6,7),true,(143861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[254, 20, 287, 2, 37, 13, 302],⟨areaIndex (0,7,8),true,(77387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[250, 9, 278, 21, 315, 30, 313],⟨areaIndex (0,1,7),true,(104463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[251, 10, 279, 22, 277, 19, 267],⟨areaIndex (5,6,7),true,(113327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[252, 273, 13, 27, 317, 32, 315],⟨areaIndex (0,1,8),true,(8409/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[253, 274, 14, 28, 18, 307, 305],⟨areaIndex (0,5,8),true,(399601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[252, 27, 277, 282, 20, 18],⟨areaIndex (0,2,7),true,(67091/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(67091/500000)⟩, ⟨areaIndex (0,5,8),true,(399601/1000000)⟩, ⟨areaIndex (0,1,8),true,(8409/62500)⟩,
   ⟨areaIndex (5,6,7),true,(113327/1000000)⟩, ⟨areaIndex (0,1,7),true,(104463/1000000)⟩, ⟨areaIndex (0,7,8),true,(77387/500000)⟩,
   ⟨areaIndex (1,6,7),true,(143861/1000000)⟩, ⟨areaIndex (1,3,6),true,(113071/500000)⟩, ⟨areaIndex (1,2,7),true,(1956/15625)⟩,
   ⟨areaIndex (1,7,8),true,(121383/1000000)⟩, ⟨areaIndex (3,7,9),true,(34557/250000)⟩, ⟨areaIndex (1,2,5),true,(182701/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 49,[29, 306, 12],⟨areaIndex (0,2,4),true,(19881/50000)⟩⟩, .regular ⟨.polynomial 50,[1, 6, 279],⟨areaIndex (0,2,8),true,(95489/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 295, 28],⟨areaIndex (1,2,3),true,(11419/31250)⟩⟩, .regular ⟨.polynomial 40,[11, 12, 281],⟨areaIndex (1,2,8),true,(339567/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[296, 10, 7],⟨areaIndex (1,5,7),true,(87547/250000)⟩⟩, .regular ⟨.polynomial 42,[325, 300, 323, 2, 264],⟨areaIndex (0,1,3),true,(178541/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 284, 4, 289, 259],⟨areaIndex (0,2,7),true,(67103/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 38, 18, 296, 219],⟨areaIndex (1,2,4),true,(8269/25000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 278, 315, 24, 270],⟨areaIndex (2,4,5),true,(127023/1000000)⟩⟩, .regular ⟨.polynomial 48,[25, 282, 287, 285, 260],⟨areaIndex (2,3,8),true,(128687/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 312, 26, 326, 6, 316, 266],⟨areaIndex (0,2,6),true,(165847/1000000)⟩⟩, .regular ⟨.polynomial 13,[294, 43, 289, 306, 27, 304, 271],⟨areaIndex (4,7,8),true,(52787/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(52787/250000)⟩, ⟨areaIndex (0,2,6),true,(165847/1000000)⟩, ⟨areaIndex (2,3,8),true,(128687/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(127023/1000000)⟩, ⟨areaIndex (1,2,4),true,(8269/25000)⟩, ⟨areaIndex (0,2,7),true,(67103/500000)⟩,
   ⟨areaIndex (0,1,3),true,(178541/1000000)⟩, ⟨areaIndex (1,5,7),true,(87547/250000)⟩, ⟨areaIndex (1,2,8),true,(339567/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(11419/31250)⟩, ⟨areaIndex (0,2,8),true,(95489/250000)⟩, ⟨areaIndex (0,2,4),true,(19881/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[292, 44, 290, 19, 27, 305, 272],⟨areaIndex (6,7,8),true,(21619/200000)⟩⟩, .regular ⟨.polynomial 15,[323, 291, 289, 6, 321, 296, 275],⟨areaIndex (2,3,7),true,(4601/31250)⟩⟩,
   .regular ⟨.polynomial 17,[334, 28, 13, 307, 332, 0, 273],⟨areaIndex (0,3,7),true,(152027/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 285, 309, 31, 26, 291, 227],⟨areaIndex (1,4,8),true,(100597/250000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 308, 0, 297, 12, 287, 275],⟨areaIndex (5,6,8),true,(179997/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 323, 29],⟨areaIndex (0,2,4),true,(79527/200000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 322, 299],⟨areaIndex (0,2,5),true,(351847/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 24, 297],⟨areaIndex (0,2,8),true,(19099/50000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 321, 30],⟨areaIndex (0,3,9),true,(76651/200000)⟩⟩, .regular ⟨.polynomial 29,[29, 314, 7],⟨areaIndex (1,2,3),true,(45677/125000)⟩⟩,
   .regular ⟨.polynomial 31,[305, 300, 10],⟨areaIndex (2,4,8),true,(99287/250000)⟩⟩, .regular ⟨.polynomial 32,[303, 301, 10],⟨areaIndex (2,6,8),true,(58819/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(58819/200000)⟩, ⟨areaIndex (2,4,8),true,(99287/250000)⟩, ⟨areaIndex (1,2,3),true,(45677/125000)⟩,
   ⟨areaIndex (0,3,9),true,(76651/200000)⟩, ⟨areaIndex (0,2,8),true,(19099/50000)⟩, ⟨areaIndex (0,2,5),true,(351847/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(79527/200000)⟩, ⟨areaIndex (5,6,8),true,(179997/1000000)⟩, ⟨areaIndex (1,4,8),true,(100597/250000)⟩,
   ⟨areaIndex (0,3,7),true,(152027/1000000)⟩, ⟨areaIndex (2,3,7),true,(4601/31250)⟩, ⟨areaIndex (6,7,8),true,(21619/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[300, 297, 12],⟨areaIndex (3,4,7),true,(99287/250000)⟩⟩, .support 34 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 231] ⟨areaIndex (4,6,8),true,(3219/15625)⟩,
   .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [2, 279] ⟨areaIndex (2,4,6),true,(138791/1000000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(45677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,5, false⟩,[294, 306, 33, 21, 295, 289],⟨areaIndex (0,5,7),false,(52097/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[295, 307, 34, 22, 8, 314, 301],⟨areaIndex (3,7,9),true,(27647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[294, 304, 31, 338, 34, 323, 25],⟨areaIndex (1,7,8),true,(121387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[294, 1, 332, 16, 351, 9, 327],⟨areaIndex (1,2,7),true,(25037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[294, 6, 334, 338, 26, 327, 64],⟨areaIndex (1,3,6),true,(45229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[294, 16, 335, 337, 37, 28, 2],⟨areaIndex (1,6,7),true,(35967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[294, 20, 327, 2, 36, 14, 342],⟨areaIndex (0,7,8),true,(38701/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[290, 311, 12, 25, 355, 29, 353],⟨areaIndex (0,1,8),true,(134547/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(134547/1000000)⟩, ⟨areaIndex (0,7,8),true,(38701/250000)⟩, ⟨areaIndex (1,6,7),true,(35967/250000)⟩,
   ⟨areaIndex (1,3,6),true,(45229/200000)⟩, ⟨areaIndex (1,2,7),true,(25037/200000)⟩, ⟨areaIndex (1,7,8),true,(121387/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27647/200000)⟩, ⟨areaIndex (0,5,7),false,(52097/100000)⟩, ⟨areaIndex (1,2,5),true,(45677/125000)⟩,
   ⟨areaIndex (2,4,6),true,(138791/1000000)⟩, ⟨areaIndex (4,6,8),true,(3219/15625)⟩, ⟨areaIndex (3,4,7),true,(99287/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[291, 312, 13, 26, 17, 345, 343],⟨areaIndex (0,5,8),true,(79921/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[290, 25, 315, 320, 19, 17],⟨areaIndex (0,2,7),true,(33553/250000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 344, 11],⟨areaIndex (0,2,4),true,(198819/500000)⟩⟩, .regular ⟨.polynomial 50,[1, 4, 317],⟨areaIndex (0,2,8),true,(5969/15625)⟩⟩,
   .regular ⟨.polynomial 53,[346, 342, 14],⟨areaIndex (0,4,8),true,(24501/62500)⟩⟩, .regular ⟨.polynomial 38,[9, 334, 27],⟨areaIndex (1,2,3),true,(365417/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 11, 320],⟨areaIndex (1,2,8),true,(84893/250000)⟩⟩, .regular ⟨.polynomial 41,[335, 9, 46],⟨areaIndex (1,5,7),true,(70039/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 322, 4, 327, 297],⟨areaIndex (0,2,7),true,(134219/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 36, 17, 334, 257],⟨areaIndex (1,2,4),true,(330777/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 316, 353, 23, 308],⟨areaIndex (2,4,5),true,(127027/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 349, 24, 363, 4, 353, 303],⟨areaIndex (0,2,6),true,(165851/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(165851/1000000)⟩, ⟨areaIndex (2,4,5),true,(127027/1000000)⟩, ⟨areaIndex (1,2,4),true,(330777/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(134219/1000000)⟩, ⟨areaIndex (1,5,7),true,(70039/200000)⟩, ⟨areaIndex (1,2,8),true,(84893/250000)⟩,
   ⟨areaIndex (1,2,3),true,(365417/1000000)⟩, ⟨areaIndex (0,4,8),true,(24501/62500)⟩, ⟨areaIndex (0,2,8),true,(5969/15625)⟩,
   ⟨areaIndex (0,2,4),true,(198819/500000)⟩, ⟨areaIndex (0,2,7),true,(33553/250000)⟩, ⟨areaIndex (0,5,8),true,(79921/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[328, 80, 326, 15, 24, 341, 308],⟨areaIndex (6,7,8),true,(108097/1000000)⟩⟩, .regular ⟨.polynomial 15,[359, 327, 325, 4, 357, 332, 311],⟨areaIndex (2,3,7),true,(73617/500000)⟩⟩,
   .regular ⟨.polynomial 17,[370, 25, 11, 343, 368, 0, 309],⟨areaIndex (0,3,7),true,(15203/100000)⟩⟩, .regular ⟨.polynomial 19,[9, 321, 345, 28, 23, 327, 263],⟨areaIndex (1,4,8),true,(402393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 323, 341, 344, 347, 333, 311],⟨areaIndex (3,5,6),true,(70081/250000)⟩⟩, .regular ⟨.polynomial 21,[30, 345, 1, 334, 10, 324, 312],⟨areaIndex (5,6,8),true,(179999/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 360, 27],⟨areaIndex (0,2,4),true,(198821/500000)⟩⟩, .regular ⟨.polynomial 47,[10, 20, 333],⟨areaIndex (0,2,8),true,(382023/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 357, 26],⟨areaIndex (0,3,9),true,(76653/200000)⟩⟩, .regular ⟨.polynomial 29,[25, 350, 7],⟨areaIndex (1,2,3),true,(365419/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[338, 336, 9],⟨areaIndex (2,6,8),true,(294097/1000000)⟩⟩, .support 35 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [0, 312] ⟨areaIndex (2,4,6),true,(17349/125000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(17349/125000)⟩, ⟨areaIndex (2,6,8),true,(294097/1000000)⟩, ⟨areaIndex (1,2,3),true,(365419/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76653/200000)⟩, ⟨areaIndex (0,2,8),true,(382023/1000000)⟩, ⟨areaIndex (0,2,4),true,(198821/500000)⟩,
   ⟨areaIndex (5,6,8),true,(179999/1000000)⟩, ⟨areaIndex (3,5,6),true,(70081/250000)⟩, ⟨areaIndex (1,4,8),true,(402393/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15203/100000)⟩, ⟨areaIndex (2,3,7),true,(73617/500000)⟩, ⟨areaIndex (6,7,8),true,(108097/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[2],⟨areaIndex (1,2,5),true,(365419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[327, 339, 26, 16, 4, 346, 333],⟨areaIndex (3,7,9),true,(138237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[325, 0, 363, 11, 382, 4, 358],⟨areaIndex (1,2,7),true,(62593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[324, 9, 365, 367, 67, 19, 32],⟨areaIndex (1,6,7),true,(143869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[324, 14, 357, 1, 28, 8, 372],⟨areaIndex (0,7,8),true,(38703/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[320, 40, 348, 15, 346, 12, 336],⟨areaIndex (5,6,7),true,(7083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[319, 54, 344, 349, 11, 10],⟨areaIndex (0,2,7),true,(134221/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 373, 7],⟨areaIndex (0,2,4),true,(397643/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 3, 346],⟨areaIndex (0,2,8),true,(382033/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 370, 7],⟨areaIndex (0,3,9),true,(383267/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 363, 20],⟨areaIndex (1,2,3),true,(18271/50000)⟩⟩, .regular ⟨.polynomial 40,[8, 40, 349],⟨areaIndex (1,2,8),true,(339573/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(339573/1000000)⟩, ⟨areaIndex (1,2,3),true,(18271/50000)⟩, ⟨areaIndex (0,3,9),true,(383267/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(382033/1000000)⟩, ⟨areaIndex (0,2,4),true,(397643/1000000)⟩, ⟨areaIndex (0,2,7),true,(134221/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(7083/62500)⟩, ⟨areaIndex (0,7,8),true,(38703/250000)⟩, ⟨areaIndex (1,6,7),true,(143869/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62593/500000)⟩, ⟨areaIndex (3,7,9),true,(138237/1000000)⟩, ⟨areaIndex (1,2,5),true,(365419/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[364, 8, 6],⟨areaIndex (1,5,7),true,(350197/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 351, 4, 356, 326],⟨areaIndex (0,2,7),true,(134223/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 27, 13, 363, 286],⟨areaIndex (1,2,4),true,(330781/1000000)⟩⟩, .regular ⟨.polynomial 55,[345, 5, 344, 384, 318, 383, 340],⟨areaIndex (5,8,9),true,(135003/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 378, 53, 392, 4, 382, 332],⟨areaIndex (0,2,6),true,(41463/250000)⟩⟩, .regular ⟨.polynomial 15,[387, 355, 353, 3, 385, 360, 339],⟨areaIndex (2,3,7),true,(29447/200000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 384, 18],⟨areaIndex (0,2,4),true,(99411/250000)⟩⟩, .regular ⟨.polynomial 29,[16, 372, 1],⟨areaIndex (1,2,3),true,(365421/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[354, 352, 4],⟨areaIndex (3,5,9),true,(321003/1000000)⟩⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (1,2,5),true,(365421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[346, 356, 45, 390, 86, 375, 9],⟨areaIndex (1,7,8),true,(30347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[343, 5, 376, 20, 399, 6, 333],⟨areaIndex (0,6,7),true,(5669/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(5669/50000)⟩, ⟨areaIndex (1,7,8),true,(30347/250000)⟩, ⟨areaIndex (1,2,5),true,(365421/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(321003/1000000)⟩, ⟨areaIndex (1,2,3),true,(365421/1000000)⟩, ⟨areaIndex (0,2,4),true,(99411/250000)⟩,
   ⟨areaIndex (2,3,7),true,(29447/200000)⟩, ⟨areaIndex (0,2,6),true,(41463/250000)⟩, ⟨areaIndex (5,8,9),true,(135003/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(330781/1000000)⟩, ⟨areaIndex (0,2,7),true,(134223/1000000)⟩, ⟨areaIndex (1,5,7),true,(350197/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[55, 0, 18],⟨areaIndex (0,5,6),false,(147131/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 2, 363],⟨areaIndex (1,2,8),true,(169787/500000)⟩⟩,
   .regular ⟨.polynomial 17,[406, 61, 7, 379, 404, 8, 345],⟨areaIndex (0,3,7),true,(4751/31250)⟩⟩, .regular ⟨.polynomial 19,[7, 357, 381, 64, 5, 363, 299],⟨areaIndex (1,4,8),true,(201197/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 389, 26],⟨areaIndex (0,3,9),true,(383269/1000000)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (2,6,8), areaIndex (1,2,6), (1023/1000)⟩ [3, 295] ⟨areaIndex (1,2,6),true,(3523/20000)⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[61, 24, 6, 394, 1, 9, 28],⟨areaIndex (3,6,9),true,(46263/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(46263/200000)⟩, ⟨areaIndex (1,2,6),true,(3523/20000)⟩, ⟨areaIndex (0,3,9),true,(383269/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(201197/500000)⟩, ⟨areaIndex (0,3,7),true,(4751/31250)⟩, ⟨areaIndex (1,2,8),true,(169787/500000)⟩,
   ⟨areaIndex (0,5,6),false,(147131/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(41463/250000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(4751/31250)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(24501/62500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(147131/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,6,7),true,(5669/50000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(365421/1000000)⟩, ⟨areaIndex (1,2,4),false,(1177089/2000000)⟩, ⟨areaIndex (1,2,6),true,(3523/20000)⟩,
   ⟨areaIndex (1,2,7),true,(62593/500000)⟩, ⟨areaIndex (1,2,8),true,(169787/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(201197/500000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(30347/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(29447/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(99287/250000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(294097/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(286191/1000000)⟩, ⟨areaIndex (3,4,7),true,(99287/250000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(46263/200000)⟩, ⟨areaIndex (4,6,8),true,(3219/15625)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhlStage0
