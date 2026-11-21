module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127891/1000000),(252571/500000)), ((114499/1000000),(138889/500000)), ((275559/500000),(168333/200000)), ((821881/1000000),(907/1000)), ((114499/1000000),(138889/500000)), ((821881/1000000),(939739/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((604343/1000000),(418691/500000)), ((879/2500),(562651/1000000)), ((89519/250000),(7557/12500)), ((181421/500000),(81891/125000)), ((196939/250000),(1)), ((127893/1000000),(213/1000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(95692973161/250000000000)⟩, ⟨areaIndex (4,5,9),false,(46361699833/125000000000)⟩, ⟨areaIndex (3,5,9),false,(196513914079/250000000000)⟩,
   ⟨areaIndex (3,4,5),false,(178119/1000000)⟩, ⟨areaIndex (2,7,9),false,(245756801257/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(460847973899/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(844895433/1000000000)⟩, ⟨areaIndex (1,4,9),false,(885501/1000000)⟩, ⟨areaIndex (1,3,5),false,(935990417239/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(341673124837/500000000000)⟩, ⟨areaIndex (1,2,3),false,(329769781/500000000)⟩, ⟨areaIndex (0,3,9),false,(779107/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(86034321311/250000000000)⟩, ⟨areaIndex (0,2,3),false,(84337181357/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(25923/100000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(140810097559/1000000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(821881/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(113666772593/250000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(821881/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(11232647627/50000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(62378261921/250000000000)⟩,
   ⟨areaIndex (0,5,8),true,(28354158541/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(316739/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(95807672119/250000000000)⟩, ⟨areaIndex (0,2,5),true,(87280282101/500000000000)⟩, ⟨areaIndex (0,2,4),true,(165281702551/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (95692973161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (46361699833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (196513914079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (178119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (245756801257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (460847973899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (844895433/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (885501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (935990417239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (341673124837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (329769781/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (86034321311/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (84337181357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (25923/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (140810097559/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (821881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (113666772593/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (821881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11232647627/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (62378261921/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (28354158541/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (316739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (95807672119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (87280282101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (165281702551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,7) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 4 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 2 3 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 8 3 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 5 0 2 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 5 0 3 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 7 0 2 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 7 2 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 0 2 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 9 1 2 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 2 3 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 2 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,4,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (5,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((872107/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((872107/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 2 3 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 8 2 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 8 2 3 4 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 3 0 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 8 0 2 3 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 8 0 3 7 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 9 2 3 4 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 8 9 0 2 3 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,2,3,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,5,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 16],⟨areaIndex (3,7,8),false,(93103/500000)⟩⟩, .regular ⟨.polynomial 1,[14, 47, 33],⟨areaIndex (0,2,7),false,(117843/250000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 42, 18],⟨areaIndex (0,5,7),true,(37427/125000)⟩⟩, .regular ⟨.polynomial 3,[8, 35, 27],⟨areaIndex (2,5,7),false,(284733/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 25, 19],⟨areaIndex (3,5,7),false,(51757/125000)⟩⟩, .regular ⟨.polynomial 5,[6, 22, 19],⟨areaIndex (4,5,8),false,(92447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 36, 57, 44, 16],⟨areaIndex (0,2,9),true,(27743/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 37, 45, 40, 17],⟨areaIndex (2,5,9),true,(147569/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 36, 39, 37, 14],⟨areaIndex (2,5,8),true,(34241/250000)⟩⟩, .regular ⟨.polynomial 9,[57, 41, 55, 43, 22],⟨areaIndex (3,4,7),true,(54369/200000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 42, 56, 43, 23],⟨areaIndex (3,5,7),true,(306817/1000000)⟩⟩, .regular ⟨.polynomial 11,[57, 41, 55, 43, 24],⟨areaIndex (3,7,9),true,(53647/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(53647/500000)⟩, ⟨areaIndex (3,5,7),true,(306817/1000000)⟩, ⟨areaIndex (3,4,7),true,(54369/200000)⟩,
   ⟨areaIndex (2,5,8),true,(34241/250000)⟩, ⟨areaIndex (2,5,9),true,(147569/1000000)⟩, ⟨areaIndex (0,2,9),true,(27743/250000)⟩,
   ⟨areaIndex (4,5,8),false,(92447/500000)⟩, ⟨areaIndex (3,5,7),false,(51757/125000)⟩, ⟨areaIndex (2,5,7),false,(284733/500000)⟩,
   ⟨areaIndex (0,5,7),true,(37427/125000)⟩, ⟨areaIndex (0,2,7),false,(117843/250000)⟩, ⟨areaIndex (3,7,8),false,(93103/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 44, 48, 45, 7],⟨areaIndex (1,2,3),true,(923/2500)⟩⟩, .regular ⟨.polynomial 13,[46, 28, 5, 2, 15],⟨areaIndex (2,5,7),true,(69863/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 28, 37, 30, 14],⟨areaIndex (3,5,8),true,(243163/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 31, 55, 0, 14],⟨areaIndex (0,5,8),true,(33579/200000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 30, 7, 33, 10],⟨areaIndex (2,8,9),true,(115669/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 31, 34, 33, 11],⟨areaIndex (7,8,9),true,(23389/250000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 33, 59, 6, 20],⟨areaIndex (0,7,9),true,(280383/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 39, 54, 46, 26],⟨areaIndex (2,5,9),true,(43139/250000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 68, 37, 67, 40, 65, 31],⟨areaIndex (4,5,8),true,(116857/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 61, 7, 66, 53, 5, 16],⟨areaIndex (0,2,8),true,(300769/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 67, 10, 6, 45, 62, 17],⟨areaIndex (0,8,9),true,(262049/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 43, 53, 66, 35, 26, 34],⟨areaIndex (2,4,5),true,(180947/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(180947/1000000)⟩, ⟨areaIndex (0,8,9),true,(262049/1000000)⟩, ⟨areaIndex (0,2,8),true,(300769/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(116857/1000000)⟩, ⟨areaIndex (2,5,9),true,(43139/250000)⟩, ⟨areaIndex (0,7,9),true,(280383/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(23389/250000)⟩, ⟨areaIndex (2,8,9),true,(115669/1000000)⟩, ⟨areaIndex (0,5,8),true,(33579/200000)⟩,
   ⟨areaIndex (3,5,8),true,(243163/1000000)⟩, ⟨areaIndex (2,5,7),true,(69863/200000)⟩, ⟨areaIndex (1,2,3),true,(923/2500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 44, 12, 67, 5, 49, 35],⟨areaIndex (4,5,7),true,(73093/500000)⟩⟩, .regular ⟨.polynomial 25,[75, 41, 53, 22, 3, 0, 21],⟨areaIndex (0,4,8),true,(45023/250000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 42, 54, 15, 57, 1, 22],⟨areaIndex (3,4,8),true,(47013/200000)⟩⟩, .regular ⟨.polynomial 27,[78, 42, 59, 68, 73, 7, 29],⟨areaIndex (0,2,7),true,(84273/250000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 43, 60, 63, 64, 8, 30],⟨areaIndex (1,2,7),true,(821/4000)⟩⟩, .regular ⟨.polynomial 29,[80, 11, 59, 69, 22, 51, 40],⟨areaIndex (2,7,8),true,(107683/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 46, 55, 0, 6, 52, 35],⟨areaIndex (4,7,8),true,(24787/250000)⟩⟩, .regular ⟨.polynomial 31,[77, 42, 19],⟨areaIndex (0,7,9),false,(392813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 9, 49],⟨areaIndex (0,4,9),true,(535141/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 73, 49],⟨areaIndex (0,5,7),true,(70779/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 15, 34],⟨areaIndex (0,5,9),true,(125753/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 71, 67],⟨areaIndex (1,2,3),true,(313/800)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(313/800)⟩, ⟨areaIndex (0,5,9),true,(125753/500000)⟩, ⟨areaIndex (0,5,7),true,(70779/200000)⟩,
   ⟨areaIndex (0,4,9),true,(535141/1000000)⟩, ⟨areaIndex (0,7,9),false,(392813/1000000)⟩, ⟨areaIndex (4,7,8),true,(24787/250000)⟩,
   ⟨areaIndex (2,7,8),true,(107683/1000000)⟩, ⟨areaIndex (1,2,7),true,(821/4000)⟩, ⟨areaIndex (0,2,7),true,(84273/250000)⟩,
   ⟨areaIndex (3,4,8),true,(47013/200000)⟩, ⟨areaIndex (0,4,8),true,(45023/250000)⟩, ⟨areaIndex (4,5,7),true,(73093/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[41, 68, 25],⟨areaIndex (2,5,7),false,(521879/1000000)⟩⟩, .regular ⟨.polynomial 37,[69, 7, 59],⟨areaIndex (2,3,8),true,(293683/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[66, 8, 7],⟨areaIndex (2,4,7),true,(299831/1000000)⟩⟩, .regular ⟨.polynomial 39,[67, 22, 56],⟨areaIndex (2,4,9),true,(301669/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 44, 55],⟨areaIndex (2,5,9),false,(122159/250000)⟩⟩, .regular ⟨.polynomial 41,[31, 29, 59],⟨areaIndex (3,4,9),true,(472139/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[64, 30, 24],⟨areaIndex (3,8,9),true,(5877/20000)⟩⟩, .regular ⟨.polynomial 43,[22, 60, 57],⟨areaIndex (4,5,9),true,(302857/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[60, 58, 26],⟨areaIndex (5,7,9),true,(69889/250000)⟩⟩, .regular ⟨.polynomial 45,[1],⟨areaIndex (3,4,9),false,(2277/4000)⟩⟩,
   .regular ⟨.polynomial 46,[71],⟨areaIndex (3,5,9),false,(779107/1000000)⟩⟩, .regular ⟨.polynomial 46,[70],⟨areaIndex (3,4,5),false,(178107/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(178107/1000000)⟩, ⟨areaIndex (3,5,9),false,(779107/1000000)⟩, ⟨areaIndex (3,4,9),false,(2277/4000)⟩,
   ⟨areaIndex (5,7,9),true,(69889/250000)⟩, ⟨areaIndex (4,5,9),true,(302857/1000000)⟩, ⟨areaIndex (3,8,9),true,(5877/20000)⟩,
   ⟨areaIndex (3,4,9),true,(472139/1000000)⟩, ⟨areaIndex (2,5,9),false,(122159/250000)⟩, ⟨areaIndex (2,4,9),true,(301669/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(299831/1000000)⟩, ⟨areaIndex (2,3,8),true,(293683/1000000)⟩, ⟨areaIndex (2,5,7),false,(521879/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [8, 49] ⟨areaIndex (2,5,9),true,(192297/1000000)⟩, .regular ⟨.polynomial 48,[13],⟨areaIndex (1,2,5),true,(313/800)⟩⟩,
   .regular ⟨.polynomial 49,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[85],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 50,[28],⟨areaIndex (2,3,4),false,(819053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[66, 85, 99, 25, 105, 62, 61],⟨areaIndex (1,5,7),false,(11546/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[67, 86, 100, 26, 103, 3],⟨areaIndex (2,5,7),false,(243843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,9, true⟩,[68, 87, 101, 27, 22, 15, 9],⟨areaIndex (4,7,9),false,(79677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[67, 44, 37, 102, 99, 81, 12],⟨areaIndex (4,5,7),true,(3363/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[68, 14, 34, 102, 100, 82, 13],⟨areaIndex (4,5,8),true,(2361/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 48, 19, 90, 6, 10],⟨areaIndex (4,5,7),false,(112219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[6, 32, 87, 21, 92, 35],⟨areaIndex (2,5,8),true,(79101/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(79101/500000)⟩, ⟨areaIndex (4,5,7),false,(112219/500000)⟩, ⟨areaIndex (4,5,8),true,(2361/20000)⟩,
   ⟨areaIndex (4,5,7),true,(3363/20000)⟩, ⟨areaIndex (4,7,9),false,(79677/500000)⟩, ⟨areaIndex (2,5,7),false,(243843/500000)⟩,
   ⟨areaIndex (1,5,7),false,(11546/15625)⟩, ⟨areaIndex (2,3,4),false,(819053/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(313/800)⟩, ⟨areaIndex (2,5,9),true,(192297/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[7, 33, 88, 22, 8, 12],⟨areaIndex (4,5,8),false,(90879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 77, 31, 1, 95, 86, 51],⟨areaIndex (3,4,8),true,(33203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[16, 80, 50, 52, 15, 63],⟨areaIndex (5,7,9),false,(41263/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[16, 18, 51, 52, 110, 74],⟨areaIndex (0,3,7),false,(174319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,9, false⟩,[17, 19, 52, 53, 108, 29],⟨areaIndex (0,7,9),true,(141827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[18, 20, 53, 54, 14, 95],⟨areaIndex (2,3,7),false,(46937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[19, 21, 54, 55, 99, 17],⟨areaIndex (2,5,7),true,(370631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[20, 22, 55, 56, 19, 21],⟨areaIndex (3,4,7),false,(311129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[21, 23, 56, 57, 21],⟨areaIndex (3,5,7),false,(392257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[22, 24, 57, 58, 22],⟨areaIndex (3,7,9),false,(96367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[71, 84, 87, 12, 22, 24],⟨areaIndex (3,4,8),false,(82109/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,5, true⟩,[72, 85, 88, 13, 96, 24],⟨areaIndex (3,5,8),false,(365073/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(365073/1000000)⟩, ⟨areaIndex (3,4,8),false,(82109/250000)⟩, ⟨areaIndex (3,7,9),false,(96367/500000)⟩,
   ⟨areaIndex (3,5,7),false,(392257/1000000)⟩, ⟨areaIndex (3,4,7),false,(311129/1000000)⟩, ⟨areaIndex (2,5,7),true,(370631/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(46937/250000)⟩, ⟨areaIndex (0,7,9),true,(141827/500000)⟩, ⟨areaIndex (0,3,7),false,(174319/500000)⟩,
   ⟨areaIndex (5,7,9),false,(41263/125000)⟩, ⟨areaIndex (3,4,8),true,(33203/125000)⟩, ⟨areaIndex (4,5,8),false,(90879/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 54, 86, 88, 38, 37],⟨areaIndex (0,5,8),true,(170559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[10, 55, 87, 89, 22, 7, 103],⟨areaIndex (2,3,8),false,(422637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[11, 56, 88, 90, 63, 97],⟨areaIndex (3,5,8),true,(281959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[12, 57, 89, 91, 6, 63],⟨areaIndex (3,7,8),false,(141009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 58, 90, 92, 19, 32],⟨areaIndex (4,5,8),true,(16587/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,7, false⟩,[14, 59, 91, 93, 18, 21],⟨areaIndex (4,7,8),false,(17859/125000)⟩⟩,
   .regular ⟨.polynomial 51,[100, 47],⟨areaIndex (2,3,4),true,(349499/500000)⟩⟩, .regular ⟨.polynomial 52,[15, 119, 101],⟨areaIndex (0,3,8),false,(81319/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 120, 96],⟨areaIndex (0,5,7),true,(356559/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 98, 95],⟨areaIndex (4,5,9),true,(39837/125000)⟩⟩,
   .regular ⟨.polynomial 9,[130, 114, 128, 3, 14],⟨areaIndex (0,2,3),true,(741367/1000000)⟩⟩, .regular ⟨.polynomial 9,[131, 115, 129, 4, 96],⟨areaIndex (3,4,7),true,(136749/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(136749/500000)⟩, ⟨areaIndex (0,2,3),true,(741367/1000000)⟩, ⟨areaIndex (4,5,9),true,(39837/125000)⟩,
   ⟨areaIndex (0,5,7),true,(356559/1000000)⟩, ⟨areaIndex (0,3,8),false,(81319/500000)⟩, ⟨areaIndex (2,3,4),true,(349499/500000)⟩,
   ⟨areaIndex (4,7,8),false,(17859/125000)⟩, ⟨areaIndex (4,5,8),true,(16587/125000)⟩, ⟨areaIndex (3,7,8),false,(141009/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(281959/1000000)⟩, ⟨areaIndex (2,3,8),false,(422637/1000000)⟩, ⟨areaIndex (0,5,8),true,(170559/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[33, 16, 116, 109, 5],⟨areaIndex (3,5,7),false,(391339/1000000)⟩⟩, .regular ⟨.polynomial 54,[110, 103, 1, 3, 39],⟨areaIndex (4,5,7),true,(21039/125000)⟩⟩,
   .regular ⟨.polynomial 55,[138, 19, 5, 36, 32],⟨areaIndex (0,2,5),true,(235433/1000000)⟩⟩, .regular ⟨.polynomial 56,[120, 5, 46, 39, 40],⟨areaIndex (2,4,5),true,(28061/125000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 102, 6, 104, 25],⟨areaIndex (4,5,8),true,(34301/250000)⟩⟩, .regular ⟨.polynomial 58,[135, 115, 24, 121, 87],⟨areaIndex (3,7,9),true,(111009/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[136, 106, 130, 79, 14],⟨areaIndex (0,5,7),true,(77273/200000)⟩⟩, .regular ⟨.polynomial 60,[137, 46, 0, 1, 59],⟨areaIndex (3,5,7),true,(9617/31250)⟩⟩,
   .regular ⟨.polynomial 61,[124, 47, 118, 0, 37],⟨areaIndex (3,7,9),true,(27999/250000)⟩⟩, .regular ⟨.polynomial 61,[38, 23, 125, 48, 1],⟨areaIndex (2,7,9),false,(220947/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 110, 116, 8, 9],⟨areaIndex (4,7,8),true,(52497/500000)⟩⟩, .regular ⟨.polynomial 63,[140, 0, 135, 33, 19],⟨areaIndex (0,4,8),true,(122217/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(122217/500000)⟩, ⟨areaIndex (4,7,8),true,(52497/500000)⟩, ⟨areaIndex (2,7,9),false,(220947/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27999/250000)⟩, ⟨areaIndex (3,5,7),true,(9617/31250)⟩, ⟨areaIndex (0,5,7),true,(77273/200000)⟩,
   ⟨areaIndex (3,7,9),true,(111009/1000000)⟩, ⟨areaIndex (4,5,8),true,(34301/250000)⟩, ⟨areaIndex (2,4,5),true,(28061/125000)⟩,
   ⟨areaIndex (0,2,5),true,(235433/1000000)⟩, ⟨areaIndex (4,5,7),true,(21039/125000)⟩, ⟨areaIndex (3,5,7),false,(391339/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[0, 112, 136, 7, 18],⟨areaIndex (0,5,8),true,(12421/50000)⟩⟩, .regular ⟨.polynomial 65,[59, 8, 125, 22, 26],⟨areaIndex (2,5,8),true,(8101/40000)⟩⟩,
   .regular ⟨.polynomial 66,[60, 115, 126, 55, 27],⟨areaIndex (2,8,9),true,(33273/200000)⟩⟩, .regular ⟨.polynomial 67,[61, 115, 1, 121, 27],⟨areaIndex (2,7,8),true,(25281/200000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 114, 117, 116, 39],⟨areaIndex (7,8,9),true,(101307/1000000)⟩⟩, .regular ⟨.polynomial 68,[19, 18, 59, 14, 53, 113, 54],⟨areaIndex (0,2,4),true,(367259/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 5, 127, 80, 14, 147, 51],⟨areaIndex (0,4,8),true,(245307/1000000)⟩⟩, .regular ⟨.polynomial 70,[24, 143, 64, 148, 135, 0, 35],⟨areaIndex (0,2,8),true,(185943/500000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 149, 11, 7, 127, 144, 19],⟨areaIndex (0,8,9),true,(60491/200000)⟩⟩, .regular ⟨.polynomial 71,[121, 22, 145, 138, 8, 137, 31],⟨areaIndex (0,5,7),true,(99663/250000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 24, 136, 149, 118, 58, 117],⟨areaIndex (2,4,5),true,(29461/125000)⟩⟩, .regular ⟨.polynomial 25,[5, 123, 135, 1, 3, 21, 52],⟨areaIndex (0,4,8),true,(274403/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(274403/1000000)⟩, ⟨areaIndex (2,4,5),true,(29461/125000)⟩, ⟨areaIndex (0,5,7),true,(99663/250000)⟩,
   ⟨areaIndex (0,8,9),true,(60491/200000)⟩, ⟨areaIndex (0,2,8),true,(185943/500000)⟩, ⟨areaIndex (0,4,8),true,(245307/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(367259/1000000)⟩, ⟨areaIndex (7,8,9),true,(101307/1000000)⟩, ⟨areaIndex (2,7,8),true,(25281/200000)⟩,
   ⟨areaIndex (2,8,9),true,(33273/200000)⟩, ⟨areaIndex (2,5,8),true,(8101/40000)⟩, ⟨areaIndex (0,5,8),true,(12421/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[29, 124, 136, 16, 70, 22, 53],⟨areaIndex (3,4,8),true,(293339/1000000)⟩⟩, .regular ⟨.polynomial 72,[26, 125, 141, 12, 155, 11, 37],⟨areaIndex (0,2,7),true,(406917/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 126, 142, 13, 156, 12, 108],⟨areaIndex (3,5,8),true,(315153/1000000)⟩⟩, .regular ⟨.polynomial 73,[157, 125, 18, 14, 155, 127, 39],⟨areaIndex (0,7,9),true,(12963/40000)⟩⟩,
   .regular ⟨.polynomial 74,[33, 67, 64, 18, 60, 42, 61],⟨areaIndex (4,7,9),true,(53517/500000)⟩⟩, .regular ⟨.polynomial 75,[30, 12, 145, 8, 159, 14, 111],⟨areaIndex (3,8,9),true,(317477/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[127, 10, 159],⟨areaIndex (2,3,8),false,(189243/500000)⟩⟩, .regular ⟨.polynomial 77,[35, 7, 6],⟨areaIndex (0,3,4),true,(25319/62500)⟩⟩,
   .regular ⟨.polynomial 31,[162, 4, 23],⟨areaIndex (0,3,9),true,(715071/1000000)⟩⟩, .regular ⟨.polynomial 37,[149, 17, 139],⟨areaIndex (2,3,8),true,(62481/200000)⟩⟩,
   .regular ⟨.polynomial 78,[3, 19, 4],⟨areaIndex (2,3,9),true,(26339/250000)⟩⟩, .regular ⟨.polynomial 79,[8, 5, 133],⟨areaIndex (3,5,9),true,(72563/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(72563/100000)⟩, ⟨areaIndex (2,3,9),true,(26339/250000)⟩, ⟨areaIndex (2,3,8),true,(62481/200000)⟩,
   ⟨areaIndex (0,3,9),true,(715071/1000000)⟩, ⟨areaIndex (0,3,4),true,(25319/62500)⟩, ⟨areaIndex (2,3,8),false,(189243/500000)⟩,
   ⟨areaIndex (3,8,9),true,(317477/1000000)⟩, ⟨areaIndex (4,7,9),true,(53517/500000)⟩, ⟨areaIndex (0,7,9),true,(12963/40000)⟩,
   ⟨areaIndex (3,5,8),true,(315153/1000000)⟩, ⟨areaIndex (0,2,7),true,(406917/1000000)⟩, ⟨areaIndex (3,4,8),true,(293339/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[31, 137, 134],⟨areaIndex (4,5,9),true,(80801/250000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (3,4,9),false,(548903/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2],⟨areaIndex (3,4,5),false,(146477/1000000)⟩⟩, .regular ⟨.polynomial 50,[44],⟨areaIndex (2,4,5),false,(150501/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17],⟨areaIndex (2,3,4),false,(95539/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[138, 157, 171, 15, 9, 46],⟨areaIndex (3,4,7),true,(27591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[139, 158, 172, 16, 9, 7],⟨areaIndex (3,7,9),true,(22741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[2, 18, 155, 9, 3, 4],⟨areaIndex (4,5,8),false,(159169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, true⟩,[6, 15, 1, 2, 56, 0, 142],⟨areaIndex (5,7,8),false,(92167/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(92167/1000000)⟩, ⟨areaIndex (4,5,8),false,(159169/1000000)⟩, ⟨areaIndex (3,7,9),true,(22741/200000)⟩,
   ⟨areaIndex (3,4,7),true,(27591/100000)⟩, ⟨areaIndex (2,3,4),false,(95539/125000)⟩, ⟨areaIndex (2,4,5),false,(150501/500000)⟩,
   ⟨areaIndex (3,4,5),false,(146477/1000000)⟩, ⟨areaIndex (3,4,9),false,(548903/1000000)⟩, ⟨areaIndex (4,5,9),true,(80801/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 145) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (92167/1000000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmmStage0
