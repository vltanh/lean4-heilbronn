module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((69083/500000),(328907/500000)), ((107909/1000000),(201211/500000)), ((240191/500000),(881577/1000000)), ((121513/200000),(907/1000)), ((107909/1000000),(158563/200000)), ((121513/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((337159/1000000),(388571/500000)), ((2013/15625),(530753/1000000)), ((53239/200000),(907/1000)), ((209891/500000),(441123/500000)), ((407253/500000),(1)), ((120203/1000000),(556783/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(727004634359/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(82764831547/100000000000)⟩, ⟨areaIndex (2,3,5),false,(477662237/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(952172896747/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(892091/1000000)⟩, ⟨areaIndex (1,3,9),false,(701894522527/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989964463/1000000000)⟩, ⟨areaIndex (1,2,9),false,(107691297511/250000000000)⟩, ⟨areaIndex (1,2,8),false,(85320687291/125000000000)⟩,
   ⟨areaIndex (1,2,4),false,(193417/250000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(175215067169/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(430917/500000)⟩, ⟨areaIndex (0,2,9),false,(304640263079/500000000000)⟩, ⟨areaIndex (0,1,9),false,(646911845821/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(189522982123/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121513/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(181828415209/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(107909/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (727004634359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (82764831547/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477662237/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (952172896747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (892091/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (701894522527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989964463/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (107691297511/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85320687291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (193417/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (175215067169/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (430917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (304640263079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (646911845821/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (189522982123/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121513/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (181828415209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (107909/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 8 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-1),[(0,1,9),(1,8,9)]), ((-1023/1000),[(0,1,9)]), ((1023/1000),[(0,1,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,7,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 0 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 0 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (4,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 4 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (4,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 38, 17],⟨areaIndex (1,4,8),false,(520091/1000000)⟩⟩, .regular ⟨.polynomial 1,[64, 54, 62, 56, 16],⟨areaIndex (0,5,9),true,(114089/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 43, 63, 46, 5],⟨areaIndex (0,1,3),true,(8211/40000)⟩⟩, .regular ⟨.polynomial 3,[48, 42, 46, 43, 8],⟨areaIndex (1,4,7),true,(128921/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 40, 37, 5],⟨areaIndex (2,3,7),true,(27333/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 28, 59, 41, 17],⟨areaIndex (2,3,8),true,(114131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 23, 46, 38, 6],⟨areaIndex (1,4,8),true,(31117/250000)⟩⟩, .regular ⟨.polynomial 7,[53, 24, 45, 39, 6],⟨areaIndex (2,8,9),true,(49889/500000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 66, 36, 62, 43, 58, 10],⟨areaIndex (0,8,9),true,(23539/200000)⟩⟩, .regular ⟨.polynomial 9,[43, 52, 39, 54, 42, 53, 19],⟨areaIndex (4,5,7),true,(4881/31250)⟩⟩,
   .regular ⟨.polynomial 10,[40, 52, 37, 54, 39, 53, 20],⟨areaIndex (5,7,8),true,(131267/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 42, 50, 48, 52, 44, 20],⟨areaIndex (3,7,9),true,(25153/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(25153/250000)⟩, ⟨areaIndex (5,7,8),true,(131267/1000000)⟩, ⟨areaIndex (4,5,7),true,(4881/31250)⟩,
   ⟨areaIndex (0,8,9),true,(23539/200000)⟩, ⟨areaIndex (2,8,9),true,(49889/500000)⟩, ⟨areaIndex (1,4,8),true,(31117/250000)⟩,
   ⟨areaIndex (2,3,8),true,(114131/1000000)⟩, ⟨areaIndex (2,3,7),true,(27333/250000)⟩, ⟨areaIndex (1,4,7),true,(128921/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(8211/40000)⟩, ⟨areaIndex (0,5,9),true,(114089/1000000)⟩, ⟨areaIndex (1,4,8),false,(520091/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 33, 52, 66, 73, 36, 23],⟨areaIndex (1,3,8),true,(14343/125000)⟩⟩, .regular ⟨.polynomial 13,[57, 62, 68, 52, 76, 1, 28],⟨areaIndex (5,7,9),true,(121103/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 5, 31],⟨areaIndex (0,4,9),true,(60739/200000)⟩⟩, .regular ⟨.polynomial 15,[62, 58, 10],⟨areaIndex (1,2,3),true,(73833/250000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 12, 49],⟨areaIndex (1,2,4),true,(314921/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 10, 41],⟨areaIndex (1,3,4),true,(83053/250000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 57, 6],⟨areaIndex (1,3,9),true,(71653/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 23, 36],⟨areaIndex (1,8,9),false,(674623/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 52, 44],⟨areaIndex (2,3,4),true,(300131/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 51, 11],⟨areaIndex (2,4,5),true,(21387/62500)⟩⟩,
   .regular ⟨.polynomial 22,[54, 14, 39],⟨areaIndex (2,4,9),true,(142889/500000)⟩⟩, .regular ⟨.polynomial 23,[53, 50, 12],⟨areaIndex (2,5,8),true,(317267/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(317267/1000000)⟩, ⟨areaIndex (2,4,9),true,(142889/500000)⟩, ⟨areaIndex (2,4,5),true,(21387/62500)⟩,
   ⟨areaIndex (2,3,4),true,(300131/1000000)⟩, ⟨areaIndex (1,8,9),false,(674623/1000000)⟩, ⟨areaIndex (1,3,9),true,(71653/250000)⟩,
   ⟨areaIndex (1,3,4),true,(83053/250000)⟩, ⟨areaIndex (1,2,4),true,(314921/1000000)⟩, ⟨areaIndex (1,2,3),true,(73833/250000)⟩,
   ⟨areaIndex (0,4,9),true,(60739/200000)⟩, ⟨areaIndex (5,7,9),true,(121103/1000000)⟩, ⟨areaIndex (1,3,8),true,(14343/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54, 50, 10],⟨areaIndex (2,5,9),true,(307103/1000000)⟩⟩, .regular ⟨.polynomial 25,[81],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (0,3,4),false,(31789/40000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(41113/62500)⟩⟩,
   .regular ⟨.polynomial 27,[48],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(692897/1000000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,9), areaIndex (1,8,9), areaIndex (0,1,8), (1023/1000)⟩ [91, 10] ⟨areaIndex (0,1,8),true,(95011/1000000)⟩, .regular ⟨.polynomial 29,[15],⟨areaIndex (1,2,5),true,(73833/250000)⟩⟩,
   .regular ⟨.polynomial 30,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(699869/1000000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,3,4),false,(41113/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(41113/62500)⟩, ⟨areaIndex (2,4,5),false,(699869/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(73833/250000)⟩, ⟨areaIndex (0,1,8),true,(95011/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(692897/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(41113/62500)⟩,
   ⟨areaIndex (0,3,4),false,(31789/40000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(307103/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[49, 62, 85, 95, 91, 72, 58],⟨areaIndex (3,5,7),true,(68469/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[50, 63, 86, 96, 91, 31, 58],⟨areaIndex (3,7,8),true,(3849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[51, 64, 87, 97, 90, 16, 58],⟨areaIndex (4,5,7),true,(159427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[12, 63, 90, 93, 101, 82, 35],⟨areaIndex (1,7,8),true,(97203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[13, 64, 91, 94, 101, 21, 80],⟨areaIndex (1,8,9),true,(164227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 65, 92, 95, 98, 76, 18],⟨areaIndex (2,8,9),true,(5493/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 66, 93, 96, 91, 30, 60],⟨areaIndex (7,8,9),true,(14457/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 38, 86, 90, 12, 101, 97],⟨areaIndex (0,7,8),true,(118241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[52, 71, 4, 91, 25, 79, 65],⟨areaIndex (3,7,9),true,(119379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[50, 0, 84, 88, 109, 101, 30],⟨areaIndex (0,4,7),true,(156519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[51, 1, 85, 89, 109, 101, 44],⟨areaIndex (0,5,7),true,(60219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[52, 2, 86, 90, 29, 87],⟨areaIndex (1,4,7),true,(135971/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(135971/1000000)⟩, ⟨areaIndex (0,5,7),true,(60219/500000)⟩, ⟨areaIndex (0,4,7),true,(156519/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119379/1000000)⟩, ⟨areaIndex (0,7,8),true,(118241/1000000)⟩, ⟨areaIndex (7,8,9),true,(14457/125000)⟩,
   ⟨areaIndex (2,8,9),true,(5493/40000)⟩, ⟨areaIndex (1,8,9),true,(164227/500000)⟩, ⟨areaIndex (1,7,8),true,(97203/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(159427/1000000)⟩, ⟨areaIndex (3,7,8),true,(3849/40000)⟩, ⟨areaIndex (3,5,7),true,(68469/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[52, 65, 7, 41, 16, 13, 19],⟨areaIndex (2,5,8),false,(151817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[16, 12, 79, 44, 17, 93],⟨areaIndex (1,5,7),true,(173769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 11, 80, 83, 29, 86],⟨areaIndex (2,3,7),true,(66051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 81, 84, 15, 17],⟨areaIndex (3,4,7),false,(523649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 13, 82, 85, 19, 77],⟨areaIndex (3,5,7),false,(130719/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[18, 14, 83, 86, 25, 23],⟨areaIndex (4,7,9),false,(592831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[26, 71, 12, 86, 63, 61],⟨areaIndex (1,2,8),false,(615809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[27, 72, 13, 87, 38, 95],⟨areaIndex (1,4,8),true,(142639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 45, 83, 86, 91, 78, 77],⟨areaIndex (3,7,9),true,(30371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[28, 43, 83, 87, 122, 120, 118],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 77, 20, 82, 113, 110, 11],⟨areaIndex (0,5,8),true,(65453/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 48, 21, 82, 95, 8],⟨areaIndex (2,3,8),true,(12097/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12097/100000)⟩, ⟨areaIndex (0,5,8),true,(65453/500000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(30371/250000)⟩, ⟨areaIndex (1,4,8),true,(142639/1000000)⟩, ⟨areaIndex (1,2,8),false,(615809/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(592831/1000000)⟩, ⟨areaIndex (3,5,7),false,(130719/200000)⟩, ⟨areaIndex (3,4,7),false,(523649/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(66051/500000)⟩, ⟨areaIndex (1,5,7),true,(173769/1000000)⟩, ⟨areaIndex (2,5,8),false,(151817/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 17, 77, 79, 124, 2, 121],⟨areaIndex (0,1,8),true,(136173/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 80],⟨areaIndex (1,4,9),true,(697053/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 24],⟨areaIndex (2,3,5),true,(27843/40000)⟩⟩, .regular ⟨.polynomial 34,[5, 112, 102],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[123, 18, 97],⟨areaIndex (0,2,4),true,(342519/1000000)⟩⟩, .regular ⟨.polynomial 36,[124, 21, 92],⟨areaIndex (0,2,8),true,(304241/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 7, 89],⟨areaIndex (0,3,5),true,(158453/500000)⟩⟩, .regular ⟨.polynomial 38,[114, 19, 100],⟨areaIndex (1,2,4),true,(321971/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[115, 28, 95],⟨areaIndex (1,2,8),true,(283203/1000000)⟩⟩, .regular ⟨.polynomial 40,[56, 13, 93],⟨areaIndex (1,3,4),true,(350383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[113, 109, 13],⟨areaIndex (1,3,9),true,(76871/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 103, 95],⟨areaIndex (2,3,4),true,(30697/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30697/100000)⟩, ⟨areaIndex (1,3,9),true,(76871/250000)⟩, ⟨areaIndex (1,3,4),true,(350383/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(283203/1000000)⟩, ⟨areaIndex (1,2,4),true,(321971/1000000)⟩, ⟨areaIndex (0,3,5),true,(158453/500000)⟩,
   ⟨areaIndex (0,2,8),true,(304241/1000000)⟩, ⟨areaIndex (0,2,4),true,(342519/1000000)⟩, ⟨areaIndex (0,1,9),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(27843/40000)⟩, ⟨areaIndex (1,4,9),true,(697053/1000000)⟩, ⟨areaIndex (0,1,8),true,(136173/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[105, 102, 33],⟨areaIndex (2,4,5),true,(345427/1000000)⟩⟩, .regular ⟨.polynomial 44,[105, 31, 90],⟨areaIndex (2,4,9),true,(12933/40000)⟩⟩,
   .regular ⟨.polynomial 45,[98, 36, 93],⟨areaIndex (3,4,7),true,(11289/40000)⟩⟩, .regular ⟨.polynomial 46,[94, 92, 32],⟨areaIndex (4,7,9),true,(37707/125000)⟩⟩,
   .regular ⟨.polynomial 2,[139, 5, 12, 120, 79],⟨areaIndex (0,1,3),true,(44673/200000)⟩⟩, .regular ⟨.polynomial 4,[5, 107, 14, 110, 42],⟨areaIndex (2,3,7),true,(66643/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 40, 0, 101, 25],⟨areaIndex (2,3,8),true,(30361/250000)⟩⟩, .regular ⟨.polynomial 6,[11, 96, 17, 111, 51],⟨areaIndex (1,4,8),true,(36017/250000)⟩⟩,
   .regular ⟨.polynomial 48,[143, 17, 13, 48, 86],⟨areaIndex (0,2,5),true,(39983/250000)⟩⟩, .regular ⟨.polynomial 9,[8, 124, 111, 11, 114, 125, 91],⟨areaIndex (4,5,7),true,(174659/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[112, 69, 109, 126, 58, 125, 92],⟨areaIndex (5,7,8),true,(139309/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 115, 106, 18, 137, 10, 47],⟨areaIndex (0,5,8),true,(8879/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8879/62500)⟩, ⟨areaIndex (5,7,8),true,(139309/1000000)⟩, ⟨areaIndex (4,5,7),true,(174659/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(39983/250000)⟩, ⟨areaIndex (1,4,8),true,(36017/250000)⟩, ⟨areaIndex (2,3,8),true,(30361/250000)⟩,
   ⟨areaIndex (2,3,7),true,(66643/500000)⟩, ⟨areaIndex (0,1,3),true,(44673/200000)⟩, ⟨areaIndex (4,7,9),true,(37707/125000)⟩,
   ⟨areaIndex (3,4,7),true,(11289/40000)⟩, ⟨areaIndex (2,4,9),true,(12933/40000)⟩, ⟨areaIndex (2,4,5),true,(345427/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[14, 114, 9, 52, 127, 11, 51],⟨areaIndex (1,4,7),true,(163241/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 108, 117, 18, 19, 110, 52],⟨areaIndex (0,4,8),true,(9881/100000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 107, 24, 140, 22, 110, 97],⟨areaIndex (1,3,8),true,(23523/200000)⟩⟩, .regular ⟨.polynomial 13,[131, 136, 20, 126, 150, 30, 61],⟨areaIndex (5,7,9),true,(26983/200000)⟩⟩,
   .regular ⟨.polynomial 52,[142, 2, 112],⟨areaIndex (0,3,4),true,(28481/100000)⟩⟩, .regular ⟨.polynomial 53,[143, 5, 112],⟨areaIndex (0,3,5),true,(5126/15625)⟩⟩,
   .regular ⟨.polynomial 15,[137, 133, 12],⟨areaIndex (1,2,3),true,(159643/500000)⟩⟩, .regular ⟨.polynomial 16,[138, 6, 124],⟨areaIndex (1,2,4),true,(349241/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 124, 116],⟨areaIndex (2,3,4),true,(76861/250000)⟩⟩, .regular ⟨.polynomial 21,[126, 123, 11],⟨areaIndex (2,4,5),true,(360659/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 121, 11],⟨areaIndex (2,5,8),true,(325309/1000000)⟩⟩, .regular ⟨.polynomial 24,[125, 121, 7],⟨areaIndex (2,5,9),true,(64183/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(64183/200000)⟩, ⟨areaIndex (2,5,8),true,(325309/1000000)⟩, ⟨areaIndex (2,4,5),true,(360659/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76861/250000)⟩, ⟨areaIndex (1,2,4),true,(349241/1000000)⟩, ⟨areaIndex (1,2,3),true,(159643/500000)⟩,
   ⟨areaIndex (0,3,5),true,(5126/15625)⟩, ⟨areaIndex (0,3,4),true,(28481/100000)⟩, ⟨areaIndex (5,7,9),true,(26983/200000)⟩,
   ⟨areaIndex (1,3,8),true,(23523/200000)⟩, ⟨areaIndex (0,4,8),true,(9881/100000)⟩, ⟨areaIndex (1,4,7),true,(163241/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[7],⟨areaIndex (0,1,3),false,(71519/100000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (0,3,4),false,(155327/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,9),false,(639341/1000000)⟩⟩, .regular ⟨.polynomial 26,[25],⟨areaIndex (2,4,5),false,(27067/40000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(135817/200000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (1,2,5),true,(159643/500000)⟩⟩,
   .regular ⟨.polynomial 30,[39],⟨areaIndex (3,4,5),false,(12157/40000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(639341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[117, 130, 153, 163, 158, 25, 125],⟨areaIndex (3,7,8),true,(97341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[7, 129, 19, 159, 41, 34, 43],⟨areaIndex (1,8,9),true,(1403/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[8, 130, 20, 160, 163, 141, 32],⟨areaIndex (2,8,9),true,(142853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 131, 21, 161, 156, 50, 31],⟨areaIndex (7,8,9),true,(121609/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(121609/1000000)⟩, ⟨areaIndex (2,8,9),true,(142853/1000000)⟩, ⟨areaIndex (1,8,9),true,(1403/4000)⟩,
   ⟨areaIndex (3,7,8),true,(97341/1000000)⟩, ⟨areaIndex (2,3,4),false,(639341/1000000)⟩, ⟨areaIndex (3,4,5),false,(12157/40000)⟩,
   ⟨areaIndex (1,2,5),true,(159643/500000)⟩, ⟨areaIndex (4,5,9),false,(135817/200000)⟩, ⟨areaIndex (2,4,5),false,(27067/40000)⟩,
   ⟨areaIndex (2,4,9),false,(639341/1000000)⟩, ⟨areaIndex (0,3,4),false,(155327/200000)⟩, ⟨areaIndex (0,1,3),false,(71519/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[120, 131, 24, 162, 50, 151, 58],⟨areaIndex (1,7,8),true,(6519/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[119, 31, 152, 156, 173, 44, 20],⟨areaIndex (0,4,7),true,(163053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[120, 32, 153, 157, 173, 29, 20],⟨areaIndex (0,5,7),true,(133469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[121, 33, 154, 158, 50, 45, 165],⟨areaIndex (0,7,8),true,(129599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 139, 3, 159, 41, 147, 133],⟨areaIndex (3,7,9),true,(125391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[117, 130, 7, 33, 11, 13, 84],⟨areaIndex (2,5,8),false,(148781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 32, 144, 147, 21, 51],⟨areaIndex (2,3,7),true,(431/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 33, 145, 148, 11, 12],⟨areaIndex (3,4,7),false,(252687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 34, 146, 149, 83, 141],⟨areaIndex (3,5,7),false,(644909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 35, 147, 150, 18, 16],⟨areaIndex (4,7,9),false,(71937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[19, 135, 11, 150, 127, 125],⟨areaIndex (1,2,8),false,(489/800)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[20, 136, 12, 151, 27, 57],⟨areaIndex (1,4,8),true,(38049/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(38049/250000)⟩, ⟨areaIndex (1,2,8),false,(489/800)⟩, ⟨areaIndex (4,7,9),false,(71937/125000)⟩,
   ⟨areaIndex (3,5,7),false,(644909/1000000)⟩, ⟨areaIndex (3,4,7),false,(252687/500000)⟩, ⟨areaIndex (2,3,7),true,(431/3125)⟩,
   ⟨areaIndex (2,5,8),false,(148781/250000)⟩, ⟨areaIndex (3,7,9),true,(125391/1000000)⟩, ⟨areaIndex (0,7,8),true,(129599/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(133469/1000000)⟩, ⟨areaIndex (0,4,7),true,(163053/1000000)⟩, ⟨areaIndex (1,7,8),true,(6519/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[21, 137, 13, 152, 26, 140],⟨areaIndex (4,5,8),true,(46523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 38, 148, 151, 19, 52],⟨areaIndex (1,2,7),true,(1883/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[93, 34, 148, 152, 187, 185, 58],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 142, 18, 147, 33, 175, 12],⟨areaIndex (0,5,8),true,(17963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 41, 19, 147, 61, 9],⟨areaIndex (2,3,8),true,(15619/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[7, 17, 142, 144, 189, 2, 61],⟨areaIndex (0,1,8),true,(141401/1000000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 140] ⟨areaIndex (0,4,9),true,(347627/1000000)⟩, .regular ⟨.polynomial 32,[18, 146],⟨areaIndex (1,4,9),true,(352077/500000)⟩⟩,
   .regular ⟨.polynomial 33,[155, 23],⟨areaIndex (2,3,5),true,(697191/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 178, 168],⟨areaIndex (0,1,9),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 35,[189, 20, 163],⟨areaIndex (0,2,4),true,(349053/1000000)⟩⟩, .regular ⟨.polynomial 36,[190, 19, 158],⟨areaIndex (0,2,8),true,(315599/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(315599/1000000)⟩, ⟨areaIndex (0,2,4),true,(349053/1000000)⟩, ⟨areaIndex (0,1,9),true,(153043/500000)⟩,
   ⟨areaIndex (2,3,5),true,(697191/1000000)⟩, ⟨areaIndex (1,4,9),true,(352077/500000)⟩, ⟨areaIndex (0,4,9),true,(347627/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(141401/1000000)⟩, ⟨areaIndex (2,3,8),true,(15619/125000)⟩, ⟨areaIndex (0,5,8),true,(17963/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (1,2,7),true,(1883/20000)⟩, ⟨areaIndex (4,5,8),true,(46523/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[186, 8, 155],⟨areaIndex (0,3,5),true,(41213/125000)⟩⟩, .regular ⟨.polynomial 38,[11, 48, 166],⟨areaIndex (1,2,4),true,(350391/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 25, 161],⟨areaIndex (1,2,8),true,(145727/500000)⟩⟩, .regular ⟨.polynomial 40,[48, 15, 159],⟨areaIndex (1,3,4),true,(362811/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[179, 175, 23],⟨areaIndex (1,3,9),true,(311391/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 169, 161],⟨areaIndex (2,3,4),true,(38869/125000)⟩⟩,
   .regular ⟨.polynomial 44,[170, 31, 155],⟨areaIndex (2,4,9),true,(328853/1000000)⟩⟩, .regular ⟨.polynomial 45,[163, 34, 158],⟨areaIndex (3,4,7),true,(283341/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 157, 156],⟨areaIndex (4,5,9),true,(139523/500000)⟩⟩, .regular ⟨.polynomial 46,[160, 158, 33],⟨areaIndex (4,7,9),true,(307609/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[205, 5, 12, 186, 145],⟨areaIndex (0,1,3),true,(112861/500000)⟩⟩, .regular ⟨.polynomial 56,[41, 170, 8, 173, 29],⟨areaIndex (1,2,7),true,(1193/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1193/12500)⟩, ⟨areaIndex (0,1,3),true,(112861/500000)⟩, ⟨areaIndex (4,7,9),true,(307609/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(139523/500000)⟩, ⟨areaIndex (3,4,7),true,(283341/1000000)⟩, ⟨areaIndex (2,4,9),true,(328853/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38869/125000)⟩, ⟨areaIndex (1,3,9),true,(311391/1000000)⟩, ⟨areaIndex (1,3,4),true,(362811/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(145727/500000)⟩, ⟨areaIndex (1,2,4),true,(350391/1000000)⟩, ⟨areaIndex (0,3,5),true,(41213/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[6, 174, 15, 177, 44],⟨areaIndex (2,3,7),true,(27711/200000)⟩⟩, .regular ⟨.polynomial 47,[16, 40, 0, 168, 28],⟨areaIndex (2,3,8),true,(31303/250000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 163, 18, 178, 47],⟨areaIndex (1,4,8),true,(38349/250000)⟩⟩, .regular ⟨.polynomial 57,[53, 164, 179, 6, 48],⟨areaIndex (4,5,8),true,(23263/250000)⟩⟩,
   .regular ⟨.polynomial 48,[211, 19, 15, 46, 154],⟨areaIndex (0,2,5),true,(171833/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 192, 179, 13, 182, 193, 159],⟨areaIndex (4,5,7),true,(89183/500000)⟩⟩,
   .regular ⟨.polynomial 10,[180, 63, 177, 194, 55, 193, 160],⟨areaIndex (5,7,8),true,(140771/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 183, 174, 20, 205, 57, 47],⟨areaIndex (0,5,8),true,(30239/200000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 201, 58, 25, 182, 123],⟨areaIndex (0,4,7),true,(164671/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 183, 13, 51, 196, 59, 120],⟨areaIndex (1,4,7),true,(43481/250000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 177, 186, 21, 22, 179, 121],⟨areaIndex (0,4,8),true,(101957/1000000)⟩⟩, .regular ⟨.polynomial 12,[219, 176, 27, 209, 25, 179, 166],⟨areaIndex (1,3,8),true,(118697/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(118697/1000000)⟩, ⟨areaIndex (0,4,8),true,(101957/1000000)⟩, ⟨areaIndex (1,4,7),true,(43481/250000)⟩,
   ⟨areaIndex (0,4,7),true,(164671/1000000)⟩, ⟨areaIndex (0,5,8),true,(30239/200000)⟩, ⟨areaIndex (5,7,8),true,(140771/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(89183/500000)⟩, ⟨areaIndex (0,2,5),true,(171833/1000000)⟩, ⟨areaIndex (4,5,8),true,(23263/250000)⟩,
   ⟨areaIndex (1,4,8),true,(38349/250000)⟩, ⟨areaIndex (2,3,8),true,(31303/250000)⟩, ⟨areaIndex (2,3,7),true,(27711/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[200, 205, 23, 195, 219, 43, 59],⟨areaIndex (5,7,9),true,(138183/1000000)⟩⟩, .regular ⟨.polynomial 59,[216, 4, 190],⟨areaIndex (0,2,4),true,(350671/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[212, 3, 182],⟨areaIndex (0,3,4),true,(287957/1000000)⟩⟩, .regular ⟨.polynomial 53,[213, 7, 182],⟨areaIndex (0,3,5),true,(67439/200000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 203, 15],⟨areaIndex (1,2,3),true,(65399/200000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 194],⟨areaIndex (1,2,4),true,(90591/250000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 53, 189],⟨areaIndex (1,2,8),true,(36593/125000)⟩⟩, .regular ⟨.polynomial 20,[17, 195, 187],⟨areaIndex (2,3,4),true,(77803/250000)⟩⟩,
   .regular ⟨.polynomial 21,[197, 194, 14],⟨areaIndex (2,4,5),true,(182183/500000)⟩⟩, .regular ⟨.polynomial 23,[195, 192, 14],⟨areaIndex (2,5,8),true,(326771/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[196, 192, 9],⟨areaIndex (2,5,9),true,(324183/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 184, 183],⟨areaIndex (4,5,9),true,(69763/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(69763/250000)⟩, ⟨areaIndex (2,5,9),true,(324183/1000000)⟩, ⟨areaIndex (2,5,8),true,(326771/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(182183/500000)⟩, ⟨areaIndex (2,3,4),true,(77803/250000)⟩, ⟨areaIndex (1,2,8),true,(36593/125000)⟩,
   ⟨areaIndex (1,2,4),true,(90591/250000)⟩, ⟨areaIndex (1,2,3),true,(65399/200000)⟩, ⟨areaIndex (0,3,5),true,(67439/200000)⟩,
   ⟨areaIndex (0,3,4),true,(287957/1000000)⟩, ⟨areaIndex (0,2,4),true,(350671/1000000)⟩, ⟨areaIndex (5,7,9),true,(138183/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(712043/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(387139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(317817/500000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(671147/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(180237/250000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(675817/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(65399/200000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(317817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[189, 202, 225, 235, 230, 30, 197],⟨areaIndex (3,7,8),true,(24479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 201, 22, 231, 54, 220, 23],⟨areaIndex (1,7,8),true,(105973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 202, 23, 232, 48, 41, 50],⟨areaIndex (1,8,9),true,(354597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 203, 24, 233, 236, 214, 40],⟨areaIndex (2,8,9),true,(143669/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143669/1000000)⟩, ⟨areaIndex (1,8,9),true,(354597/1000000)⟩, ⟨areaIndex (1,7,8),true,(105973/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24479/250000)⟩, ⟨areaIndex (2,3,4),false,(317817/500000)⟩, ⟨areaIndex (1,2,5),true,(65399/200000)⟩,
   ⟨areaIndex (4,5,9),false,(675817/1000000)⟩, ⟨areaIndex (2,5,9),false,(180237/250000)⟩, ⟨areaIndex (2,4,5),false,(671147/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(317817/500000)⟩, ⟨areaIndex (0,3,4),false,(387139/500000)⟩, ⟨areaIndex (0,1,3),false,(712043/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 204, 25, 234, 229, 67, 38],⟨areaIndex (7,8,9),true,(61521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[191, 36, 224, 37, 245, 23, 22],⟨areaIndex (0,4,7),true,(413/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[192, 37, 225, 38, 56, 50, 236],⟨areaIndex (0,7,8),true,(33123/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[64, 210, 5, 39, 46, 218, 204],⟨areaIndex (3,7,9),true,(126227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[188, 201, 5, 37, 9, 12, 11],⟨areaIndex (2,5,8),false,(295953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 35, 215, 218, 21, 56],⟨areaIndex (2,3,7),true,(139733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 36, 216, 219, 153, 211],⟨areaIndex (3,5,7),false,(2571/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 37, 217, 220, 16, 13],⟨areaIndex (4,7,9),false,(571491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 205, 8, 220, 197, 195],⟨areaIndex (1,2,8),false,(305151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 206, 9, 221, 27, 61],⟨areaIndex (1,4,8),true,(78021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[19, 207, 10, 222, 25, 22],⟨areaIndex (4,5,8),true,(47069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 40, 218, 221, 16, 28],⟨areaIndex (1,2,7),true,(97373/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(97373/1000000)⟩, ⟨areaIndex (4,5,8),true,(47069/500000)⟩, ⟨areaIndex (1,4,8),true,(78021/500000)⟩,
   ⟨areaIndex (1,2,8),false,(305151/500000)⟩, ⟨areaIndex (4,7,9),false,(571491/1000000)⟩, ⟨areaIndex (3,5,7),false,(2571/4000)⟩,
   ⟨areaIndex (2,3,7),true,(139733/1000000)⟩, ⟨areaIndex (2,5,8),false,(295953/500000)⟩, ⟨areaIndex (3,7,9),true,(126227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33123/250000)⟩, ⟨areaIndex (0,4,7),true,(413/2500)⟩, ⟨areaIndex (7,8,9),true,(61521/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[19, 35, 218, 222, 257, 255, 62],⟨areaIndex (0,1,7),true,(120487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 42, 16, 216, 64, 7],⟨areaIndex (2,3,8),true,(126427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 13, 211, 213, 258, 1, 64],⟨areaIndex (0,1,8),true,(28441/200000)⟩⟩, .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [67, 209] ⟨areaIndex (0,4,9),true,(351169/1000000)⟩,
   .regular ⟨.polynomial 32,[18, 215],⟨areaIndex (1,4,9),true,(705823/1000000)⟩⟩, .regular ⟨.polynomial 33,[224, 20],⟨areaIndex (2,3,5),true,(348883/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 247, 237],⟨areaIndex (0,1,9),true,(306487/1000000)⟩⟩, .regular ⟨.polynomial 35,[258, 17, 232],⟨areaIndex (0,2,4),true,(439/1250)⟩⟩,
   .regular ⟨.polynomial 36,[259, 17, 227],⟨areaIndex (0,2,8),true,(79623/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 47, 234],⟨areaIndex (1,2,4),true,(364297/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 24, 229],⟨areaIndex (1,2,8),true,(148173/500000)⟩⟩, .regular ⟨.polynomial 40,[47, 13, 227],⟨areaIndex (1,3,4),true,(367739/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(367739/1000000)⟩, ⟨areaIndex (1,2,8),true,(148173/500000)⟩, ⟨areaIndex (1,2,4),true,(364297/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(79623/250000)⟩, ⟨areaIndex (0,2,4),true,(439/1250)⟩, ⟨areaIndex (0,1,9),true,(306487/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(348883/500000)⟩, ⟨areaIndex (1,4,9),true,(705823/1000000)⟩, ⟨areaIndex (0,4,9),true,(351169/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(28441/200000)⟩, ⟨areaIndex (2,3,8),true,(126427/1000000)⟩, ⟨areaIndex (0,1,7),true,(120487/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[247, 243, 20],⟨areaIndex (1,3,9),true,(312227/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 237, 229],⟨areaIndex (2,3,4),true,(312427/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[238, 26, 223],⟨areaIndex (2,4,9),true,(329669/1000000)⟩⟩, .regular ⟨.polynomial 45,[231, 30, 226],⟨areaIndex (3,4,7),true,(70979/250000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 225, 224],⟨areaIndex (4,5,9),true,(140069/500000)⟩⟩, .regular ⟨.polynomial 46,[228, 226, 28],⟨areaIndex (4,7,9),true,(154521/500000)⟩⟩,
   .regular ⟨.polynomial 2,[273, 5, 11, 254, 213],⟨areaIndex (0,1,3),true,(226059/1000000)⟩⟩, .regular ⟨.polynomial 56,[36, 238, 8, 241, 26],⟨areaIndex (1,2,7),true,(97939/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 242, 14, 245, 40],⟨areaIndex (2,3,7),true,(139981/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 36, 0, 236, 26],⟨areaIndex (2,3,8),true,(126551/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 231, 17, 246, 43],⟨areaIndex (1,4,8),true,(156569/1000000)⟩⟩, .regular ⟨.polynomial 57,[50, 232, 247, 6, 44],⟨areaIndex (4,5,8),true,(94297/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94297/1000000)⟩, ⟨areaIndex (1,4,8),true,(156569/1000000)⟩, ⟨areaIndex (2,3,8),true,(126551/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(139981/1000000)⟩, ⟨areaIndex (1,2,7),true,(97939/1000000)⟩, ⟨areaIndex (0,1,3),true,(226059/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154521/500000)⟩, ⟨areaIndex (4,5,9),true,(140069/500000)⟩, ⟨areaIndex (3,4,7),true,(70979/250000)⟩,
   ⟨areaIndex (2,4,9),true,(329669/1000000)⟩, ⟨areaIndex (2,3,4),true,(312427/1000000)⟩, ⟨areaIndex (1,3,9),true,(312227/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[279, 18, 56, 41, 222],⟨areaIndex (0,2,5),true,(5529/31250)⟩⟩, .regular ⟨.polynomial 9,[52, 260, 247, 13, 250, 261, 227],⟨areaIndex (4,5,7),true,(179523/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[248, 62, 245, 262, 52, 261, 228],⟨areaIndex (5,7,8),true,(17639/125000)⟩⟩, .regular ⟨.polynomial 49,[59, 251, 242, 19, 273, 54, 43],⟨areaIndex (0,5,8),true,(15403/100000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 269, 55, 24, 250, 47],⟨areaIndex (0,4,7),true,(168143/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 251, 13, 46, 264, 56, 188],⟨areaIndex (1,4,7),true,(7097/40000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 245, 254, 62, 21, 247, 189],⟨areaIndex (0,4,8),true,(103241/1000000)⟩⟩, .regular ⟨.polynomial 12,[287, 244, 26, 277, 24, 247, 234],⟨areaIndex (1,3,8),true,(118917/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[268, 273, 64, 263, 287, 40, 55],⟨areaIndex (5,7,9),true,(139881/1000000)⟩⟩, .regular ⟨.polynomial 59,[284, 4, 258],⟨areaIndex (0,2,4),true,(354143/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[280, 3, 250],⟨areaIndex (0,3,4),true,(289241/1000000)⟩⟩, .regular ⟨.polynomial 53,[281, 7, 250],⟨areaIndex (0,3,5),true,(34003/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(34003/100000)⟩, ⟨areaIndex (0,3,4),true,(289241/1000000)⟩, ⟨areaIndex (0,2,4),true,(354143/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(139881/1000000)⟩, ⟨areaIndex (1,3,8),true,(118917/1000000)⟩, ⟨areaIndex (0,4,8),true,(103241/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(7097/40000)⟩, ⟨areaIndex (0,4,7),true,(168143/1000000)⟩, ⟨areaIndex (0,5,8),true,(15403/100000)⟩,
   ⟨areaIndex (5,7,8),true,(17639/125000)⟩, ⟨areaIndex (4,5,7),true,(179523/1000000)⟩, ⟨areaIndex (0,2,5),true,(5529/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[16, 271, 15],⟨areaIndex (1,2,3),true,(8273/25000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 262],⟨areaIndex (1,2,4),true,(92091/250000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 52, 257],⟨areaIndex (1,2,8),true,(18557/62500)⟩⟩, .regular ⟨.polynomial 20,[17, 263, 255],⟨areaIndex (2,3,4),true,(312551/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[265, 262, 14],⟨areaIndex (2,4,5),true,(365523/1000000)⟩⟩, .regular ⟨.polynomial 23,[263, 260, 14],⟨areaIndex (2,5,8),true,(40889/125000)⟩⟩,
   .regular ⟨.polynomial 24,[264, 260, 9],⟨areaIndex (2,5,9),true,(325881/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 252, 251],⟨areaIndex (4,5,9),true,(280297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(710759/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(773941/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(634477/1000000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(670331/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(670331/1000000)⟩, ⟨areaIndex (2,4,9),false,(634477/1000000)⟩, ⟨areaIndex (0,3,4),false,(773941/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(710759/1000000)⟩, ⟨areaIndex (4,5,9),true,(280297/1000000)⟩, ⟨areaIndex (2,5,9),true,(325881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(40889/125000)⟩, ⟨areaIndex (2,4,5),true,(365523/1000000)⟩, ⟨areaIndex (2,3,4),true,(312551/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18557/62500)⟩, ⟨areaIndex (1,2,4),true,(92091/250000)⟩, ⟨areaIndex (1,2,3),true,(8273/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(719703/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(674119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(8273/25000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(634477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[257, 270, 293, 303, 298, 30, 265],⟨areaIndex (3,7,8),true,(98121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 269, 22, 299, 52, 288, 23],⟨areaIndex (1,7,8),true,(106447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 270, 23, 300, 47, 41, 49],⟨areaIndex (1,8,9),true,(177619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 271, 24, 301, 304, 282, 40],⟨areaIndex (2,8,9),true,(143789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 272, 25, 302, 297, 64, 38],⟨areaIndex (7,8,9),true,(1928/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[259, 36, 292, 37, 54, 48, 303],⟨areaIndex (0,7,8),true,(133141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 277, 4, 38, 45, 285, 271],⟨areaIndex (3,7,9),true,(63203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[255, 268, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(147629/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(147629/250000)⟩, ⟨areaIndex (3,7,9),true,(63203/500000)⟩, ⟨areaIndex (0,7,8),true,(133141/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(1928/15625)⟩, ⟨areaIndex (2,8,9),true,(143789/1000000)⟩, ⟨areaIndex (1,8,9),true,(177619/500000)⟩,
   ⟨areaIndex (1,7,8),true,(106447/1000000)⟩, ⟨areaIndex (3,7,8),true,(98121/1000000)⟩, ⟨areaIndex (2,3,4),false,(634477/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(8273/25000)⟩, ⟨areaIndex (4,5,9),false,(674119/1000000)⟩, ⟨areaIndex (2,5,9),false,(719703/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 282, 285, 20, 54],⟨areaIndex (2,3,7),true,(17521/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 283, 286, 220, 278],⟨areaIndex (3,5,7),false,(160607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 284, 287, 15, 12],⟨areaIndex (4,7,9),false,(569977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 272, 7, 287, 264, 262],⟨areaIndex (1,2,8),false,(152501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 273, 8, 288, 26, 59],⟨areaIndex (1,4,8),true,(157451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 274, 9, 289, 24, 21],⟨areaIndex (4,5,8),true,(47331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 285, 288, 15, 27],⟨areaIndex (1,2,7),true,(24719/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 285, 289, 324, 322, 60],⟨areaIndex (0,1,7),true,(60293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 283, 62, 7],⟨areaIndex (2,3,8),true,(7929/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 278, 280, 325, 1, 62],⟨areaIndex (0,1,8),true,(71189/500000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [65, 276] ⟨areaIndex (0,4,9),true,(352001/1000000)⟩, .regular ⟨.polynomial 32,[17, 282],⟨areaIndex (1,4,9),true,(706297/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(706297/1000000)⟩, ⟨areaIndex (0,4,9),true,(352001/1000000)⟩, ⟨areaIndex (0,1,8),true,(71189/500000)⟩,
   ⟨areaIndex (2,3,8),true,(7929/62500)⟩, ⟨areaIndex (0,1,7),true,(60293/500000)⟩, ⟨areaIndex (1,2,7),true,(24719/250000)⟩,
   ⟨areaIndex (4,5,8),true,(47331/500000)⟩, ⟨areaIndex (1,4,8),true,(157451/1000000)⟩, ⟨areaIndex (1,2,8),false,(152501/250000)⟩,
   ⟨areaIndex (4,7,9),false,(569977/1000000)⟩, ⟨areaIndex (3,5,7),false,(160607/250000)⟩, ⟨areaIndex (2,3,7),true,(17521/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[291, 19],⟨areaIndex (2,3,5),true,(697971/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 314, 304],⟨areaIndex (0,1,9),true,(153293/500000)⟩⟩,
   .regular ⟨.polynomial 36,[325, 16, 293],⟨areaIndex (0,2,8),true,(319141/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 300],⟨areaIndex (1,2,4),true,(369301/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 295],⟨areaIndex (1,2,8),true,(298323/1000000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 293],⟨areaIndex (1,3,4),true,(46171/125000)⟩⟩,
   .regular ⟨.polynomial 41,[313, 309, 19],⟨areaIndex (1,3,9),true,(156203/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 303, 295],⟨areaIndex (2,3,4),true,(9777/31250)⟩⟩,
   .regular ⟨.polynomial 44,[304, 24, 289],⟨areaIndex (2,4,9),true,(329789/1000000)⟩⟩, .regular ⟨.polynomial 45,[297, 28, 292],⟨areaIndex (3,4,7),true,(284121/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 291, 290],⟨areaIndex (4,5,9),true,(140331/500000)⟩⟩, .regular ⟨.polynomial 46,[294, 292, 26],⟨areaIndex (4,7,9),true,(19337/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(19337/62500)⟩, ⟨areaIndex (4,5,9),true,(140331/500000)⟩, ⟨areaIndex (3,4,7),true,(284121/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(329789/1000000)⟩, ⟨areaIndex (2,3,4),true,(9777/31250)⟩, ⟨areaIndex (1,3,9),true,(156203/500000)⟩,
   ⟨areaIndex (1,3,4),true,(46171/125000)⟩, ⟨areaIndex (1,2,8),true,(298323/1000000)⟩, ⟨areaIndex (1,2,4),true,(369301/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(319141/1000000)⟩, ⟨areaIndex (0,1,9),true,(153293/500000)⟩, ⟨areaIndex (2,3,5),true,(697971/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[339, 5, 10, 320, 279],⟨areaIndex (0,1,3),true,(11307/50000)⟩⟩, .regular ⟨.polynomial 56,[34, 304, 8, 307, 25],⟨areaIndex (1,2,7),true,(99099/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 308, 13, 311, 38],⟨areaIndex (2,3,7),true,(1753/12500)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 302, 25],⟨areaIndex (2,3,8),true,(25381/200000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 297, 16, 312, 41],⟨areaIndex (1,4,8),true,(78829/500000)⟩⟩, .regular ⟨.polynomial 57,[48, 298, 313, 6, 42],⟨areaIndex (4,5,8),true,(23679/250000)⟩⟩,
   .regular ⟨.polynomial 48,[345, 17, 54, 39, 288],⟨areaIndex (0,2,5),true,(5601/31250)⟩⟩, .regular ⟨.polynomial 9,[50, 326, 313, 13, 316, 327, 293],⟨areaIndex (4,5,7),true,(22487/125000)⟩⟩,
   .regular ⟨.polynomial 10,[314, 60, 311, 328, 50, 327, 294],⟨areaIndex (5,7,8),true,(141187/1000000)⟩⟩, .regular ⟨.polynomial 49,[57, 317, 308, 59, 339, 52, 41],⟨areaIndex (0,5,8),true,(155327/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 335, 53, 23, 316, 45],⟨areaIndex (0,4,7),true,(21221/125000)⟩⟩, .regular ⟨.polynomial 50,[17, 317, 13, 44, 330, 54, 254],⟨areaIndex (1,4,7),true,(89507/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(89507/500000)⟩, ⟨areaIndex (0,4,7),true,(21221/125000)⟩, ⟨areaIndex (0,5,8),true,(155327/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(141187/1000000)⟩, ⟨areaIndex (4,5,7),true,(22487/125000)⟩, ⟨areaIndex (0,2,5),true,(5601/31250)⟩,
   ⟨areaIndex (4,5,8),true,(23679/250000)⟩, ⟨areaIndex (1,4,8),true,(78829/500000)⟩, ⟨areaIndex (2,3,8),true,(25381/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1753/12500)⟩, ⟨areaIndex (1,2,7),true,(99099/1000000)⟩, ⟨areaIndex (0,1,3),true,(11307/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[62, 311, 320, 60, 21, 313, 255],⟨areaIndex (0,4,8),true,(1039/10000)⟩⟩, .regular ⟨.polynomial 12,[353, 310, 25, 343, 23, 313, 300],⟨areaIndex (1,3,8),true,(118977/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[334, 339, 62, 329, 353, 39, 53],⟨areaIndex (5,7,9),true,(8783/62500)⟩⟩, .regular ⟨.polynomial 59,[350, 4, 324],⟨areaIndex (0,2,4),true,(44471/125000)⟩⟩,
   .regular ⟨.polynomial 52,[346, 3, 316],⟨areaIndex (0,3,4),true,(2899/10000)⟩⟩, .regular ⟨.polynomial 53,[347, 7, 316],⟨areaIndex (0,3,5),true,(341327/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 337, 15],⟨areaIndex (1,2,3),true,(332339/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 328],⟨areaIndex (1,2,4),true,(371113/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 323],⟨areaIndex (1,2,8),true,(149273/500000)⟩⟩, .regular ⟨.polynomial 20,[17, 329, 321],⟨areaIndex (2,3,4),true,(62581/200000)⟩⟩,
   .regular ⟨.polynomial 21,[331, 328, 14],⟨areaIndex (2,4,5),true,(45737/125000)⟩⟩, .regular ⟨.polynomial 23,[329, 326, 14],⟨areaIndex (2,5,8),true,(327187/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(327187/1000000)⟩, ⟨areaIndex (2,4,5),true,(45737/125000)⟩, ⟨areaIndex (2,3,4),true,(62581/200000)⟩,
   ⟨areaIndex (1,2,8),true,(149273/500000)⟩, ⟨areaIndex (1,2,4),true,(371113/1000000)⟩, ⟨areaIndex (1,2,3),true,(332339/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(341327/1000000)⟩, ⟨areaIndex (0,3,4),true,(2899/10000)⟩, ⟨areaIndex (0,2,4),true,(44471/125000)⟩,
   ⟨areaIndex (5,7,9),true,(8783/62500)⟩, ⟨areaIndex (1,3,8),true,(118977/1000000)⟩, ⟨areaIndex (0,4,8),true,(1039/10000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[330, 326, 9],⟨areaIndex (2,5,9),true,(5102/15625)⟩⟩, .regular ⟨.polynomial 61,[19, 318, 317],⟨areaIndex (4,5,9),true,(70179/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(7101/10000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(38693/50000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(79263/125000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(670211/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(179821/250000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(10523/15625)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(332339/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(79263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[323, 336, 359, 369, 364, 30, 331],⟨areaIndex (3,7,8),true,(3927/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 335, 22, 365, 51, 354, 23],⟨areaIndex (1,7,8),true,(26663/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26663/250000)⟩, ⟨areaIndex (3,7,8),true,(3927/40000)⟩, ⟨areaIndex (2,3,4),false,(79263/125000)⟩,
   ⟨areaIndex (1,2,5),true,(332339/1000000)⟩, ⟨areaIndex (4,5,9),false,(10523/15625)⟩, ⟨areaIndex (2,5,9),false,(179821/250000)⟩,
   ⟨areaIndex (2,4,5),false,(670211/1000000)⟩, ⟨areaIndex (2,4,9),false,(79263/125000)⟩, ⟨areaIndex (0,3,4),false,(38693/50000)⟩,
   ⟨areaIndex (0,1,3),false,(7101/10000)⟩, ⟨areaIndex (4,5,9),true,(70179/250000)⟩, ⟨areaIndex (2,5,9),true,(5102/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 336, 23, 366, 46, 41, 48],⟨areaIndex (1,8,9),true,(355403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 337, 24, 367, 370, 348, 40],⟨areaIndex (2,8,9),true,(143809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 338, 25, 368, 363, 63, 38],⟨areaIndex (7,8,9),true,(12349/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[325, 36, 358, 37, 53, 48, 369],⟨areaIndex (0,7,8),true,(66641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 343, 4, 38, 45, 351, 337],⟨areaIndex (3,7,9),true,(2529/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[321, 334, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(590103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 348, 351, 20, 53],⟨areaIndex (2,3,7),true,(140271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 349, 352, 286, 344],⟨areaIndex (3,5,7),false,(642381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 350, 353, 15, 12],⟨areaIndex (4,7,9),false,(569453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 338, 7, 353, 330, 328],⟨areaIndex (1,2,8),false,(152477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 339, 8, 354, 26, 58],⟨areaIndex (1,4,8),true,(2469/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 340, 9, 355, 24, 21],⟨areaIndex (4,5,8),true,(47417/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47417/500000)⟩, ⟨areaIndex (1,4,8),true,(2469/15625)⟩, ⟨areaIndex (1,2,8),false,(152477/250000)⟩,
   ⟨areaIndex (4,7,9),false,(569453/1000000)⟩, ⟨areaIndex (3,5,7),false,(642381/1000000)⟩, ⟨areaIndex (2,3,7),true,(140271/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(590103/1000000)⟩, ⟨areaIndex (3,7,9),true,(2529/20000)⟩, ⟨areaIndex (0,7,8),true,(66641/500000)⟩,
   ⟨areaIndex (7,8,9),true,(12349/100000)⟩, ⟨areaIndex (2,8,9),true,(143809/1000000)⟩, ⟨areaIndex (1,8,9),true,(355403/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 351, 354, 15, 27],⟨areaIndex (1,2,7),true,(99427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 351, 355, 390, 388, 59],⟨areaIndex (0,1,7),true,(24123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 349, 61, 7],⟨areaIndex (2,3,8),true,(63489/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 344, 346, 391, 1, 61],⟨areaIndex (0,1,8),true,(14243/100000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 342] ⟨areaIndex (0,4,9),true,(352237/1000000)⟩, .regular ⟨.polynomial 32,[17, 348],⟨areaIndex (1,4,9),true,(353251/500000)⟩⟩,
   .regular ⟨.polynomial 33,[357, 19],⟨areaIndex (2,3,5),true,(27921/40000)⟩⟩, .regular ⟨.polynomial 34,[5, 380, 370],⟨areaIndex (0,1,9),true,(61323/200000)⟩⟩,
   .regular ⟨.polynomial 36,[391, 16, 359],⟨areaIndex (0,2,8),true,(159641/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 366],⟨areaIndex (1,2,4),true,(371441/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 361],⟨areaIndex (1,2,8),true,(299079/1000000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 359],⟨areaIndex (1,3,4),true,(369993/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(369993/1000000)⟩, ⟨areaIndex (1,2,8),true,(299079/1000000)⟩, ⟨areaIndex (1,2,4),true,(371441/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(159641/500000)⟩, ⟨areaIndex (0,1,9),true,(61323/200000)⟩, ⟨areaIndex (2,3,5),true,(27921/40000)⟩,
   ⟨areaIndex (1,4,9),true,(353251/500000)⟩, ⟨areaIndex (0,4,9),true,(352237/1000000)⟩, ⟨areaIndex (0,1,8),true,(14243/100000)⟩,
   ⟨areaIndex (2,3,8),true,(63489/500000)⟩, ⟨areaIndex (0,1,7),true,(24123/200000)⟩, ⟨areaIndex (1,2,7),true,(99427/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[379, 375, 19],⟨areaIndex (1,3,9),true,(6249/20000)⟩⟩, .regular ⟨.polynomial 42,[10, 369, 361],⟨areaIndex (2,3,4),true,(156489/500000)⟩⟩,
   .regular ⟨.polynomial 44,[370, 24, 355],⟨areaIndex (2,4,9),true,(329809/1000000)⟩⟩, .regular ⟨.polynomial 45,[363, 28, 358],⟨areaIndex (3,4,7),true,(11367/40000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 357, 356],⟨areaIndex (4,5,9),true,(140417/500000)⟩⟩, .regular ⟨.polynomial 46,[360, 358, 26],⟨areaIndex (4,7,9),true,(30949/100000)⟩⟩,
   .regular ⟨.polynomial 2,[405, 5, 10, 386, 345],⟨areaIndex (0,1,3),true,(226163/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 370, 8, 373, 25],⟨areaIndex (1,2,7),true,(99511/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 374, 13, 377, 38],⟨areaIndex (2,3,7),true,(140289/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 368, 25],⟨areaIndex (2,3,8),true,(126989/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 363, 16, 378, 41],⟨areaIndex (1,4,8),true,(31619/200000)⟩⟩, .regular ⟨.polynomial 57,[48, 364, 379, 6, 42],⟨areaIndex (4,5,8),true,(94851/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94851/1000000)⟩, ⟨areaIndex (1,4,8),true,(31619/200000)⟩, ⟨areaIndex (2,3,8),true,(126989/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(140289/1000000)⟩, ⟨areaIndex (1,2,7),true,(99511/1000000)⟩, ⟨areaIndex (0,1,3),true,(226163/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(30949/100000)⟩, ⟨areaIndex (4,5,9),true,(140417/500000)⟩, ⟨areaIndex (3,4,7),true,(11367/40000)⟩,
   ⟨areaIndex (2,4,9),true,(329809/1000000)⟩, ⟨areaIndex (2,3,4),true,(156489/500000)⟩, ⟨areaIndex (1,3,9),true,(6249/20000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[411, 17, 54, 39, 354],⟨areaIndex (0,2,5),true,(563/3125)⟩⟩, .regular ⟨.polynomial 9,[50, 392, 379, 13, 382, 393, 359],⟨areaIndex (4,5,7),true,(18003/100000)⟩⟩,
   .regular ⟨.polynomial 10,[380, 60, 377, 394, 50, 393, 360],⟨areaIndex (5,7,8),true,(28241/200000)⟩⟩, .regular ⟨.polynomial 49,[57, 383, 374, 59, 405, 52, 41],⟨areaIndex (0,5,8),true,(77951/500000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 401, 53, 23, 382, 45],⟨areaIndex (0,4,7),true,(170369/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 383, 13, 44, 396, 54, 320],⟨areaIndex (1,4,7),true,(179581/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[62, 377, 386, 60, 21, 379, 321],⟨areaIndex (0,4,8),true,(20843/200000)⟩⟩, .regular ⟨.polynomial 12,[419, 376, 25, 409, 23, 379, 366],⟨areaIndex (1,3,8),true,(59501/500000)⟩⟩,
   .regular ⟨.polynomial 13,[400, 405, 62, 395, 419, 39, 53],⟨areaIndex (5,7,9),true,(70417/500000)⟩⟩, .regular ⟨.polynomial 59,[416, 4, 390],⟨areaIndex (0,2,4),true,(356369/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[412, 3, 382],⟨areaIndex (0,3,4),true,(58043/200000)⟩⟩, .regular ⟨.polynomial 53,[413, 7, 382],⟨areaIndex (0,3,5),true,(170951/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(170951/500000)⟩, ⟨areaIndex (0,3,4),true,(58043/200000)⟩, ⟨areaIndex (0,2,4),true,(356369/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(70417/500000)⟩, ⟨areaIndex (1,3,8),true,(59501/500000)⟩, ⟨areaIndex (0,4,8),true,(20843/200000)⟩,
   ⟨areaIndex (1,4,7),true,(179581/1000000)⟩, ⟨areaIndex (0,4,7),true,(170369/1000000)⟩, ⟨areaIndex (0,5,8),true,(77951/500000)⟩,
   ⟨areaIndex (5,7,8),true,(28241/200000)⟩, ⟨areaIndex (4,5,7),true,(18003/100000)⟩, ⟨areaIndex (0,2,5),true,(563/3125)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 15,[16, 403, 15],⟨areaIndex (1,2,3),true,(208/625)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 394],⟨areaIndex (1,2,4),true,(93023/250000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 389],⟨areaIndex (1,2,8),true,(299163/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 395, 387],⟨areaIndex (2,3,4),true,(312989/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[397, 394, 14],⟨areaIndex (2,4,5),true,(36603/100000)⟩⟩, .regular ⟨.polynomial 23,[395, 392, 14],⟨areaIndex (2,5,8),true,(65441/200000)⟩⟩,
   .regular ⟨.polynomial 24,[396, 392, 9],⟨areaIndex (2,5,9),true,(163417/500000)⟩⟩, .regular ⟨.polynomial 61,[19, 384, 383],⟨areaIndex (4,5,9),true,(280851/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(141957/200000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(773837/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(63397/100000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(670191/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(670191/1000000)⟩, ⟨areaIndex (2,4,9),false,(63397/100000)⟩, ⟨areaIndex (0,3,4),false,(773837/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(141957/200000)⟩, ⟨areaIndex (4,5,9),true,(280851/1000000)⟩, ⟨areaIndex (2,5,9),true,(163417/500000)⟩,
   ⟨areaIndex (2,5,8),true,(65441/200000)⟩, ⟨areaIndex (2,4,5),true,(36603/100000)⟩, ⟨areaIndex (2,3,4),true,(312989/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(299163/1000000)⟩, ⟨areaIndex (1,2,4),true,(93023/250000)⟩, ⟨areaIndex (1,2,3),true,(208/625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(719149/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(336583/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(208/625)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(63397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[389, 402, 425, 435, 430, 30, 397],⟨areaIndex (3,7,8),true,(24547/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 401, 22, 431, 51, 420, 23],⟨areaIndex (1,7,8),true,(26681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 402, 23, 432, 46, 41, 48],⟨areaIndex (1,8,9),true,(355459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 403, 24, 433, 436, 414, 40],⟨areaIndex (2,8,9),true,(143813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 404, 25, 434, 429, 63, 38],⟨areaIndex (7,8,9),true,(61761/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[391, 36, 424, 37, 53, 48, 435],⟨areaIndex (0,7,8),true,(26663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 409, 4, 38, 45, 417, 403],⟨areaIndex (3,7,9),true,(63231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[387, 400, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(589977/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(589977/1000000)⟩, ⟨areaIndex (3,7,9),true,(63231/500000)⟩, ⟨areaIndex (0,7,8),true,(26663/200000)⟩,
   ⟨areaIndex (7,8,9),true,(61761/500000)⟩, ⟨areaIndex (2,8,9),true,(143813/1000000)⟩, ⟨areaIndex (1,8,9),true,(355459/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26681/250000)⟩, ⟨areaIndex (3,7,8),true,(24547/250000)⟩, ⟨areaIndex (2,3,4),false,(63397/100000)⟩,
   ⟨areaIndex (1,2,5),true,(208/625)⟩, ⟨areaIndex (4,5,9),false,(336583/500000)⟩, ⟨areaIndex (2,5,9),false,(719149/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 414, 417, 20, 53],⟨areaIndex (2,3,7),true,(70147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 415, 418, 352, 410],⟨areaIndex (3,5,7),false,(642373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 416, 419, 15, 12],⟨areaIndex (4,7,9),false,(22769/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 404, 7, 419, 396, 394],⟨areaIndex (1,2,8),false,(304937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 405, 8, 420, 26, 58],⟨areaIndex (1,4,8),true,(158223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 406, 9, 421, 24, 21],⟨areaIndex (4,5,8),true,(94893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 417, 420, 15, 27],⟨areaIndex (1,2,7),true,(49809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 417, 421, 456, 454, 59],⟨areaIndex (0,1,7),true,(7539/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 415, 61, 7],⟨areaIndex (2,3,8),true,(25401/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 410, 412, 457, 1, 61],⟨areaIndex (0,1,8),true,(2849/20000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 408] ⟨areaIndex (0,4,9),true,(17617/50000)⟩, .regular ⟨.polynomial 32,[17, 414],⟨areaIndex (1,4,9),true,(353287/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(353287/500000)⟩, ⟨areaIndex (0,4,9),true,(17617/50000)⟩, ⟨areaIndex (0,1,8),true,(2849/20000)⟩,
   ⟨areaIndex (2,3,8),true,(25401/200000)⟩, ⟨areaIndex (0,1,7),true,(7539/62500)⟩, ⟨areaIndex (1,2,7),true,(49809/500000)⟩,
   ⟨areaIndex (4,5,8),true,(94893/1000000)⟩, ⟨areaIndex (1,4,8),true,(158223/1000000)⟩, ⟨areaIndex (1,2,8),false,(304937/500000)⟩,
   ⟨areaIndex (4,7,9),false,(22769/40000)⟩, ⟨areaIndex (3,5,7),false,(642373/1000000)⟩, ⟨areaIndex (2,3,7),true,(70147/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[423, 19],⟨areaIndex (2,3,5),true,(349019/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 446, 436],⟨areaIndex (0,1,9),true,(4791/15625)⟩⟩,
   .regular ⟨.polynomial 36,[457, 16, 425],⟨areaIndex (0,2,8),true,(63863/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 432],⟨areaIndex (1,2,4),true,(372199/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 427],⟨areaIndex (1,2,8),true,(149671/500000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 425],⟨areaIndex (1,3,4),true,(14809/40000)⟩⟩,
   .regular ⟨.polynomial 41,[445, 441, 19],⟨areaIndex (1,3,9),true,(156231/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 435, 427],⟨areaIndex (2,3,4),true,(62601/200000)⟩⟩,
   .regular ⟨.polynomial 44,[436, 24, 421],⟨areaIndex (2,4,9),true,(329813/1000000)⟩⟩, .regular ⟨.polynomial 45,[429, 28, 424],⟨areaIndex (3,4,7),true,(71047/250000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 423, 422],⟨areaIndex (4,5,9),true,(280893/1000000)⟩⟩, .regular ⟨.polynomial 46,[426, 424, 26],⟨areaIndex (4,7,9),true,(154761/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(154761/500000)⟩, ⟨areaIndex (4,5,9),true,(280893/1000000)⟩, ⟨areaIndex (3,4,7),true,(71047/250000)⟩,
   ⟨areaIndex (2,4,9),true,(329813/1000000)⟩, ⟨areaIndex (2,3,4),true,(62601/200000)⟩, ⟨areaIndex (1,3,9),true,(156231/500000)⟩,
   ⟨areaIndex (1,3,4),true,(14809/40000)⟩, ⟨areaIndex (1,2,8),true,(149671/500000)⟩, ⟨areaIndex (1,2,4),true,(372199/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63863/200000)⟩, ⟨areaIndex (0,1,9),true,(4791/15625)⟩, ⟨areaIndex (2,3,5),true,(349019/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 2,[471, 5, 10, 452, 411],⟨areaIndex (0,1,3),true,(22617/100000)⟩⟩, .regular ⟨.polynomial 56,[34, 436, 8, 439, 25],⟨areaIndex (1,2,7),true,(49823/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 440, 13, 443, 38],⟨areaIndex (2,3,7),true,(70149/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 434, 25],⟨areaIndex (2,3,8),true,(3969/31250)⟩⟩,
   .regular ⟨.polynomial 6,[12, 429, 16, 444, 41],⟨areaIndex (1,4,8),true,(633/4000)⟩⟩, .regular ⟨.polynomial 57,[48, 430, 445, 6, 42],⟨areaIndex (4,5,8),true,(949/10000)⟩⟩,
   .regular ⟨.polynomial 48,[477, 17, 54, 39, 420],⟨areaIndex (0,2,5),true,(90257/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 458, 445, 13, 448, 459, 425],⟨areaIndex (4,5,7),true,(180079/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[446, 60, 443, 460, 50, 459, 426],⟨areaIndex (5,7,8),true,(141211/1000000)⟩⟩, .regular ⟨.polynomial 49,[57, 449, 440, 59, 471, 52, 41],⟨areaIndex (0,5,8),true,(156127/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 467, 53, 23, 448, 45],⟨areaIndex (0,4,7),true,(5331/31250)⟩⟩, .regular ⟨.polynomial 50,[17, 449, 13, 44, 462, 54, 386],⟨areaIndex (1,4,7),true,(179767/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(179767/1000000)⟩, ⟨areaIndex (0,4,7),true,(5331/31250)⟩, ⟨areaIndex (0,5,8),true,(156127/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(141211/1000000)⟩, ⟨areaIndex (4,5,7),true,(180079/1000000)⟩, ⟨areaIndex (0,2,5),true,(90257/500000)⟩,
   ⟨areaIndex (4,5,8),true,(949/10000)⟩, ⟨areaIndex (1,4,8),true,(633/4000)⟩, ⟨areaIndex (2,3,8),true,(3969/31250)⟩,
   ⟨areaIndex (2,3,7),true,(70149/500000)⟩, ⟨areaIndex (1,2,7),true,(49823/500000)⟩, ⟨areaIndex (0,1,3),true,(22617/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[62, 443, 452, 60, 21, 445, 387],⟨areaIndex (0,4,8),true,(104339/1000000)⟩⟩, .regular ⟨.polynomial 12,[485, 442, 25, 475, 23, 445, 432],⟨areaIndex (1,3,8),true,(119011/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[466, 471, 62, 461, 485, 39, 53],⟨areaIndex (5,7,9),true,(70487/500000)⟩⟩, .regular ⟨.polynomial 59,[482, 4, 456],⟨areaIndex (0,2,4),true,(22287/62500)⟩⟩,
   .regular ⟨.polynomial 52,[478, 3, 448],⟨areaIndex (0,3,4),true,(290339/1000000)⟩⟩, .regular ⟨.polynomial 53,[479, 7, 448],⟨areaIndex (0,3,5),true,(342127/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 469, 15],⟨areaIndex (1,2,3),true,(20809/62500)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 460],⟨areaIndex (1,2,4),true,(372413/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 455],⟨areaIndex (1,2,8),true,(29937/100000)⟩⟩, .regular ⟨.polynomial 20,[17, 461, 453],⟨areaIndex (2,3,4),true,(19563/62500)⟩⟩,
   .regular ⟨.polynomial 21,[463, 460, 14],⟨areaIndex (2,4,5),true,(366079/1000000)⟩⟩, .regular ⟨.polynomial 23,[461, 458, 14],⟨areaIndex (2,5,8),true,(327211/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(327211/1000000)⟩, ⟨areaIndex (2,4,5),true,(366079/1000000)⟩, ⟨areaIndex (2,3,4),true,(19563/62500)⟩,
   ⟨areaIndex (1,2,8),true,(29937/100000)⟩, ⟨areaIndex (1,2,4),true,(372413/1000000)⟩, ⟨areaIndex (1,2,3),true,(20809/62500)⟩,
   ⟨areaIndex (0,3,5),true,(342127/1000000)⟩, ⟨areaIndex (0,3,4),true,(290339/1000000)⟩, ⟨areaIndex (0,2,4),true,(22287/62500)⟩,
   ⟨areaIndex (5,7,9),true,(70487/500000)⟩, ⟨areaIndex (1,3,8),true,(119011/1000000)⟩, ⟨areaIndex (0,4,8),true,(104339/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[462, 458, 9],⟨areaIndex (2,5,9),true,(163487/500000)⟩⟩, .regular ⟨.polynomial 61,[19, 450, 449],⟨areaIndex (4,5,9),true,(2809/10000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(709661/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(77383/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(633921/1000000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(670187/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(7191/10000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(336513/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(20809/62500)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(633921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[455, 468, 491, 501, 496, 30, 463],⟨areaIndex (3,7,8),true,(9819/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 467, 22, 497, 51, 486, 23],⟨areaIndex (1,7,8),true,(106747/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106747/1000000)⟩, ⟨areaIndex (3,7,8),true,(9819/100000)⟩, ⟨areaIndex (2,3,4),false,(633921/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20809/62500)⟩, ⟨areaIndex (4,5,9),false,(336513/500000)⟩, ⟨areaIndex (2,5,9),false,(7191/10000)⟩,
   ⟨areaIndex (2,4,5),false,(670187/1000000)⟩, ⟨areaIndex (2,4,9),false,(633921/1000000)⟩, ⟨areaIndex (0,3,4),false,(77383/100000)⟩,
   ⟨areaIndex (0,1,3),false,(709661/1000000)⟩, ⟨areaIndex (4,5,9),true,(2809/10000)⟩, ⟨areaIndex (2,5,9),true,(163487/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 468, 23, 498, 46, 41, 48],⟨areaIndex (1,8,9),true,(355477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 469, 24, 499, 502, 480, 40],⟨areaIndex (2,8,9),true,(71907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 470, 25, 500, 495, 63, 38],⟨areaIndex (7,8,9),true,(123533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[457, 36, 490, 37, 53, 48, 501],⟨areaIndex (0,7,8),true,(33331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 475, 4, 38, 45, 483, 469],⟨areaIndex (3,7,9),true,(25293/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[453, 466, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(117987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 480, 483, 20, 53],⟨areaIndex (2,3,7),true,(1403/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 481, 484, 418, 476],⟨areaIndex (3,5,7),false,(642371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 482, 485, 15, 12],⟨areaIndex (4,7,9),false,(4553/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 470, 7, 485, 462, 460],⟨areaIndex (1,2,8),false,(609861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 471, 8, 486, 26, 58],⟨areaIndex (1,4,8),true,(158293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 472, 9, 487, 24, 21],⟨areaIndex (4,5,8),true,(18983/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(18983/200000)⟩, ⟨areaIndex (1,4,8),true,(158293/1000000)⟩, ⟨areaIndex (1,2,8),false,(609861/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(4553/8000)⟩, ⟨areaIndex (3,5,7),false,(642371/1000000)⟩, ⟨areaIndex (2,3,7),true,(1403/10000)⟩,
   ⟨areaIndex (2,5,8),false,(117987/200000)⟩, ⟨areaIndex (3,7,9),true,(25293/200000)⟩, ⟨areaIndex (0,7,8),true,(33331/250000)⟩,
   ⟨areaIndex (7,8,9),true,(123533/1000000)⟩, ⟨areaIndex (2,8,9),true,(71907/500000)⟩, ⟨areaIndex (1,8,9),true,(355477/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 483, 486, 15, 27],⟨areaIndex (1,2,7),true,(623/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 483, 487, 522, 520, 59],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 481, 61, 7],⟨areaIndex (2,3,8),true,(127011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 476, 478, 523, 1, 61],⟨areaIndex (0,1,8),true,(142459/1000000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 474] ⟨areaIndex (0,4,9),true,(44047/125000)⟩, .regular ⟨.polynomial 32,[17, 480],⟨areaIndex (1,4,9),true,(706597/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[489, 19],⟨areaIndex (2,3,5),true,(17451/25000)⟩⟩, .regular ⟨.polynomial 34,[5, 512, 502],⟨areaIndex (0,1,9),true,(306627/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[523, 16, 491],⟨areaIndex (0,2,8),true,(79831/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 498],⟨areaIndex (1,2,4),true,(372447/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 493],⟨areaIndex (1,2,8),true,(299427/1000000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 491],⟨areaIndex (1,3,4),true,(5786/15625)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(5786/15625)⟩, ⟨areaIndex (1,2,8),true,(299427/1000000)⟩, ⟨areaIndex (1,2,4),true,(372447/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(79831/250000)⟩, ⟨areaIndex (0,1,9),true,(306627/1000000)⟩, ⟨areaIndex (2,3,5),true,(17451/25000)⟩,
   ⟨areaIndex (1,4,9),true,(706597/1000000)⟩, ⟨areaIndex (0,4,9),true,(44047/125000)⟩, ⟨areaIndex (0,1,8),true,(142459/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(127011/1000000)⟩, ⟨areaIndex (0,1,7),true,(120627/1000000)⟩, ⟨areaIndex (1,2,7),true,(623/6250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 41,[511, 507, 19],⟨areaIndex (1,3,9),true,(62493/200000)⟩⟩, .regular ⟨.polynomial 44,[501, 23, 486],⟨areaIndex (2,4,9),true,(164907/500000)⟩⟩,
   .regular ⟨.polynomial 45,[494, 27, 489],⟨areaIndex (3,4,7),true,(28419/100000)⟩⟩, .regular ⟨.polynomial 55,[15, 488, 487],⟨areaIndex (4,5,9),true,(56183/200000)⟩⟩,
   .regular ⟨.polynomial 46,[491, 489, 25],⟨areaIndex (4,7,9),true,(309533/1000000)⟩⟩, .regular ⟨.polynomial 2,[536, 4, 9, 517, 476],⟨areaIndex (0,1,3),true,(56543/250000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 501, 7, 504, 24],⟨areaIndex (1,2,7),true,(99689/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 492, 13, 507, 38],⟨areaIndex (1,4,8),true,(79151/500000)⟩⟩,
   .regular ⟨.polynomial 57,[45, 493, 508, 4, 39],⟨areaIndex (4,5,8),true,(94917/1000000)⟩⟩, .regular ⟨.polynomial 48,[540, 14, 51, 36, 483],⟨areaIndex (0,2,5),true,(180639/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 521, 508, 10, 511, 522, 488],⟨areaIndex (4,5,7),true,(2814/15625)⟩⟩, .regular ⟨.polynomial 10,[509, 57, 506, 523, 47, 522, 489],⟨areaIndex (5,7,8),true,(141213/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(141213/1000000)⟩, ⟨areaIndex (4,5,7),true,(2814/15625)⟩, ⟨areaIndex (0,2,5),true,(180639/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(94917/1000000)⟩, ⟨areaIndex (1,4,8),true,(79151/500000)⟩, ⟨areaIndex (1,2,7),true,(99689/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(56543/250000)⟩, ⟨areaIndex (4,7,9),true,(309533/1000000)⟩, ⟨areaIndex (4,5,9),true,(56183/200000)⟩,
   ⟨areaIndex (3,4,7),true,(28419/100000)⟩, ⟨areaIndex (2,4,9),true,(164907/500000)⟩, ⟨areaIndex (1,3,9),true,(62493/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[54, 512, 503, 56, 534, 49, 38],⟨areaIndex (0,5,8),true,(39053/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 3, 530, 50, 20, 511, 42],⟨areaIndex (0,4,7),true,(170671/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 512, 11, 41, 525, 51, 449],⟨areaIndex (1,4,7),true,(89913/500000)⟩⟩, .regular ⟨.polynomial 51,[59, 506, 515, 57, 18, 508, 450],⟨areaIndex (0,4,8),true,(20877/200000)⟩⟩,
   .regular ⟨.polynomial 12,[548, 505, 22, 538, 20, 508, 495],⟨areaIndex (1,3,8),true,(59507/500000)⟩⟩, .regular ⟨.polynomial 13,[529, 534, 59, 524, 548, 36, 50],⟨areaIndex (5,7,9),true,(35257/250000)⟩⟩,
   .regular ⟨.polynomial 59,[545, 4, 519],⟨areaIndex (0,2,4),true,(356671/1000000)⟩⟩, .regular ⟨.polynomial 52,[541, 3, 511],⟨areaIndex (0,3,4),true,(58077/200000)⟩⟩,
   .regular ⟨.polynomial 53,[542, 7, 511],⟨areaIndex (0,3,5),true,(85553/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 532, 38],⟨areaIndex (1,2,3),true,(332989/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 7, 523],⟨areaIndex (1,2,4),true,(74503/200000)⟩⟩, .regular ⟨.polynomial 60,[16, 47, 518],⟨areaIndex (1,2,8),true,(74859/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(74859/250000)⟩, ⟨areaIndex (1,2,4),true,(74503/200000)⟩, ⟨areaIndex (1,2,3),true,(332989/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(85553/250000)⟩, ⟨areaIndex (0,3,4),true,(58077/200000)⟩, ⟨areaIndex (0,2,4),true,(356671/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(35257/250000)⟩, ⟨areaIndex (1,3,8),true,(59507/500000)⟩, ⟨areaIndex (0,4,8),true,(20877/200000)⟩,
   ⟨areaIndex (1,4,7),true,(89913/500000)⟩, ⟨areaIndex (0,4,7),true,(170671/1000000)⟩, ⟨areaIndex (0,5,8),true,(39053/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 21,[525, 522, 13],⟨areaIndex (2,4,5),true,(22881/62500)⟩⟩, .regular ⟨.polynomial 23,[523, 520, 13],⟨areaIndex (2,5,8),true,(327213/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[524, 520, 8],⟨areaIndex (2,5,9),true,(81757/250000)⟩⟩, .regular ⟨.polynomial 61,[18, 512, 511],⟨areaIndex (4,5,9),true,(280917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(141923/200000)⟩⟩, .regular ⟨.polynomial 25,[23],⟨areaIndex (0,3,4),false,(193457/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(39619/62500)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (2,4,5),false,(335093/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(719083/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(168243/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (1,2,5),true,(332989/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(39619/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(39619/62500)⟩, ⟨areaIndex (1,2,5),true,(332989/1000000)⟩, ⟨areaIndex (4,5,9),false,(168243/250000)⟩,
   ⟨areaIndex (2,5,9),false,(719083/1000000)⟩, ⟨areaIndex (2,4,5),false,(335093/500000)⟩, ⟨areaIndex (2,4,9),false,(39619/62500)⟩,
   ⟨areaIndex (0,3,4),false,(193457/250000)⟩, ⟨areaIndex (0,1,3),false,(141923/200000)⟩, ⟨areaIndex (4,5,9),true,(280917/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(81757/250000)⟩, ⟨areaIndex (2,5,8),true,(327213/1000000)⟩, ⟨areaIndex (2,4,5),true,(22881/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[517, 530, 553, 563, 558, 45, 525],⟨areaIndex (3,7,8),true,(98191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 529, 21, 559, 47, 548, 22],⟨areaIndex (1,7,8),true,(21351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 530, 22, 560, 42, 37, 44],⟨areaIndex (1,8,9),true,(355483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 531, 23, 561, 556, 58, 34],⟨areaIndex (7,8,9),true,(123537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[518, 57, 551, 33, 48, 43, 562],⟨areaIndex (0,7,8),true,(133327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[55, 536, 3, 34, 40, 544, 530],⟨areaIndex (3,7,9),true,(126467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[514, 527, 3, 34, 7, 10, 9],⟨areaIndex (2,5,8),false,(589921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[11, 32, 541, 544, 12, 9],⟨areaIndex (4,7,9),false,(569087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[13, 529, 66, 544, 21, 50],⟨areaIndex (1,4,8),true,(39579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[14, 530, 67, 545, 20, 17],⟨areaIndex (4,5,8),true,(94923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 34, 541, 544, 11, 22],⟨areaIndex (1,2,7),true,(997/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[14, 29, 541, 545, 580, 578, 51],⟨areaIndex (0,1,7),true,(30157/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30157/250000)⟩, ⟨areaIndex (1,2,7),true,(997/10000)⟩, ⟨areaIndex (4,5,8),true,(94923/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39579/250000)⟩, ⟨areaIndex (4,7,9),false,(569087/1000000)⟩, ⟨areaIndex (2,5,8),false,(589921/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126467/1000000)⟩, ⟨areaIndex (0,7,8),true,(133327/1000000)⟩, ⟨areaIndex (7,8,9),true,(123537/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(355483/1000000)⟩, ⟨areaIndex (1,7,8),true,(21351/200000)⟩, ⟨areaIndex (3,7,8),true,(98191/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[64, 36, 11, 539, 53, 65],⟨areaIndex (2,3,8),true,(31753/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[5, 9, 534, 536, 581, 1, 53],⟨areaIndex (0,1,8),true,(142461/1000000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [56, 532] ⟨areaIndex (0,4,9),true,(352387/1000000)⟩, .regular ⟨.polynomial 32,[13, 538],⟨areaIndex (1,4,9),true,(141321/200000)⟩⟩,
   .regular ⟨.polynomial 33,[547, 15],⟨areaIndex (2,3,5),true,(698041/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 570, 560],⟨areaIndex (0,1,9),true,(76657/250000)⟩⟩,
   .regular ⟨.polynomial 36,[581, 13, 549],⟨areaIndex (0,2,8),true,(319327/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 40, 556],⟨areaIndex (1,2,4),true,(186263/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 18, 551],⟨areaIndex (1,2,8),true,(59891/200000)⟩⟩, .regular ⟨.polynomial 40,[40, 12, 549],⟨areaIndex (1,3,4),true,(37033/100000)⟩⟩,
   .regular ⟨.polynomial 41,[569, 565, 16],⟨areaIndex (1,3,9),true,(312467/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 559, 551],⟨areaIndex (2,3,4),true,(78253/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78253/250000)⟩, ⟨areaIndex (1,3,9),true,(312467/1000000)⟩, ⟨areaIndex (1,3,4),true,(37033/100000)⟩,
   ⟨areaIndex (1,2,8),true,(59891/200000)⟩, ⟨areaIndex (1,2,4),true,(186263/500000)⟩, ⟨areaIndex (0,2,8),true,(319327/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(76657/250000)⟩, ⟨areaIndex (2,3,5),true,(698041/1000000)⟩, ⟨areaIndex (1,4,9),true,(141321/200000)⟩,
   ⟨areaIndex (0,4,9),true,(352387/1000000)⟩, ⟨areaIndex (0,1,8),true,(142461/1000000)⟩, ⟨areaIndex (2,3,8),true,(31753/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 45,[552, 23, 547],⟨areaIndex (3,4,7),true,(284191/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 546, 545],⟨areaIndex (4,5,9),true,(280923/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[549, 547, 22],⟨areaIndex (4,7,9),true,(309537/1000000)⟩⟩, .regular ⟨.polynomial 2,[594, 4, 9, 575, 534],⟨areaIndex (0,1,3),true,(226173/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 559, 7, 562, 21],⟨areaIndex (1,2,7),true,(99703/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 563, 12, 566, 33],⟨areaIndex (2,3,7),true,(140301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 551, 14, 566, 35],⟨areaIndex (1,4,8),true,(158319/1000000)⟩⟩, .regular ⟨.polynomial 57,[42, 552, 567, 5, 36],⟨areaIndex (4,5,8),true,(23731/250000)⟩⟩,
   .regular ⟨.polynomial 48,[599, 15, 47, 33, 542],⟨areaIndex (0,2,5),true,(180683/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 580, 567, 11, 570, 581, 547],⟨areaIndex (4,5,7),true,(90051/500000)⟩⟩,
   .regular ⟨.polynomial 10,[568, 53, 565, 582, 44, 581, 548],⟨areaIndex (5,7,8),true,(70607/500000)⟩⟩, .regular ⟨.polynomial 49,[50, 571, 562, 52, 593, 46, 35],⟨areaIndex (0,5,8),true,(78121/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(78121/500000)⟩, ⟨areaIndex (5,7,8),true,(70607/500000)⟩, ⟨areaIndex (4,5,7),true,(90051/500000)⟩,
   ⟨areaIndex (0,2,5),true,(180683/1000000)⟩, ⟨areaIndex (4,5,8),true,(23731/250000)⟩, ⟨areaIndex (1,4,8),true,(158319/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(140301/1000000)⟩, ⟨areaIndex (1,2,7),true,(99703/1000000)⟩, ⟨areaIndex (0,1,3),true,(226173/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(309537/1000000)⟩, ⟨areaIndex (4,5,9),true,(280923/1000000)⟩, ⟨areaIndex (3,4,7),true,(284191/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 58,[9, 3, 589, 47, 21, 570, 39],⟨areaIndex (0,4,7),true,(170699/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 571, 12, 38, 584, 48, 508],⟨areaIndex (1,4,7),true,(35969/200000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 565, 574, 53, 19, 567, 509],⟨areaIndex (0,4,8),true,(104403/1000000)⟩⟩, .regular ⟨.polynomial 12,[607, 564, 23, 597, 21, 567, 554],⟨areaIndex (1,3,8),true,(23803/200000)⟩⟩,
   .regular ⟨.polynomial 13,[588, 593, 55, 583, 607, 34, 47],⟨areaIndex (5,7,9),true,(141049/1000000)⟩⟩, .regular ⟨.polynomial 59,[604, 4, 578],⟨areaIndex (0,2,4),true,(356699/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[600, 6, 569],⟨areaIndex (0,3,5),true,(171121/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 590, 13],⟨areaIndex (1,2,3),true,(83251/250000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 6, 581],⟨areaIndex (1,2,4),true,(93137/250000)⟩⟩, .regular ⟨.polynomial 60,[16, 43, 576],⟨areaIndex (1,2,8),true,(149729/500000)⟩⟩,
   .regular ⟨.polynomial 21,[583, 580, 12],⟨areaIndex (2,4,5),true,(183051/500000)⟩⟩, .regular ⟨.polynomial 61,[15, 568, 567],⟨areaIndex (4,5,9),true,(70231/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(70231/250000)⟩, ⟨areaIndex (2,4,5),true,(183051/500000)⟩, ⟨areaIndex (1,2,8),true,(149729/500000)⟩,
   ⟨areaIndex (1,2,4),true,(93137/250000)⟩, ⟨areaIndex (1,2,3),true,(83251/250000)⟩, ⟨areaIndex (0,3,5),true,(171121/500000)⟩,
   ⟨areaIndex (0,2,4),true,(356699/1000000)⟩, ⟨areaIndex (5,7,9),true,(141049/1000000)⟩, ⟨areaIndex (1,3,8),true,(23803/200000)⟩,
   ⟨areaIndex (0,4,8),true,(104403/1000000)⟩, ⟨areaIndex (1,4,7),true,(35969/200000)⟩, ⟨areaIndex (0,4,7),true,(170699/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 25,[20],⟨areaIndex (0,3,4),false,(773827/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(316949/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(179769/250000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (1,2,5),true,(83251/250000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(316949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[4, 581, 14, 611, 41, 600, 15],⟨areaIndex (1,7,8),true,(106757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[5, 582, 15, 612, 36, 31, 38],⟨areaIndex (1,8,9),true,(71097/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[569, 25, 602, 26, 41, 36, 613],⟨areaIndex (0,7,8),true,(8333/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[564, 577, 1, 25, 4, 60, 5],⟨areaIndex (2,5,8),false,(147479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[7, 578, 115, 593, 12, 41],⟨areaIndex (1,4,8),true,(158323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[8, 579, 116, 594, 11, 10],⟨areaIndex (4,5,8),true,(47463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 24, 590, 593, 7, 13],⟨areaIndex (1,2,7),true,(99707/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99707/1000000)⟩, ⟨areaIndex (4,5,8),true,(47463/500000)⟩, ⟨areaIndex (1,4,8),true,(158323/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(147479/250000)⟩, ⟨areaIndex (0,7,8),true,(8333/62500)⟩, ⟨areaIndex (1,8,9),true,(71097/200000)⟩,
   ⟨areaIndex (1,7,8),true,(106757/1000000)⟩, ⟨areaIndex (2,3,4),false,(316949/500000)⟩, ⟨areaIndex (1,2,5),true,(83251/250000)⟩,
   ⟨areaIndex (2,5,9),false,(179769/250000)⟩, ⟨areaIndex (2,4,9),false,(316949/500000)⟩, ⟨areaIndex (0,3,4),false,(773827/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[9, 19, 590, 594, 629, 627, 42],⟨areaIndex (0,1,7),true,(120629/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 584],⟨areaIndex (1,4,9),true,(706607/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 615, 605],⟨areaIndex (0,1,9),true,(306629/1000000)⟩⟩, .regular ⟨.polynomial 36,[626, 7, 594],⟨areaIndex (0,2,8),true,(9979/31250)⟩⟩,
   .regular ⟨.polynomial 38,[4, 26, 601],⟨areaIndex (1,2,4),true,(46569/125000)⟩⟩, .regular ⟨.polynomial 39,[5, 11, 596],⟨areaIndex (1,2,8),true,(37433/125000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 8, 594],⟨areaIndex (1,3,4),true,(185169/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 588, 587],⟨areaIndex (4,5,9),true,(140463/500000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 599, 2, 602, 11],⟨areaIndex (1,2,7),true,(24927/250000)⟩⟩, .regular ⟨.polynomial 6,[4, 590, 7, 605, 19],⟨areaIndex (1,4,8),true,(39581/250000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 617, 604, 3, 607, 618, 584],⟨areaIndex (4,5,7),true,(22513/125000)⟩⟩, .regular ⟨.polynomial 49,[28, 607, 598, 29, 629, 24, 18],⟨areaIndex (0,5,8),true,(156253/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156253/1000000)⟩, ⟨areaIndex (4,5,7),true,(22513/125000)⟩, ⟨areaIndex (1,4,8),true,(39581/250000)⟩,
   ⟨areaIndex (1,2,7),true,(24927/250000)⟩, ⟨areaIndex (4,5,9),true,(140463/500000)⟩, ⟨areaIndex (1,3,4),true,(185169/500000)⟩,
   ⟨areaIndex (1,2,8),true,(37433/125000)⟩, ⟨areaIndex (1,2,4),true,(46569/125000)⟩, ⟨areaIndex (0,2,8),true,(9979/31250)⟩,
   ⟨areaIndex (0,1,9),true,(306629/1000000)⟩, ⟨areaIndex (1,4,9),true,(706607/1000000)⟩, ⟨areaIndex (0,1,7),true,(120629/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 50,[5, 606, 47, 20, 619, 25, 543],⟨areaIndex (1,4,7),true,(179851/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 600, 609, 30, 9, 602, 544],⟨areaIndex (0,4,8),true,(104409/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[632, 2, 601],⟨areaIndex (0,3,5),true,(342253/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 622, 45],⟨areaIndex (1,2,3),true,(333009/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 3, 613],⟨areaIndex (1,2,4),true,(372559/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 23, 608],⟨areaIndex (1,2,8),true,(59893/200000)⟩⟩,
   .regular ⟨.polynomial 21,[615, 612, 7],⟨areaIndex (2,4,5),true,(45763/125000)⟩⟩, .regular ⟨.polynomial 26,[0],⟨areaIndex (2,4,9),false,(79237/125000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (2,5,9),false,(359537/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(333009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[33, 610, 8, 640, 19, 59, 20],⟨areaIndex (1,8,9),true,(177743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[591, 604, 0, 13, 1, 87, 2],⟨areaIndex (2,5,8),false,(294957/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(294957/500000)⟩, ⟨areaIndex (1,8,9),true,(177743/500000)⟩, ⟨areaIndex (1,2,5),true,(333009/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(359537/500000)⟩, ⟨areaIndex (2,4,9),false,(79237/125000)⟩, ⟨areaIndex (2,4,5),true,(45763/125000)⟩,
   ⟨areaIndex (1,2,8),true,(59893/200000)⟩, ⟨areaIndex (1,2,4),true,(372559/1000000)⟩, ⟨areaIndex (1,2,3),true,(333009/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(342253/1000000)⟩, ⟨areaIndex (0,4,8),true,(104409/1000000)⟩, ⟨areaIndex (1,4,7),true,(179851/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[4, 605, 142, 620, 7, 22],⟨areaIndex (1,4,8),true,(79163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 50, 616, 619, 3, 7],⟨areaIndex (1,2,7),true,(99709/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99709/1000000)⟩, ⟨areaIndex (1,4,8),true,(79163/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(306629/1000000)⟩, ⟨areaIndex (0,3,5),true,(342253/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(372559/1000000)⟩, ⟨areaIndex (1,2,7),true,(99709/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(312467/1000000)⟩, ⟨areaIndex (1,4,8),true,(79163/500000)⟩, ⟨areaIndex (1,4,9),true,(706607/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(177743/500000)⟩, ⟨areaIndex (2,4,5),false,(335093/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage1
