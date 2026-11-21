module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((20001/50000),(168467/200000)), ((31001/200000),(589857/1000000)), ((93/250),(176119/200000)), ((457203/1000000),(907/1000)), ((39857/200000),(176119/200000)), ((111537/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((31001/200000),(64177/100000)), ((128171/1000000),(88523/125000)), ((16417/40000),(907/1000)), ((132351/1000000),(764989/1000000)), ((71/100),(1)), ((128171/1000000),(576821/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(805799/1000000)⟩, ⟨areaIndex (2,5,9),false,(210644353/250000000)⟩, ⟨areaIndex (2,3,9),false,(122276153/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(186881027821/200000000000)⟩, ⟨areaIndex (1,4,9),false,(20982989703/25000000000)⟩,
   ⟨areaIndex (1,4,5),false,(176119/200000)⟩, ⟨areaIndex (1,3,9),false,(131621322171/200000000000)⟩, ⟨areaIndex (1,3,7),false,(85608434289/125000000000)⟩,
   ⟨areaIndex (1,3,5),false,(197116907/200000000)⟩, ⟨areaIndex (1,2,5),false,(72559/100000)⟩, ⟨areaIndex (1,2,3),false,(65811013/100000000)⟩,
   ⟨areaIndex (0,4,9),false,(167873774031/200000000000)⟩, ⟨areaIndex (0,4,5),false,(5283393881/10000000000)⟩, ⟨areaIndex (0,3,9),false,(778829/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(117716857169/200000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(5283393881/10000000000)⟩,
   ⟨areaIndex (0,2,3),false,(35971147027/40000000000)⟩, ⟨areaIndex (0,1,9),false,(80117900243/100000000000)⟩, ⟨areaIndex (0,1,5),false,(17695120143/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(83475579323/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(12223797053/20000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(4028852973/40000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (805799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (210644353/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (122276153/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (186881027821/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (20982989703/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (176119/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (131621322171/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (85608434289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197116907/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (72559/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (65811013/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (167873774031/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (5283393881/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (778829/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (117716857169/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (5283393881/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (35971147027/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (80117900243/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (17695120143/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (83475579323/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (12223797053/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4028852973/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 1 2 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 1 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 5 0 2 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 7 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,3,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (4,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 7 1 4 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 7 0 2 3 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 0 1 2 3

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 1 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 8 9 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 8 9 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,1,3,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,3,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 56, 67, 63, 16],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 1,[73, 41, 70, 52, 17],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 51, 1, 52, 24],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 3,[74, 34, 2, 51, 11],⟨areaIndex (0,3,8),true,(22389/200000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 35, 52, 1, 12],⟨areaIndex (3,5,8),true,(112197/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 77, 42, 76, 47, 75, 8],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 5, 53, 75, 59, 71, 28],⟨areaIndex (2,4,7),true,(48857/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 3, 45, 78, 59, 72, 25],⟨areaIndex (1,4,8),true,(23441/250000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 64, 45, 71, 50, 66, 24],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 9,[77, 58, 46, 80, 69, 7, 18],⟨areaIndex (0,2,7),true,(101763/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 78, 66, 53, 73, 47, 11],⟨areaIndex (0,3,7),true,(13819/100000)⟩⟩, .regular ⟨.polynomial 11,[60, 77, 0, 62, 5, 51, 33],⟨areaIndex (2,7,9),true,(114249/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114249/1000000)⟩, ⟨areaIndex (0,3,7),true,(13819/100000)⟩, ⟨areaIndex (0,2,7),true,(101763/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (1,4,8),true,(23441/250000)⟩, ⟨areaIndex (2,4,7),true,(48857/500000)⟩,
   ⟨areaIndex (0,1,7),true,(10647/100000)⟩, ⟨areaIndex (3,5,8),true,(112197/1000000)⟩, ⟨areaIndex (0,3,8),true,(22389/200000)⟩,
   ⟨areaIndex (3,5,7),true,(132241/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 40, 0, 74, 68, 51, 28],⟨areaIndex (4,5,7),true,(11701/125000)⟩⟩, .regular ⟨.polynomial 13,[85, 4, 11, 73, 84, 50, 31],⟨areaIndex (1,5,7),true,(100027/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 8, 3],⟨areaIndex (1,3,7),false,(635819/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 72, 61],⟨areaIndex (0,1,8),true,(29247/100000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 73, 51],⟨areaIndex (0,2,8),true,(287763/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 73, 5],⟨areaIndex (0,2,9),true,(77253/250000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 4, 5],⟨areaIndex (1,4,5),true,(57327/200000)⟩⟩, .regular ⟨.polynomial 19,[11, 64, 45],⟨areaIndex (1,4,9),true,(69941/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 57, 7],⟨areaIndex (2,4,5),true,(142161/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 50, 46],⟨areaIndex (3,5,9),true,(298197/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [52, 7] ⟨areaIndex (1,3,9),true,(52797/500000)⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,3,9),true,(52797/500000)⟩, ⟨areaIndex (3,5,9),true,(298197/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(142161/500000)⟩, ⟨areaIndex (1,4,9),true,(69941/250000)⟩, ⟨areaIndex (1,4,5),true,(57327/200000)⟩,
   ⟨areaIndex (0,2,9),true,(77253/250000)⟩, ⟨areaIndex (0,2,8),true,(287763/1000000)⟩, ⟨areaIndex (0,1,8),true,(29247/100000)⟩,
   ⟨areaIndex (1,3,7),false,(635819/1000000)⟩, ⟨areaIndex (1,5,7),true,(100027/1000000)⟩, ⟨areaIndex (4,5,7),true,(11701/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[69],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(357839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[49, 76, 16, 21, 9, 78, 67],⟨areaIndex (2,7,9),true,(20181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[50, 76, 24, 12, 96, 4, 3],⟨areaIndex (2,5,8),false,(13453/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[51, 77, 25, 13, 11, 80, 69],⟨areaIndex (2,8,9),true,(14477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[51, 77, 91, 24, 13, 82, 68],⟨areaIndex (2,7,8),true,(57349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[47, 3, 87, 21, 53, 29, 8],⟨areaIndex (1,3,7),false,(603767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[48, 4, 88, 22, 96, 75, 10],⟨areaIndex (3,5,7),true,(101813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[49, 5, 89, 23, 95, 12, 61],⟨areaIndex (4,5,7),true,(145911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 6, 90, 24, 93, 70, 59],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 66, 81, 83, 106, 24],⟨areaIndex (0,3,8),true,(16023/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(16023/125000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(145911/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(101813/500000)⟩, ⟨areaIndex (1,3,7),false,(603767/1000000)⟩, ⟨areaIndex (2,7,8),true,(57349/500000)⟩,
   ⟨areaIndex (2,8,9),true,(14477/125000)⟩, ⟨areaIndex (2,5,8),false,(13453/20000)⟩, ⟨areaIndex (2,7,9),true,(20181/125000)⟩,
   ⟨areaIndex (2,3,4),false,(357839/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[4, 67, 82, 84, 86, 3],⟨areaIndex (3,5,8),true,(138263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[5, 68, 83, 85, 18, 71, 3],⟨areaIndex (4,5,8),true,(4093/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 71, 76, 79, 91, 87, 85],⟨areaIndex (1,7,8),true,(11717/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 6, 76, 81, 111, 110, 109],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 5, 9, 77, 84, 74, 73],⟨areaIndex (3,4,7),true,(15701/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[41, 66, 70, 4, 30, 101, 97],⟨areaIndex (0,7,8),true,(19643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[42, 67, 71, 5, 40, 18, 93],⟨areaIndex (1,2,8),true,(23969/250000)⟩⟩, .regular ⟨.polynomial 26,[1, 74],⟨areaIndex (0,1,3),true,(139613/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 75],⟨areaIndex (0,2,3),true,(139613/200000)⟩⟩, .regular ⟨.polynomial 28,[76, 10],⟨areaIndex (1,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 11],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 30,[69, 7, 36],⟨areaIndex (1,3,7),false,(117533/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(117533/200000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩, ⟨areaIndex (1,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (0,2,3),true,(139613/200000)⟩, ⟨areaIndex (0,1,3),true,(139613/200000)⟩, ⟨areaIndex (1,2,8),true,(23969/250000)⟩,
   ⟨areaIndex (0,7,8),true,(19643/200000)⟩, ⟨areaIndex (3,4,7),true,(15701/125000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (1,7,8),true,(11717/100000)⟩, ⟨areaIndex (4,5,8),true,(4093/31250)⟩, ⟨areaIndex (3,5,8),true,(138263/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[8, 6, 9],⟨areaIndex (0,1,8),true,(370009/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 105, 21],⟨areaIndex (0,2,9),true,(356211/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 105, 79],⟨areaIndex (0,3,9),true,(39273/125000)⟩⟩, .regular ⟨.polynomial 34,[99, 12, 82],⟨areaIndex (1,3,7),true,(30317/100000)⟩⟩,
   .regular ⟨.polynomial 35,[99, 38, 18],⟨areaIndex (1,4,5),true,(169469/500000)⟩⟩, .regular ⟨.polynomial 36,[94, 22, 84],⟨areaIndex (2,3,7),true,(150349/500000)⟩⟩,
   .regular ⟨.polynomial 37,[91, 23, 19],⟨areaIndex (2,5,8),true,(325623/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 81, 80],⟨areaIndex (4,5,9),true,(19811/62500)⟩⟩,
   .regular ⟨.polynomial 39,[12, 112, 16, 5, 75],⟨areaIndex (0,3,7),true,(70833/500000)⟩⟩, .regular ⟨.polynomial 1,[129, 97, 12, 108, 73],⟨areaIndex (1,2,3),true,(106007/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 89, 1, 106, 10],⟨areaIndex (0,3,8),true,(13289/100000)⟩⟩, .regular ⟨.polynomial 4,[13, 90, 107, 26, 11],⟨areaIndex (3,5,8),true,(72907/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(72907/500000)⟩, ⟨areaIndex (0,3,8),true,(13289/100000)⟩, ⟨areaIndex (1,2,3),true,(106007/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(70833/500000)⟩, ⟨areaIndex (4,5,9),true,(19811/62500)⟩, ⟨areaIndex (2,5,8),true,(325623/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150349/500000)⟩, ⟨areaIndex (1,4,5),true,(169469/500000)⟩, ⟨areaIndex (1,3,7),true,(30317/100000)⟩,
   ⟨areaIndex (0,3,9),true,(39273/125000)⟩, ⟨areaIndex (0,2,9),true,(356211/1000000)⟩, ⟨areaIndex (0,1,8),true,(370009/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[128, 94, 122, 13, 34],⟨areaIndex (0,3,5),true,(104579/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 117, 5, 21, 41, 121, 65],⟨areaIndex (0,4,7),true,(114031/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[130, 10, 99, 18, 122, 4, 71],⟨areaIndex (0,2,7),true,(104479/1000000)⟩⟩, .regular ⟨.polynomial 42,[103, 23, 12, 116, 13, 11, 81],⟨areaIndex (1,7,9),true,(16857/100000)⟩⟩,
   .regular ⟨.polynomial 10,[94, 132, 120, 17, 13, 101, 65],⟨areaIndex (0,3,7),true,(144697/1000000)⟩⟩, .regular ⟨.polynomial 43,[137, 24, 7, 3, 20, 112, 87],⟨areaIndex (2,4,7),true,(12591/125000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 28, 20, 104, 42, 99, 41],⟨areaIndex (1,4,8),true,(99719/1000000)⟩⟩, .regular ⟨.polynomial 13,[139, 34, 9, 127, 23, 104, 85],⟨areaIndex (1,5,7),true,(26053/250000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 124, 7, 4, 138, 98, 90],⟨areaIndex (5,7,9),true,(25061/200000)⟩⟩, .regular ⟨.polynomial 46,[24, 94, 8, 39, 137, 98, 44],⟨areaIndex (0,8,9),true,(47233/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 95, 24, 40, 46, 99, 45],⟨areaIndex (1,8,9),true,(14167/125000)⟩⟩, .regular ⟨.polynomial 14,[93, 31, 6],⟨areaIndex (1,3,7),false,(290579/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(290579/500000)⟩, ⟨areaIndex (1,8,9),true,(14167/125000)⟩, ⟨areaIndex (0,8,9),true,(47233/500000)⟩,
   ⟨areaIndex (5,7,9),true,(25061/200000)⟩, ⟨areaIndex (1,5,7),true,(26053/250000)⟩, ⟨areaIndex (1,4,8),true,(99719/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(12591/125000)⟩, ⟨areaIndex (0,3,7),true,(144697/1000000)⟩, ⟨areaIndex (1,7,9),true,(16857/100000)⟩,
   ⟨areaIndex (0,2,7),true,(104479/1000000)⟩, ⟨areaIndex (0,4,7),true,(114031/1000000)⟩, ⟨areaIndex (0,3,5),true,(104579/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[9, 30, 41],⟨areaIndex (0,2,8),true,(19837/62500)⟩⟩, .regular ⟨.polynomial 17,[10, 129, 45],⟨areaIndex (0,2,9),true,(358927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 6, 40],⟨areaIndex (1,4,5),true,(343123/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 4, 101],⟨areaIndex (1,4,9),true,(61211/200000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 113, 42],⟨areaIndex (2,4,5),true,(339639/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 106, 102],⟨areaIndex (3,5,9),true,(165907/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(106007/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(660361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[102, 28, 15, 40, 6, 131, 120],⟨areaIndex (2,7,9),true,(36913/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[103, 129, 22, 32, 149, 2, 56],⟨areaIndex (2,5,8),false,(162121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[104, 130, 23, 33, 8, 133, 122],⟨areaIndex (2,8,9),true,(1892/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[104, 130, 21, 43, 10, 40, 121],⟨areaIndex (2,7,8),true,(14799/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(14799/125000)⟩, ⟨areaIndex (2,8,9),true,(1892/15625)⟩, ⟨areaIndex (2,5,8),false,(162121/250000)⟩,
   ⟨areaIndex (2,7,9),true,(36913/200000)⟩, ⟨areaIndex (2,3,4),false,(660361/1000000)⟩, ⟨areaIndex (1,2,5),true,(106007/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(165907/500000)⟩, ⟨areaIndex (2,4,5),true,(339639/1000000)⟩, ⟨areaIndex (1,4,9),true,(61211/200000)⟩,
   ⟨areaIndex (1,4,5),true,(343123/1000000)⟩, ⟨areaIndex (0,2,9),true,(358927/1000000)⟩, ⟨areaIndex (0,2,8),true,(19837/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[103, 20, 140, 44, 146, 9, 28],⟨areaIndex (4,5,7),true,(8263/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[101, 4, 141, 22, 24, 38, 7],⟨areaIndex (3,5,7),true,(1381/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[102, 5, 142, 23, 145, 31, 111],⟨areaIndex (5,7,8),true,(31043/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 118, 48, 135, 43, 22],⟨areaIndex (0,3,8),true,(134863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,5, true⟩,[16, 119, 49, 136, 158, 27, 148],⟨areaIndex (0,5,8),true,(47667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[17, 120, 50, 137, 43, 3],⟨areaIndex (3,5,8),true,(150221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[18, 121, 51, 138, 15, 124, 5],⟨areaIndex (4,5,8),true,(144589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 124, 129, 132, 144, 39, 138],⟨areaIndex (1,7,8),true,(61299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 6, 129, 38, 164, 48, 162],⟨areaIndex (0,1,7),true,(969/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 6, 9, 130, 137, 127, 126],⟨areaIndex (3,4,7),true,(25723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[94, 119, 123, 4, 29, 154, 150],⟨areaIndex (0,7,8),true,(49483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[95, 120, 124, 5, 37, 16, 146],⟨areaIndex (1,2,8),true,(48001/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(48001/500000)⟩, ⟨areaIndex (0,7,8),true,(49483/500000)⟩, ⟨areaIndex (3,4,7),true,(25723/200000)⟩,
   ⟨areaIndex (0,1,7),true,(969/6250)⟩, ⟨areaIndex (1,7,8),true,(61299/500000)⟩, ⟨areaIndex (4,5,8),true,(144589/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(150221/1000000)⟩, ⟨areaIndex (0,5,8),true,(47667/500000)⟩, ⟨areaIndex (0,3,8),true,(134863/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31043/250000)⟩, ⟨areaIndex (3,5,7),true,(1381/6250)⟩, ⟨areaIndex (4,5,7),true,(8263/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[1, 127],⟨areaIndex (0,1,3),true,(10919/15625)⟩⟩, .regular ⟨.polynomial 27,[2, 128],⟨areaIndex (0,2,3),true,(10919/15625)⟩⟩,
   .regular ⟨.polynomial 28,[129, 11],⟨areaIndex (1,3,5),true,(362011/500000)⟩⟩, .regular ⟨.polynomial 29,[130, 12],⟨areaIndex (2,3,5),true,(362011/500000)⟩⟩,
   .regular ⟨.polynomial 30,[122, 7, 35],⟨areaIndex (1,3,7),false,(290371/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 6, 9],⟨areaIndex (0,1,8),true,(94151/250000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 32, 131],⟨areaIndex (0,3,9),true,(322329/1000000)⟩⟩, .regular ⟨.polynomial 34,[151, 11, 134],⟨areaIndex (1,3,7),true,(154299/500000)⟩⟩,
   .regular ⟨.polynomial 35,[151, 36, 19],⟨areaIndex (1,4,5),true,(45309/125000)⟩⟩, .regular ⟨.polynomial 36,[146, 21, 136],⟨areaIndex (2,3,7),true,(38049/125000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 22, 19],⟨areaIndex (2,5,8),true,(83891/250000)⟩⟩, .regular ⟨.polynomial 48,[144, 26, 38],⟨areaIndex (2,5,9),true,(40287/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(40287/100000)⟩, ⟨areaIndex (2,5,8),true,(83891/250000)⟩, ⟨areaIndex (2,3,7),true,(38049/125000)⟩,
   ⟨areaIndex (1,4,5),true,(45309/125000)⟩, ⟨areaIndex (1,3,7),true,(154299/500000)⟩, ⟨areaIndex (0,3,9),true,(322329/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(94151/250000)⟩, ⟨areaIndex (1,3,7),false,(290371/500000)⟩, ⟨areaIndex (2,3,5),true,(362011/500000)⟩,
   ⟨areaIndex (1,3,5),true,(362011/500000)⟩, ⟨areaIndex (0,2,3),true,(10919/15625)⟩, ⟨areaIndex (0,1,3),true,(10919/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 49,[18, 137, 133],⟨areaIndex (3,5,9),true,(336221/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 135, 134],⟨areaIndex (4,5,9),true,(330589/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[182, 150, 12, 161, 126],⟨areaIndex (1,2,3),true,(106107/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 142, 46, 159, 10],⟨areaIndex (0,3,8),true,(3377/25000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 143, 160, 26, 11],⟨areaIndex (3,5,8),true,(151329/1000000)⟩⟩, .regular ⟨.polynomial 40,[181, 147, 175, 13, 87],⟨areaIndex (0,3,5),true,(21077/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 170, 4, 21, 38, 174, 118],⟨areaIndex (0,4,7),true,(12139/100000)⟩⟩, .regular ⟨.polynomial 9,[183, 11, 152, 18, 175, 4, 124],⟨areaIndex (0,2,7),true,(6567/62500)⟩⟩,
   .regular ⟨.polynomial 50,[7, 169, 8, 12, 156, 48, 91],⟨areaIndex (1,7,9),true,(22779/125000)⟩⟩, .regular ⟨.polynomial 10,[147, 185, 173, 17, 14, 154, 118],⟨areaIndex (0,3,7),true,(73143/500000)⟩⟩,
   .regular ⟨.polynomial 43,[190, 24, 7, 3, 20, 165, 140],⟨areaIndex (2,4,7),true,(4081/40000)⟩⟩, .regular ⟨.polynomial 44,[8, 28, 20, 157, 40, 152, 94],⟨areaIndex (1,4,8),true,(51011/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(51011/500000)⟩, ⟨areaIndex (2,4,7),true,(4081/40000)⟩, ⟨areaIndex (0,3,7),true,(73143/500000)⟩,
   ⟨areaIndex (1,7,9),true,(22779/125000)⟩, ⟨areaIndex (0,2,7),true,(6567/62500)⟩, ⟨areaIndex (0,4,7),true,(12139/100000)⟩,
   ⟨areaIndex (0,3,5),true,(21077/200000)⟩, ⟨areaIndex (3,5,8),true,(151329/1000000)⟩, ⟨areaIndex (0,3,8),true,(3377/25000)⟩,
   ⟨areaIndex (1,2,3),true,(106107/1000000)⟩, ⟨areaIndex (4,5,9),true,(330589/1000000)⟩, ⟨areaIndex (3,5,9),true,(336221/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[192, 34, 9, 180, 23, 157, 138],⟨areaIndex (1,5,7),true,(26523/250000)⟩⟩, .regular ⟨.polynomial 45,[22, 177, 7, 4, 191, 151, 143],⟨areaIndex (5,7,9),true,(25551/200000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 147, 8, 39, 190, 151, 97],⟨areaIndex (0,8,9),true,(47629/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 148, 24, 40, 44, 152, 98],⟨areaIndex (1,8,9),true,(118409/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[146, 31, 6],⟨areaIndex (1,3,7),false,(579153/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 181, 44],⟨areaIndex (0,2,9),true,(382637/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[173, 5, 41],⟨areaIndex (1,4,5),true,(5693/15625)⟩⟩, .regular ⟨.polynomial 19,[7, 3, 153],⟨areaIndex (1,4,9),true,(313431/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 165, 43],⟨areaIndex (2,4,5),true,(72057/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 158, 154],⟨areaIndex (3,5,9),true,(337329/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(106107/1000000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(137989/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(137989/500000)⟩, ⟨areaIndex (1,2,5),true,(106107/1000000)⟩, ⟨areaIndex (3,5,9),true,(337329/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72057/200000)⟩, ⟨areaIndex (1,4,9),true,(313431/1000000)⟩, ⟨areaIndex (1,4,5),true,(5693/15625)⟩,
   ⟨areaIndex (0,2,9),true,(382637/1000000)⟩, ⟨areaIndex (1,3,7),false,(579153/1000000)⟩, ⟨areaIndex (1,8,9),true,(118409/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(47629/500000)⟩, ⟨areaIndex (5,7,9),true,(25551/200000)⟩, ⟨areaIndex (1,5,7),true,(26523/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(127943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[155, 29, 15, 40, 7, 184, 173],⟨areaIndex (2,7,9),true,(97257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[156, 182, 22, 32, 202, 3, 109],⟨areaIndex (2,5,8),false,(645949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[157, 183, 23, 33, 9, 186, 175],⟨areaIndex (2,8,9),true,(15449/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[155, 19, 192, 43, 198, 9, 26],⟨areaIndex (4,5,7),true,(6819/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[153, 3, 193, 21, 23, 37, 7],⟨areaIndex (3,5,7),true,(111701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[154, 4, 194, 22, 49, 31, 163],⟨areaIndex (5,7,8),true,(126159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[14, 170, 47, 187, 42, 21],⟨areaIndex (0,3,8),true,(27141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,5, true⟩,[15, 171, 48, 188, 210, 26, 200],⟨areaIndex (0,5,8),true,(95621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 172, 49, 189, 42, 3],⟨areaIndex (3,5,8),true,(19017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 173, 50, 190, 15, 176, 5],⟨areaIndex (4,5,8),true,(74507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[149, 6, 22, 190, 47, 181, 36],⟨areaIndex (2,7,8),true,(59599/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59599/500000)⟩, ⟨areaIndex (4,5,8),true,(74507/500000)⟩, ⟨areaIndex (3,5,8),true,(19017/125000)⟩,
   ⟨areaIndex (0,5,8),true,(95621/1000000)⟩, ⟨areaIndex (0,3,8),true,(27141/200000)⟩, ⟨areaIndex (5,7,8),true,(126159/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(111701/500000)⟩, ⟨areaIndex (4,5,7),true,(6819/40000)⟩, ⟨areaIndex (2,8,9),true,(15449/125000)⟩,
   ⟨areaIndex (2,5,8),false,(645949/1000000)⟩, ⟨areaIndex (2,7,9),true,(97257/500000)⟩, ⟨areaIndex (2,3,4),false,(127943/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 177, 182, 185, 197, 40, 191],⟨areaIndex (1,7,8),true,(124343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 7, 182, 39, 217, 48, 215],⟨areaIndex (0,1,7),true,(155117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[121, 8, 183, 40, 120, 14],⟨areaIndex (4,5,7),false,(2167/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 8, 3, 184, 191, 181, 180],⟨areaIndex (3,4,7),true,(129327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[148, 173, 177, 6, 30, 208, 204],⟨areaIndex (0,7,8),true,(99149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[149, 174, 178, 7, 38, 18, 200],⟨areaIndex (1,2,8),true,(3841/40000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 181],⟨areaIndex (0,1,3),true,(698999/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 182],⟨areaIndex (0,2,3),true,(698999/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 13],⟨areaIndex (1,3,5),true,(726009/1000000)⟩⟩, .regular ⟨.polynomial 29,[184, 14],⟨areaIndex (2,3,5),true,(726009/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[176, 8, 36],⟨areaIndex (1,3,7),false,(144769/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 6, 10],⟨areaIndex (0,1,8),true,(378609/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(378609/1000000)⟩, ⟨areaIndex (1,3,7),false,(144769/250000)⟩, ⟨areaIndex (2,3,5),true,(726009/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(726009/1000000)⟩, ⟨areaIndex (0,2,3),true,(698999/1000000)⟩, ⟨areaIndex (0,1,3),true,(698999/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3841/40000)⟩, ⟨areaIndex (0,7,8),true,(99149/1000000)⟩, ⟨areaIndex (3,4,7),true,(129327/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(2167/5000)⟩, ⟨areaIndex (0,1,7),true,(155117/1000000)⟩, ⟨areaIndex (1,7,8),true,(124343/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[16, 33, 185],⟨areaIndex (0,3,9),true,(323963/1000000)⟩⟩, .regular ⟨.polynomial 34,[205, 12, 188],⟨areaIndex (1,3,7),true,(310343/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[205, 37, 21],⟨areaIndex (1,4,5),true,(369567/1000000)⟩⟩, .regular ⟨.polynomial 36,[200, 15, 190],⟨areaIndex (2,3,7),true,(152599/500000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 16, 21],⟨areaIndex (2,5,8),true,(338357/1000000)⟩⟩, .regular ⟨.polynomial 48,[198, 27, 39],⟨areaIndex (2,5,9),true,(415269/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 191, 187],⟨areaIndex (3,5,9),true,(42267/125000)⟩⟩, .regular ⟨.polynomial 38,[20, 189, 188],⟨areaIndex (4,5,9),true,(167507/500000)⟩⟩,
   .regular ⟨.polynomial 1,[236, 204, 12, 215, 180],⟨areaIndex (1,2,3),true,(26533/250000)⟩⟩, .regular ⟨.polynomial 3,[14, 196, 47, 213, 10],⟨areaIndex (0,3,8),true,(135753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 197, 214, 28, 11],⟨areaIndex (3,5,8),true,(38119/250000)⟩⟩, .regular ⟨.polynomial 40,[235, 201, 229, 13, 141],⟨areaIndex (0,3,5),true,(105641/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(105641/1000000)⟩, ⟨areaIndex (3,5,8),true,(38119/250000)⟩, ⟨areaIndex (0,3,8),true,(135753/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(26533/250000)⟩, ⟨areaIndex (4,5,9),true,(167507/500000)⟩, ⟨areaIndex (3,5,9),true,(42267/125000)⟩,
   ⟨areaIndex (2,5,9),true,(415269/1000000)⟩, ⟨areaIndex (2,5,8),true,(338357/1000000)⟩, ⟨areaIndex (2,3,7),true,(152599/500000)⟩,
   ⟨areaIndex (1,4,5),true,(369567/1000000)⟩, ⟨areaIndex (1,3,7),true,(310343/1000000)⟩, ⟨areaIndex (0,3,9),true,(323963/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[230, 46, 228, 4, 21],⟨areaIndex (0,5,9),true,(49651/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 225, 5, 23, 41, 229, 173],⟨areaIndex (0,4,7),true,(15449/125000)⟩⟩,
   .regular ⟨.polynomial 9,[238, 12, 207, 19, 230, 5, 179],⟨areaIndex (0,2,7),true,(13157/125000)⟩⟩, .regular ⟨.polynomial 50,[8, 224, 9, 13, 211, 50, 146],⟨areaIndex (1,7,9),true,(187639/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[202, 240, 228, 18, 15, 209, 173],⟨areaIndex (0,3,7),true,(73343/500000)⟩⟩, .regular ⟨.polynomial 43,[245, 25, 8, 3, 21, 220, 195],⟨areaIndex (2,4,7),true,(102389/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 31, 21, 212, 43, 207, 149],⟨areaIndex (1,4,8),true,(51379/500000)⟩⟩, .regular ⟨.polynomial 13,[247, 37, 10, 235, 24, 212, 193],⟨areaIndex (1,5,7),true,(53183/500000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 232, 8, 4, 246, 206, 198],⟨areaIndex (5,7,9),true,(64333/500000)⟩⟩, .regular ⟨.polynomial 46,[25, 202, 9, 41, 245, 206, 152],⟨areaIndex (0,8,9),true,(95603/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 203, 25, 42, 47, 207, 153],⟨areaIndex (1,8,9),true,(120691/1000000)⟩⟩, .regular ⟨.polynomial 14,[201, 33, 6],⟨areaIndex (1,3,7),false,(144669/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(144669/250000)⟩, ⟨areaIndex (1,8,9),true,(120691/1000000)⟩, ⟨areaIndex (0,8,9),true,(95603/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(64333/500000)⟩, ⟨areaIndex (1,5,7),true,(53183/500000)⟩, ⟨areaIndex (1,4,8),true,(51379/500000)⟩,
   ⟨areaIndex (2,4,7),true,(102389/1000000)⟩, ⟨areaIndex (0,3,7),true,(73343/500000)⟩, ⟨areaIndex (1,7,9),true,(187639/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13157/125000)⟩, ⟨areaIndex (0,4,7),true,(15449/125000)⟩, ⟨areaIndex (0,5,9),true,(49651/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[9, 236, 46],⟨areaIndex (0,2,9),true,(39277/100000)⟩⟩, .regular ⟨.polynomial 18,[228, 5, 44],⟨areaIndex (1,4,5),true,(369841/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 208],⟨areaIndex (1,4,9),true,(316449/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 220, 46],⟨areaIndex (2,4,5),true,(45733/125000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 213, 209],⟨areaIndex (3,5,9),true,(84619/250000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(26533/250000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(273991/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(79267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[210, 30, 15, 42, 7, 239, 228],⟨areaIndex (2,7,9),true,(9933/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[211, 237, 23, 33, 257, 3, 164],⟨areaIndex (2,5,8),false,(64517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[212, 238, 24, 34, 9, 241, 230],⟨areaIndex (2,8,9),true,(124663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[210, 19, 247, 45, 205, 198],⟨areaIndex (3,7,9),false,(307013/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(307013/500000)⟩, ⟨areaIndex (2,8,9),true,(124663/1000000)⟩, ⟨areaIndex (2,5,8),false,(64517/100000)⟩,
   ⟨areaIndex (2,7,9),true,(9933/50000)⟩, ⟨areaIndex (2,3,4),false,(79267/125000)⟩, ⟨areaIndex (3,4,5),false,(273991/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26533/250000)⟩, ⟨areaIndex (3,5,9),true,(84619/250000)⟩, ⟨areaIndex (2,4,5),true,(45733/125000)⟩,
   ⟨areaIndex (1,4,9),true,(316449/1000000)⟩, ⟨areaIndex (1,4,5),true,(369841/1000000)⟩, ⟨areaIndex (0,2,9),true,(39277/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[211, 20, 248, 46, 254, 10, 28],⟨areaIndex (4,5,7),true,(171991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[209, 4, 249, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(112043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[210, 5, 250, 23, 53, 33, 219],⟨areaIndex (5,7,8),true,(126629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 226, 50, 243, 44, 22],⟨areaIndex (0,3,8),true,(135911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 227, 51, 244, 43, 2],⟨areaIndex (3,5,8),true,(152691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 228, 52, 245, 15, 231, 4],⟨areaIndex (4,5,8),true,(75093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[204, 5, 22, 245, 48, 236, 37],⟨areaIndex (2,7,8),true,(119503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 232, 237, 240, 252, 41, 246],⟨areaIndex (1,7,8),true,(62437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[175, 6, 237, 40, 272, 49, 270],⟨areaIndex (0,1,7),true,(2424/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[176, 7, 238, 41, 175, 14],⟨areaIndex (4,5,7),false,(108139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 239, 246, 236, 235],⟨areaIndex (3,4,7),true,(64753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[203, 228, 232, 6, 30, 263, 259],⟨areaIndex (0,7,8),true,(24799/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24799/250000)⟩, ⟨areaIndex (3,4,7),true,(64753/500000)⟩, ⟨areaIndex (4,5,7),false,(108139/250000)⟩,
   ⟨areaIndex (0,1,7),true,(2424/15625)⟩, ⟨areaIndex (1,7,8),true,(62437/500000)⟩, ⟨areaIndex (2,7,8),true,(119503/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(75093/500000)⟩, ⟨areaIndex (3,5,8),true,(152691/1000000)⟩, ⟨areaIndex (0,3,8),true,(135911/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126629/1000000)⟩, ⟨areaIndex (3,5,7),true,(112043/500000)⟩, ⟨areaIndex (4,5,7),true,(171991/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[204, 229, 233, 7, 39, 18, 255],⟨areaIndex (1,2,8),true,(96031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 229, 234, 236, 37, 265, 36],⟨areaIndex (0,5,8),true,(95869/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 237],⟨areaIndex (0,1,3),true,(349523/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 238],⟨areaIndex (0,2,3),true,(349523/500000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 13],⟨areaIndex (1,3,5),true,(726479/1000000)⟩⟩, .regular ⟨.polynomial 29,[240, 14],⟨areaIndex (2,3,5),true,(726479/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[232, 9, 37],⟨areaIndex (1,3,7),false,(578657/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 11],⟨areaIndex (0,1,8),true,(189603/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 34, 241],⟨areaIndex (0,3,9),true,(162257/500000)⟩⟩, .regular ⟨.polynomial 34,[261, 13, 244],⟨areaIndex (1,3,7),true,(155437/500000)⟩⟩,
   .regular ⟨.polynomial 35,[261, 38, 21],⟨areaIndex (1,4,5),true,(371357/1000000)⟩⟩, .regular ⟨.polynomial 36,[256, 16, 246],⟨areaIndex (2,3,7),true,(305503/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(305503/1000000)⟩, ⟨areaIndex (1,4,5),true,(371357/1000000)⟩, ⟨areaIndex (1,3,7),true,(155437/500000)⟩,
   ⟨areaIndex (0,3,9),true,(162257/500000)⟩, ⟨areaIndex (0,1,8),true,(189603/500000)⟩, ⟨areaIndex (1,3,7),false,(578657/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(726479/1000000)⟩, ⟨areaIndex (1,3,5),true,(726479/1000000)⟩, ⟨areaIndex (0,2,3),true,(349523/500000)⟩,
   ⟨areaIndex (0,1,3),true,(349523/500000)⟩, ⟨areaIndex (0,5,8),true,(95869/1000000)⟩, ⟨areaIndex (1,2,8),true,(96031/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[253, 17, 21],⟨areaIndex (2,5,8),true,(84783/250000)⟩⟩, .regular ⟨.polynomial 48,[254, 28, 40],⟨areaIndex (2,5,9),true,(210163/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 247, 243],⟨areaIndex (3,5,9),true,(338691/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 245, 244],⟨areaIndex (4,5,9),true,(168093/500000)⟩⟩,
   .regular ⟨.polynomial 1,[292, 260, 12, 271, 236],⟨areaIndex (1,2,3),true,(53069/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 252, 48, 269, 10],⟨areaIndex (0,3,8),true,(135923/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 253, 270, 28, 11],⟨areaIndex (3,5,8),true,(152771/1000000)⟩⟩, .regular ⟨.polynomial 40,[291, 257, 285, 13, 197],⟨areaIndex (0,3,5),true,(52851/500000)⟩⟩,
   .regular ⟨.polynomial 51,[286, 47, 284, 4, 22],⟨areaIndex (0,5,9),true,(99943/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 281, 5, 24, 42, 285, 229],⟨areaIndex (0,4,7),true,(7767/62500)⟩⟩,
   .regular ⟨.polynomial 9,[294, 12, 263, 19, 286, 5, 235],⟨areaIndex (0,2,7),true,(105311/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 280, 9, 13, 267, 51, 202],⟨areaIndex (1,7,9),true,(1897/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1897/10000)⟩, ⟨areaIndex (0,2,7),true,(105311/1000000)⟩, ⟨areaIndex (0,4,7),true,(7767/62500)⟩,
   ⟨areaIndex (0,5,9),true,(99943/1000000)⟩, ⟨areaIndex (0,3,5),true,(52851/500000)⟩, ⟨areaIndex (3,5,8),true,(152771/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(135923/1000000)⟩, ⟨areaIndex (1,2,3),true,(53069/500000)⟩, ⟨areaIndex (4,5,9),true,(168093/500000)⟩,
   ⟨areaIndex (3,5,9),true,(338691/1000000)⟩, ⟨areaIndex (2,5,9),true,(210163/500000)⟩, ⟨areaIndex (2,5,8),true,(84783/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[258, 296, 284, 18, 15, 265, 229],⟨areaIndex (0,3,7),true,(73399/500000)⟩⟩, .regular ⟨.polynomial 43,[301, 26, 8, 3, 21, 276, 251],⟨areaIndex (2,4,7),true,(20499/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 32, 21, 268, 44, 263, 205],⟨areaIndex (1,4,8),true,(102947/1000000)⟩⟩, .regular ⟨.polynomial 13,[303, 37, 10, 291, 24, 268, 249],⟨areaIndex (1,5,7),true,(106443/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 288, 8, 4, 302, 262, 254],⟨areaIndex (5,7,9),true,(8061/62500)⟩⟩, .regular ⟨.polynomial 46,[25, 258, 9, 42, 301, 262, 208],⟨areaIndex (0,8,9),true,(95741/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 259, 25, 43, 48, 263, 209],⟨areaIndex (1,8,9),true,(7601/62500)⟩⟩, .regular ⟨.polynomial 14,[257, 34, 6],⟨areaIndex (1,3,7),false,(115709/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 292, 47],⟨areaIndex (0,2,9),true,(396971/1000000)⟩⟩, .regular ⟨.polynomial 18,[284, 5, 44],⟨areaIndex (1,4,5),true,(185717/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 264],⟨areaIndex (1,4,9),true,(317563/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 276, 46],⟨areaIndex (2,4,5),true,(183743/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(183743/500000)⟩, ⟨areaIndex (1,4,9),true,(317563/1000000)⟩, ⟨areaIndex (1,4,5),true,(185717/500000)⟩,
   ⟨areaIndex (0,2,9),true,(396971/1000000)⟩, ⟨areaIndex (1,3,7),false,(115709/200000)⟩, ⟨areaIndex (1,8,9),true,(7601/62500)⟩,
   ⟨areaIndex (0,8,9),true,(95741/1000000)⟩, ⟨areaIndex (5,7,9),true,(8061/62500)⟩, ⟨areaIndex (1,5,7),true,(106443/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(102947/1000000)⟩, ⟨areaIndex (2,4,7),true,(20499/200000)⟩, ⟨areaIndex (0,3,7),true,(73399/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[17, 269, 265],⟨areaIndex (3,5,9),true,(338771/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(53069/500000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(273521/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(316257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[266, 30, 15, 43, 7, 295, 284],⟨areaIndex (2,7,9),true,(50081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[267, 293, 23, 33, 313, 3, 220],⟨areaIndex (2,5,8),false,(322487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[268, 294, 24, 34, 9, 297, 286],⟨areaIndex (2,8,9),true,(62553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[266, 19, 303, 46, 261, 254],⟨areaIndex (3,7,9),false,(76751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[267, 20, 304, 47, 310, 10, 28],⟨areaIndex (4,5,7),true,(172409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[265, 4, 305, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(3504/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[266, 5, 306, 23, 44, 33, 275],⟨areaIndex (5,7,8),true,(126811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 282, 51, 299, 44, 22],⟨areaIndex (0,3,8),true,(135967/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(135967/1000000)⟩, ⟨areaIndex (5,7,8),true,(126811/1000000)⟩, ⟨areaIndex (3,5,7),true,(3504/15625)⟩,
   ⟨areaIndex (4,5,7),true,(172409/1000000)⟩, ⟨areaIndex (3,7,9),false,(76751/125000)⟩, ⟨areaIndex (2,8,9),true,(62553/500000)⟩,
   ⟨areaIndex (2,5,8),false,(322487/500000)⟩, ⟨areaIndex (2,7,9),true,(50081/250000)⟩, ⟨areaIndex (2,3,4),false,(316257/500000)⟩,
   ⟨areaIndex (3,4,5),false,(273521/1000000)⟩, ⟨areaIndex (1,2,5),true,(53069/500000)⟩, ⟨areaIndex (3,5,9),true,(338771/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 283, 52, 300, 43, 2],⟨areaIndex (3,5,8),true,(38207/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 284, 53, 301, 15, 287, 4],⟨areaIndex (4,5,8),true,(75261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[260, 5, 22, 301, 49, 292, 37],⟨areaIndex (2,7,8),true,(119587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 288, 293, 296, 308, 41, 302],⟨areaIndex (1,7,8),true,(62517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[231, 6, 293, 40, 328, 49, 326],⟨areaIndex (0,1,7),true,(155141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[232, 7, 294, 41, 231, 14],⟨areaIndex (4,5,7),false,(86453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 295, 302, 292, 291],⟨areaIndex (3,4,7),true,(12957/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[259, 284, 288, 6, 30, 319, 315],⟨areaIndex (0,7,8),true,(99209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[260, 285, 289, 7, 39, 18, 311],⟨areaIndex (1,2,8),true,(3001/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 285, 290, 292, 37, 321, 36],⟨areaIndex (0,5,8),true,(3839/40000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 293],⟨areaIndex (0,1,3),true,(699059/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 294],⟨areaIndex (0,2,3),true,(699059/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(699059/1000000)⟩, ⟨areaIndex (0,1,3),true,(699059/1000000)⟩, ⟨areaIndex (0,5,8),true,(3839/40000)⟩,
   ⟨areaIndex (1,2,8),true,(3001/31250)⟩, ⟨areaIndex (0,7,8),true,(99209/1000000)⟩, ⟨areaIndex (3,4,7),true,(12957/100000)⟩,
   ⟨areaIndex (4,5,7),false,(86453/200000)⟩, ⟨areaIndex (0,1,7),true,(155141/1000000)⟩, ⟨areaIndex (1,7,8),true,(62517/500000)⟩,
   ⟨areaIndex (2,7,8),true,(119587/1000000)⟩, ⟨areaIndex (4,5,8),true,(75261/500000)⟩, ⟨areaIndex (3,5,8),true,(38207/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[295, 13],⟨areaIndex (1,3,5),true,(726661/1000000)⟩⟩, .regular ⟨.polynomial 29,[296, 14],⟨areaIndex (2,3,5),true,(726661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[288, 9, 37],⟨areaIndex (1,3,7),false,(28927/50000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 11],⟨areaIndex (0,1,8),true,(47423/125000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 34, 297],⟨areaIndex (0,3,9),true,(81177/250000)⟩⟩, .regular ⟨.polynomial 34,[317, 13, 300],⟨areaIndex (1,3,7),true,(155517/500000)⟩⟩,
   .regular ⟨.polynomial 35,[317, 38, 21],⟨areaIndex (1,4,5),true,(92963/250000)⟩⟩, .regular ⟨.polynomial 36,[312, 16, 302],⟨areaIndex (2,3,7),true,(305587/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[309, 17, 21],⟨areaIndex (2,5,8),true,(169699/500000)⟩⟩, .regular ⟨.polynomial 48,[310, 28, 40],⟨areaIndex (2,5,9),true,(4223/10000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 303, 299],⟨areaIndex (3,5,9),true,(84707/250000)⟩⟩, .regular ⟨.polynomial 38,[21, 301, 300],⟨areaIndex (4,5,9),true,(168261/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(168261/500000)⟩, ⟨areaIndex (3,5,9),true,(84707/250000)⟩, ⟨areaIndex (2,5,9),true,(4223/10000)⟩,
   ⟨areaIndex (2,5,8),true,(169699/500000)⟩, ⟨areaIndex (2,3,7),true,(305587/1000000)⟩, ⟨areaIndex (1,4,5),true,(92963/250000)⟩,
   ⟨areaIndex (1,3,7),true,(155517/500000)⟩, ⟨areaIndex (0,3,9),true,(81177/250000)⟩, ⟨areaIndex (0,1,8),true,(47423/125000)⟩,
   ⟨areaIndex (1,3,7),false,(28927/50000)⟩, ⟨areaIndex (2,3,5),true,(726661/1000000)⟩, ⟨areaIndex (1,3,5),true,(726661/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 1,[348, 316, 12, 327, 292],⟨areaIndex (1,2,3),true,(5307/50000)⟩⟩, .regular ⟨.polynomial 3,[14, 308, 48, 325, 10],⟨areaIndex (0,3,8),true,(135971/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 309, 326, 28, 11],⟨areaIndex (3,5,8),true,(152859/1000000)⟩⟩, .regular ⟨.polynomial 40,[347, 313, 341, 13, 253],⟨areaIndex (0,3,5),true,(52863/500000)⟩⟩,
   .regular ⟨.polynomial 51,[342, 47, 340, 4, 22],⟨areaIndex (0,5,9),true,(100149/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 337, 5, 24, 42, 341, 285],⟨areaIndex (0,4,7),true,(124489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[350, 12, 319, 19, 342, 5, 291],⟨areaIndex (0,2,7),true,(6583/62500)⟩⟩, .regular ⟨.polynomial 50,[8, 336, 9, 13, 323, 51, 258],⟨areaIndex (1,7,9),true,(190473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[314, 352, 340, 18, 15, 321, 285],⟨areaIndex (0,3,7),true,(3671/25000)⟩⟩, .regular ⟨.polynomial 43,[357, 26, 8, 3, 21, 332, 307],⟨areaIndex (2,4,7),true,(10253/100000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 32, 21, 324, 44, 319, 261],⟨areaIndex (1,4,8),true,(51503/500000)⟩⟩, .regular ⟨.polynomial 13,[359, 37, 10, 347, 24, 324, 305],⟨areaIndex (1,5,7),true,(53231/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(53231/500000)⟩, ⟨areaIndex (1,4,8),true,(51503/500000)⟩, ⟨areaIndex (2,4,7),true,(10253/100000)⟩,
   ⟨areaIndex (0,3,7),true,(3671/25000)⟩, ⟨areaIndex (1,7,9),true,(190473/1000000)⟩, ⟨areaIndex (0,2,7),true,(6583/62500)⟩,
   ⟨areaIndex (0,4,7),true,(124489/1000000)⟩, ⟨areaIndex (0,5,9),true,(100149/1000000)⟩, ⟨areaIndex (0,3,5),true,(52863/500000)⟩,
   ⟨areaIndex (3,5,8),true,(152859/1000000)⟩, ⟨areaIndex (0,3,8),true,(135971/1000000)⟩, ⟨areaIndex (1,2,3),true,(5307/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[23, 344, 8, 4, 358, 318, 310],⟨areaIndex (5,7,9),true,(129093/1000000)⟩⟩, .regular ⟨.polynomial 46,[25, 314, 9, 42, 357, 318, 264],⟨areaIndex (0,8,9),true,(95797/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 315, 25, 43, 48, 319, 265],⟨areaIndex (1,8,9),true,(121997/1000000)⟩⟩, .regular ⟨.polynomial 14,[313, 34, 6],⟨areaIndex (1,3,7),false,(289249/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 348, 47],⟨areaIndex (0,2,9),true,(99663/250000)⟩⟩, .regular ⟨.polynomial 18,[340, 5, 44],⟨areaIndex (1,4,5),true,(371871/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 320],⟨areaIndex (1,4,9),true,(318003/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 332, 46],⟨areaIndex (2,4,5),true,(367939/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 325, 321],⟨areaIndex (3,5,9),true,(338859/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(5307/50000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(273339/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(632061/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(632061/1000000)⟩, ⟨areaIndex (3,4,5),false,(273339/1000000)⟩, ⟨areaIndex (1,2,5),true,(5307/50000)⟩,
   ⟨areaIndex (3,5,9),true,(338859/1000000)⟩, ⟨areaIndex (2,4,5),true,(367939/1000000)⟩, ⟨areaIndex (1,4,9),true,(318003/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(371871/1000000)⟩, ⟨areaIndex (0,2,9),true,(99663/250000)⟩, ⟨areaIndex (1,3,7),false,(289249/500000)⟩,
   ⟨areaIndex (1,8,9),true,(121997/1000000)⟩, ⟨areaIndex (0,8,9),true,(95797/1000000)⟩, ⟨areaIndex (5,7,9),true,(129093/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[322, 30, 15, 43, 7, 351, 340],⟨areaIndex (2,7,9),true,(200973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[323, 349, 23, 33, 369, 3, 276],⟨areaIndex (2,5,8),false,(322459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[324, 350, 24, 34, 9, 353, 342],⟨areaIndex (2,8,9),true,(31321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[322, 19, 359, 46, 317, 310],⟨areaIndex (3,7,9),false,(614003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[323, 20, 360, 47, 366, 10, 28],⟨areaIndex (4,5,7),true,(86263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[321, 4, 361, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(224317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[322, 5, 362, 23, 44, 33, 331],⟨areaIndex (5,7,8),true,(793/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 338, 51, 355, 44, 22],⟨areaIndex (0,3,8),true,(135987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 339, 52, 356, 43, 2],⟨areaIndex (3,5,8),true,(1911/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 340, 53, 357, 15, 343, 4],⟨areaIndex (4,5,8),true,(18827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[316, 5, 22, 357, 49, 348, 37],⟨areaIndex (2,7,8),true,(1869/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 344, 349, 352, 364, 41, 358],⟨areaIndex (1,7,8),true,(125081/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(125081/1000000)⟩, ⟨areaIndex (2,7,8),true,(1869/15625)⟩, ⟨areaIndex (4,5,8),true,(18827/125000)⟩,
   ⟨areaIndex (3,5,8),true,(1911/12500)⟩, ⟨areaIndex (0,3,8),true,(135987/1000000)⟩, ⟨areaIndex (5,7,8),true,(793/6250)⟩,
   ⟨areaIndex (3,5,7),true,(224317/1000000)⟩, ⟨areaIndex (4,5,7),true,(86263/500000)⟩, ⟨areaIndex (3,7,9),false,(614003/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(31321/250000)⟩, ⟨areaIndex (2,5,8),false,(322459/500000)⟩, ⟨areaIndex (2,7,9),true,(200973/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[287, 6, 349, 40, 384, 49, 382],⟨areaIndex (0,1,7),true,(77571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[288, 7, 350, 41, 287, 14],⟨areaIndex (4,5,7),false,(432179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 351, 358, 348, 347],⟨areaIndex (3,4,7),true,(129593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[315, 340, 344, 6, 30, 375, 371],⟨areaIndex (0,7,8),true,(99213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[316, 341, 345, 7, 39, 18, 367],⟨areaIndex (1,2,8),true,(96033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 341, 346, 348, 37, 377, 36],⟨areaIndex (0,5,8),true,(9601/100000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 349],⟨areaIndex (0,1,3),true,(699063/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 350],⟨areaIndex (0,2,3),true,(699063/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[351, 13],⟨areaIndex (1,3,5),true,(72673/100000)⟩⟩, .regular ⟨.polynomial 29,[352, 14],⟨areaIndex (2,3,5),true,(72673/100000)⟩⟩,
   .regular ⟨.polynomial 30,[344, 9, 37],⟨areaIndex (1,3,7),false,(578497/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 11],⟨areaIndex (0,1,8),true,(94859/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(94859/250000)⟩, ⟨areaIndex (1,3,7),false,(578497/1000000)⟩, ⟨areaIndex (2,3,5),true,(72673/100000)⟩,
   ⟨areaIndex (1,3,5),true,(72673/100000)⟩, ⟨areaIndex (0,2,3),true,(699063/1000000)⟩, ⟨areaIndex (0,1,3),true,(699063/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9601/100000)⟩, ⟨areaIndex (1,2,8),true,(96033/1000000)⟩, ⟨areaIndex (0,7,8),true,(99213/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129593/1000000)⟩, ⟨areaIndex (4,5,7),false,(432179/1000000)⟩, ⟨areaIndex (0,1,7),true,(77571/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[16, 34, 353],⟨areaIndex (0,3,9),true,(20299/62500)⟩⟩, .regular ⟨.polynomial 34,[373, 13, 356],⟨areaIndex (1,3,7),true,(311081/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[373, 38, 21],⟨areaIndex (1,4,5),true,(92997/250000)⟩⟩, .regular ⟨.polynomial 36,[368, 16, 358],⟨areaIndex (2,3,7),true,(19101/62500)⟩⟩,
   .regular ⟨.polynomial 37,[365, 17, 21],⟨areaIndex (2,5,8),true,(42437/125000)⟩⟩, .regular ⟨.polynomial 48,[366, 28, 40],⟨areaIndex (2,5,9),true,(211533/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 359, 355],⟨areaIndex (3,5,9),true,(1059/3125)⟩⟩, .regular ⟨.polynomial 38,[21, 357, 356],⟨areaIndex (4,5,9),true,(42077/125000)⟩⟩,
   .regular ⟨.polynomial 1,[404, 372, 12, 383, 348],⟨areaIndex (1,2,3),true,(106141/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 364, 48, 381, 10],⟨areaIndex (0,3,8),true,(33997/250000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 365, 382, 28, 11],⟨areaIndex (3,5,8),true,(152891/1000000)⟩⟩, .regular ⟨.polynomial 40,[403, 369, 397, 13, 309],⟨areaIndex (0,3,5),true,(52867/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(52867/500000)⟩, ⟨areaIndex (3,5,8),true,(152891/1000000)⟩, ⟨areaIndex (0,3,8),true,(33997/250000)⟩,
   ⟨areaIndex (1,2,3),true,(106141/1000000)⟩, ⟨areaIndex (4,5,9),true,(42077/125000)⟩, ⟨areaIndex (3,5,9),true,(1059/3125)⟩,
   ⟨areaIndex (2,5,9),true,(211533/500000)⟩, ⟨areaIndex (2,5,8),true,(42437/125000)⟩, ⟨areaIndex (2,3,7),true,(19101/62500)⟩,
   ⟨areaIndex (1,4,5),true,(92997/250000)⟩, ⟨areaIndex (1,3,7),true,(311081/1000000)⟩, ⟨areaIndex (0,3,9),true,(20299/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 51,[398, 47, 396, 4, 22],⟨areaIndex (0,5,9),true,(20043/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 393, 5, 24, 42, 397, 341],⟨areaIndex (0,4,7),true,(124563/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[406, 12, 375, 19, 398, 5, 347],⟨areaIndex (0,2,7),true,(26333/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 392, 9, 13, 379, 51, 314],⟨areaIndex (1,7,9),true,(38153/200000)⟩⟩,
   .regular ⟨.polynomial 10,[370, 408, 396, 18, 15, 377, 341],⟨areaIndex (0,3,7),true,(18357/125000)⟩⟩, .regular ⟨.polynomial 43,[413, 26, 8, 3, 21, 388, 363],⟨areaIndex (2,4,7),true,(51271/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 32, 21, 380, 44, 375, 317],⟨areaIndex (1,4,8),true,(6439/62500)⟩⟩, .regular ⟨.polynomial 13,[415, 37, 10, 403, 24, 380, 361],⟨areaIndex (1,5,7),true,(106469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 400, 8, 4, 414, 374, 366],⟨areaIndex (5,7,9),true,(64569/500000)⟩⟩, .regular ⟨.polynomial 46,[25, 370, 9, 42, 413, 374, 320],⟨areaIndex (0,8,9),true,(95819/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 371, 25, 43, 48, 375, 321],⟨areaIndex (1,8,9),true,(122149/1000000)⟩⟩, .regular ⟨.polynomial 14,[369, 34, 6],⟨areaIndex (1,3,7),false,(578481/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(578481/1000000)⟩, ⟨areaIndex (1,8,9),true,(122149/1000000)⟩, ⟨areaIndex (0,8,9),true,(95819/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(64569/500000)⟩, ⟨areaIndex (1,5,7),true,(106469/1000000)⟩, ⟨areaIndex (1,4,8),true,(6439/62500)⟩,
   ⟨areaIndex (2,4,7),true,(51271/500000)⟩, ⟨areaIndex (0,3,7),true,(18357/125000)⟩, ⟨areaIndex (1,7,9),true,(38153/200000)⟩,
   ⟨areaIndex (0,2,7),true,(26333/250000)⟩, ⟨areaIndex (0,4,7),true,(124563/1000000)⟩, ⟨areaIndex (0,5,9),true,(20043/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[9, 404, 47],⟨areaIndex (0,2,9),true,(79861/200000)⟩⟩, .regular ⟨.polynomial 18,[396, 5, 44],⟨areaIndex (1,4,5),true,(74399/200000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 3, 376],⟨areaIndex (1,4,9),true,(318173/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 388, 46],⟨areaIndex (2,4,5),true,(92017/250000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 381, 377],⟨areaIndex (3,5,9),true,(338891/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(106141/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(27327/100000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(157983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[378, 30, 15, 43, 7, 407, 396],⟨areaIndex (2,7,9),true,(10061/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[379, 405, 23, 33, 425, 3, 332],⟨areaIndex (2,5,8),false,(644899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[380, 406, 24, 34, 9, 409, 398],⟨areaIndex (2,8,9),true,(125353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[378, 19, 415, 46, 373, 366],⟨areaIndex (3,7,9),false,(307001/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(307001/500000)⟩, ⟨areaIndex (2,8,9),true,(125353/1000000)⟩, ⟨areaIndex (2,5,8),false,(644899/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10061/50000)⟩, ⟨areaIndex (2,3,4),false,(157983/250000)⟩, ⟨areaIndex (3,4,5),false,(27327/100000)⟩,
   ⟨areaIndex (1,2,5),true,(106141/1000000)⟩, ⟨areaIndex (3,5,9),true,(338891/1000000)⟩, ⟨areaIndex (2,4,5),true,(92017/250000)⟩,
   ⟨areaIndex (1,4,9),true,(318173/1000000)⟩, ⟨areaIndex (1,4,5),true,(74399/200000)⟩, ⟨areaIndex (0,2,9),true,(79861/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[379, 20, 416, 47, 422, 10, 28],⟨areaIndex (4,5,7),true,(172559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[377, 4, 417, 22, 25, 39, 8],⟨areaIndex (3,5,7),true,(112169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[378, 5, 418, 23, 44, 33, 387],⟨areaIndex (5,7,8),true,(15863/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[15, 394, 51, 411, 44, 22],⟨areaIndex (0,3,8),true,(67997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[16, 395, 52, 412, 43, 2],⟨areaIndex (3,5,8),true,(152899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[17, 396, 53, 413, 15, 399, 4],⟨areaIndex (4,5,8),true,(150643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[372, 5, 22, 413, 49, 404, 37],⟨areaIndex (2,7,8),true,(59813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 400, 405, 408, 420, 41, 414],⟨areaIndex (1,7,8),true,(62547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[343, 6, 405, 40, 440, 49, 438],⟨areaIndex (0,1,7),true,(155143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[344, 7, 406, 41, 343, 14],⟨areaIndex (4,5,7),false,(432149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 7, 3, 407, 414, 404, 403],⟨areaIndex (3,4,7),true,(129601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[371, 396, 400, 6, 30, 431, 427],⟨areaIndex (0,7,8),true,(19843/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19843/200000)⟩, ⟨areaIndex (3,4,7),true,(129601/1000000)⟩, ⟨areaIndex (4,5,7),false,(432149/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(155143/1000000)⟩, ⟨areaIndex (1,7,8),true,(62547/500000)⟩, ⟨areaIndex (2,7,8),true,(59813/500000)⟩,
   ⟨areaIndex (4,5,8),true,(150643/1000000)⟩, ⟨areaIndex (3,5,8),true,(152899/1000000)⟩, ⟨areaIndex (0,3,8),true,(67997/500000)⟩,
   ⟨areaIndex (5,7,8),true,(15863/125000)⟩, ⟨areaIndex (3,5,7),true,(112169/500000)⟩, ⟨areaIndex (4,5,7),true,(172559/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[12, 396, 401, 403, 36, 432, 35],⟨areaIndex (0,5,8),true,(96021/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 404],⟨areaIndex (0,1,3),true,(139813/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 405],⟨areaIndex (0,2,3),true,(139813/200000)⟩⟩, .regular ⟨.polynomial 28,[406, 12],⟨areaIndex (1,3,5),true,(363377/500000)⟩⟩,
   .regular ⟨.polynomial 29,[407, 13],⟨areaIndex (2,3,5),true,(363377/500000)⟩⟩, .regular ⟨.polynomial 30,[399, 8, 36],⟨areaIndex (1,3,7),false,(7231/12500)⟩⟩,
   .regular ⟨.polynomial 31,[9, 6, 10],⟨areaIndex (0,1,8),true,(94863/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 33, 408],⟨areaIndex (0,3,9),true,(324813/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[428, 12, 411],⟨areaIndex (1,3,7),true,(155547/500000)⟩⟩, .regular ⟨.polynomial 35,[428, 37, 20],⟨areaIndex (1,4,5),true,(93007/250000)⟩⟩,
   .regular ⟨.polynomial 36,[423, 15, 413],⟨areaIndex (2,3,7),true,(152813/500000)⟩⟩, .regular ⟨.polynomial 37,[420, 16, 20],⟨areaIndex (2,5,8),true,(33953/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33953/100000)⟩, ⟨areaIndex (2,3,7),true,(152813/500000)⟩, ⟨areaIndex (1,4,5),true,(93007/250000)⟩,
   ⟨areaIndex (1,3,7),true,(155547/500000)⟩, ⟨areaIndex (0,3,9),true,(324813/1000000)⟩, ⟨areaIndex (0,1,8),true,(94863/250000)⟩,
   ⟨areaIndex (1,3,7),false,(7231/12500)⟩, ⟨areaIndex (2,3,5),true,(363377/500000)⟩, ⟨areaIndex (1,3,5),true,(363377/500000)⟩,
   ⟨areaIndex (0,2,3),true,(139813/200000)⟩, ⟨areaIndex (0,1,3),true,(139813/200000)⟩, ⟨areaIndex (0,5,8),true,(96021/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 48,[421, 27, 39],⟨areaIndex (2,5,9),true,(211679/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 414, 410],⟨areaIndex (3,5,9),true,(338899/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 412, 411],⟨areaIndex (4,5,9),true,(336643/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 418, 46, 435, 9],⟨areaIndex (0,3,8),true,(27199/200000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 419, 436, 26, 10],⟨areaIndex (3,5,8),true,(152903/1000000)⟩⟩, .regular ⟨.polynomial 40,[457, 423, 451, 12, 363],⟨areaIndex (0,3,5),true,(52869/500000)⟩⟩,
   .regular ⟨.polynomial 51,[452, 45, 450, 3, 20],⟨areaIndex (0,5,9),true,(100237/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 447, 4, 22, 40, 451, 395],⟨areaIndex (0,4,7),true,(31147/250000)⟩⟩,
   .regular ⟨.polynomial 9,[460, 11, 429, 18, 452, 59, 401],⟨areaIndex (0,2,7),true,(52667/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 446, 8, 12, 433, 49, 368],⟨areaIndex (1,7,9),true,(95437/500000)⟩⟩,
   .regular ⟨.polynomial 10,[424, 462, 450, 17, 14, 431, 395],⟨areaIndex (0,3,7),true,(73431/500000)⟩⟩, .regular ⟨.polynomial 43,[467, 24, 62, 3, 20, 442, 417],⟨areaIndex (2,4,7),true,(51273/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(51273/500000)⟩, ⟨areaIndex (0,3,7),true,(73431/500000)⟩, ⟨areaIndex (1,7,9),true,(95437/500000)⟩,
   ⟨areaIndex (0,2,7),true,(52667/500000)⟩, ⟨areaIndex (0,4,7),true,(31147/250000)⟩, ⟨areaIndex (0,5,9),true,(100237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(52869/500000)⟩, ⟨areaIndex (3,5,8),true,(152903/1000000)⟩, ⟨areaIndex (0,3,8),true,(27199/200000)⟩,
   ⟨areaIndex (4,5,9),true,(336643/1000000)⟩, ⟨areaIndex (3,5,9),true,(338899/1000000)⟩, ⟨areaIndex (2,5,9),true,(211679/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[63, 30, 20, 434, 42, 429, 371],⟨areaIndex (1,4,8),true,(10303/100000)⟩⟩, .regular ⟨.polynomial 13,[469, 35, 64, 457, 23, 434, 415],⟨areaIndex (1,5,7),true,(106471/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 454, 8, 4, 468, 428, 420],⟨areaIndex (5,7,9),true,(64577/500000)⟩⟩, .regular ⟨.polynomial 46,[24, 424, 9, 40, 467, 428, 374],⟨areaIndex (0,8,9),true,(23957/250000)⟩⟩,
   .regular ⟨.polynomial 47,[67, 425, 24, 41, 46, 429, 375],⟨areaIndex (1,8,9),true,(3819/31250)⟩⟩, .regular ⟨.polynomial 14,[423, 32, 6],⟨areaIndex (1,3,7),false,(289237/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 458, 45],⟨areaIndex (0,2,9),true,(199777/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 419, 459],⟨areaIndex (2,7,9),false,(247833/500000)⟩⟩,
   .regular ⟨.polynomial 18,[451, 6, 43],⟨areaIndex (1,4,5),true,(37203/100000)⟩⟩, .regular ⟨.polynomial 19,[8, 4, 431],⟨areaIndex (1,4,9),true,(159119/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 443, 45],⟨areaIndex (2,4,5),true,(73621/200000)⟩⟩, .regular ⟨.polynomial 21,[18, 436, 432],⟨areaIndex (3,5,9),true,(338903/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(338903/1000000)⟩, ⟨areaIndex (2,4,5),true,(73621/200000)⟩, ⟨areaIndex (1,4,9),true,(159119/500000)⟩,
   ⟨areaIndex (1,4,5),true,(37203/100000)⟩, ⟨areaIndex (2,7,9),false,(247833/500000)⟩, ⟨areaIndex (0,2,9),true,(199777/500000)⟩,
   ⟨areaIndex (1,3,7),false,(289237/500000)⟩, ⟨areaIndex (1,8,9),true,(3819/31250)⟩, ⟨areaIndex (0,8,9),true,(23957/250000)⟩,
   ⟨areaIndex (5,7,9),true,(64577/500000)⟩, ⟨areaIndex (1,5,7),true,(106471/1000000)⟩, ⟨areaIndex (1,4,8),true,(10303/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(136623/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(126379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[432, 29, 15, 41, 7, 461, 450],⟨areaIndex (2,7,9),true,(6291/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,9, false⟩,[433, 30, 16, 42, 423, 416, 443],⟨areaIndex (4,7,9),false,(27003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[434, 460, 24, 33, 480, 58, 387],⟨areaIndex (2,5,8),false,(644891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[435, 461, 25, 34, 10, 464, 453],⟨areaIndex (2,8,9),true,(125379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[433, 20, 470, 45, 428, 421],⟨areaIndex (3,7,9),false,(614001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[434, 21, 471, 46, 477, 10, 28],⟨areaIndex (4,5,7),true,(172569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[432, 5, 472, 23, 26, 39, 8],⟨areaIndex (3,5,7),true,(224347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[433, 6, 473, 24, 44, 33, 442],⟨areaIndex (5,7,8),true,(1983/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[16, 449, 50, 466, 44, 23],⟨areaIndex (0,3,8),true,(135997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[17, 450, 51, 467, 43, 2],⟨areaIndex (3,5,8),true,(76453/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(76453/500000)⟩, ⟨areaIndex (0,3,8),true,(135997/1000000)⟩, ⟨areaIndex (5,7,8),true,(1983/15625)⟩,
   ⟨areaIndex (3,5,7),true,(224347/1000000)⟩, ⟨areaIndex (4,5,7),true,(172569/1000000)⟩, ⟨areaIndex (3,7,9),false,(614001/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(125379/1000000)⟩, ⟨areaIndex (2,5,8),false,(644891/1000000)⟩, ⟨areaIndex (4,7,9),false,(27003/40000)⟩,
   ⟨areaIndex (2,7,9),true,(6291/31250)⟩, ⟨areaIndex (2,3,4),false,(126379/200000)⟩, ⟨areaIndex (3,4,5),false,(136623/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[18, 451, 52, 468, 15, 454, 4],⟨areaIndex (4,5,8),true,(150651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[427, 5, 23, 468, 104, 459, 37],⟨areaIndex (2,7,8),true,(11963/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 455, 460, 463, 475, 41, 469],⟨areaIndex (1,7,8),true,(62549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[398, 6, 460, 40, 398],⟨areaIndex (2,3,7),false,(589653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[399, 7, 461, 41, 398, 15],⟨areaIndex (4,5,7),false,(432139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[1, 456, 3, 466, 427, 21],⟨areaIndex (2,8,9),false,(416159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[13, 8, 4, 463, 470, 460, 459],⟨areaIndex (3,4,7),true,(32401/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[427, 452, 456, 7, 32, 487, 483],⟨areaIndex (0,7,8),true,(6201/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[13, 452, 457, 459, 38, 488, 37],⟨areaIndex (0,5,8),true,(3841/40000)⟩⟩, .regular ⟨.polynomial 26,[1, 460],⟨areaIndex (0,1,3),true,(349533/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 461],⟨areaIndex (0,2,3),true,(349533/500000)⟩⟩, .regular ⟨.polynomial 28,[462, 13],⟨areaIndex (1,3,5),true,(363381/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(363381/500000)⟩, ⟨areaIndex (0,2,3),true,(349533/500000)⟩, ⟨areaIndex (0,1,3),true,(349533/500000)⟩,
   ⟨areaIndex (0,5,8),true,(3841/40000)⟩, ⟨areaIndex (0,7,8),true,(6201/62500)⟩, ⟨areaIndex (3,4,7),true,(32401/250000)⟩,
   ⟨areaIndex (2,8,9),false,(416159/1000000)⟩, ⟨areaIndex (4,5,7),false,(432139/1000000)⟩, ⟨areaIndex (2,3,7),false,(589653/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62549/500000)⟩, ⟨areaIndex (2,7,8),true,(11963/100000)⟩, ⟨areaIndex (4,5,8),true,(150651/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 29,[463, 14],⟨areaIndex (2,3,5),true,(363381/500000)⟩⟩, .regular ⟨.polynomial 31,[64, 5, 10],⟨areaIndex (0,1,8),true,(379457/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[41, 490, 23],⟨areaIndex (0,2,9),true,(199823/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 35, 464],⟨areaIndex (0,3,9),true,(12993/40000)⟩⟩,
   .regular ⟨.polynomial 34,[484, 13, 467],⟨areaIndex (1,3,7),true,(155549/500000)⟩⟩, .regular ⟨.polynomial 35,[484, 39, 21],⟨areaIndex (1,4,5),true,(9301/25000)⟩⟩,
   .regular ⟨.polynomial 36,[479, 16, 469],⟨areaIndex (2,3,7),true,(30563/100000)⟩⟩, .regular ⟨.polynomial 37,[476, 17, 21],⟨areaIndex (2,5,8),true,(169771/500000)⟩⟩,
   .regular ⟨.polynomial 48,[477, 29, 41],⟨areaIndex (2,5,9),true,(211733/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 470, 466],⟨areaIndex (3,5,9),true,(169453/500000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 468, 467],⟨areaIndex (4,5,9),true,(336651/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 474, 491, 26, 41],⟨areaIndex (3,5,8),true,(152907/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(152907/1000000)⟩, ⟨areaIndex (4,5,9),true,(336651/1000000)⟩, ⟨areaIndex (3,5,9),true,(169453/500000)⟩,
   ⟨areaIndex (2,5,9),true,(211733/500000)⟩, ⟨areaIndex (2,5,8),true,(169771/500000)⟩, ⟨areaIndex (2,3,7),true,(30563/100000)⟩,
   ⟨areaIndex (1,4,5),true,(9301/25000)⟩, ⟨areaIndex (1,3,7),true,(155549/500000)⟩, ⟨areaIndex (0,3,9),true,(12993/40000)⟩,
   ⟨areaIndex (0,2,9),true,(199823/500000)⟩, ⟨areaIndex (0,1,8),true,(379457/1000000)⟩, ⟨areaIndex (2,3,5),true,(363381/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 40,[512, 478, 506, 11, 418],⟨areaIndex (0,3,5),true,(105739/1000000)⟩⟩, .regular ⟨.polynomial 51,[507, 46, 505, 2, 20],⟨areaIndex (0,5,9),true,(20049/200000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 502, 3, 77, 40, 506, 450],⟨areaIndex (0,4,7),true,(124597/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 500, 6, 10, 487, 49, 422],⟨areaIndex (1,7,9),true,(95457/500000)⟩⟩,
   .regular ⟨.polynomial 10,[478, 516, 504, 15, 12, 485, 449],⟨areaIndex (0,3,7),true,(9179/62500)⟩⟩, .regular ⟨.polynomial 43,[521, 22, 116, 2, 18, 496, 471],⟨areaIndex (2,4,7),true,(102547/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 29, 18, 488, 96, 483, 425],⟨areaIndex (1,4,8),true,(12879/125000)⟩⟩, .regular ⟨.polynomial 13,[523, 34, 118, 511, 21, 488, 469],⟨areaIndex (1,5,7),true,(13309/125000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 508, 7, 4, 522, 482, 474],⟨areaIndex (5,7,9),true,(3229/25000)⟩⟩, .regular ⟨.polynomial 46,[22, 478, 8, 39, 521, 482, 428],⟨areaIndex (0,8,9),true,(95831/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[121, 479, 22, 40, 100, 483, 429],⟨areaIndex (1,8,9),true,(12223/100000)⟩⟩, .regular ⟨.polynomial 14,[477, 86, 6],⟨areaIndex (1,3,7),false,(72309/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(72309/125000)⟩, ⟨areaIndex (1,8,9),true,(12223/100000)⟩, ⟨areaIndex (0,8,9),true,(95831/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3229/25000)⟩, ⟨areaIndex (1,5,7),true,(13309/125000)⟩, ⟨areaIndex (1,4,8),true,(12879/125000)⟩,
   ⟨areaIndex (2,4,7),true,(102547/1000000)⟩, ⟨areaIndex (0,3,7),true,(9179/62500)⟩, ⟨areaIndex (1,7,9),true,(95457/500000)⟩,
   ⟨areaIndex (0,4,7),true,(124597/1000000)⟩, ⟨areaIndex (0,5,9),true,(20049/200000)⟩, ⟨areaIndex (0,3,5),true,(105739/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 18,[503, 4, 40],⟨areaIndex (1,4,5),true,(372041/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 2, 483],⟨areaIndex (1,4,9),true,(159131/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 495, 42],⟨areaIndex (2,4,5),true,(92029/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 488, 484],⟨areaIndex (3,5,9),true,(338907/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27],⟨areaIndex (3,4,5),false,(136619/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(157971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[484, 25, 13, 93, 27, 513, 502],⟨areaIndex (2,7,9),true,(100673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[485, 511, 44, 29, 531, 109, 438],⟨areaIndex (2,5,8),false,(80611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[486, 512, 45, 30, 29, 515, 504],⟨areaIndex (2,8,9),true,(125389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[484, 17, 521, 96, 527, 8, 22],⟨areaIndex (4,5,7),true,(43143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[482, 3, 522, 73, 21, 33, 6],⟨areaIndex (3,5,7),true,(224349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[483, 4, 523, 74, 38, 27, 492],⟨areaIndex (5,7,8),true,(25383/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25383/200000)⟩, ⟨areaIndex (3,5,7),true,(224349/1000000)⟩, ⟨areaIndex (4,5,7),true,(43143/250000)⟩,
   ⟨areaIndex (2,8,9),true,(125389/1000000)⟩, ⟨areaIndex (2,5,8),false,(80611/125000)⟩, ⟨areaIndex (2,7,9),true,(100673/500000)⟩,
   ⟨areaIndex (2,3,4),false,(157971/250000)⟩, ⟨areaIndex (3,4,5),false,(136619/500000)⟩, ⟨areaIndex (3,5,9),true,(338907/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(92029/250000)⟩, ⟨areaIndex (1,4,9),true,(159131/500000)⟩, ⟨areaIndex (1,4,5),true,(372041/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[12, 499, 45, 516, 38, 19],⟨areaIndex (0,3,8),true,(67999/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[13, 500, 46, 517, 37, 2],⟨areaIndex (3,5,8),true,(38227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[14, 501, 47, 518, 13, 504, 4],⟨areaIndex (4,5,8),true,(150653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[477, 5, 19, 518, 154, 509, 31],⟨areaIndex (2,7,8),true,(119631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 505, 510, 513, 525, 35, 519],⟨areaIndex (1,7,8),true,(125099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[448, 6, 510, 34, 447, 12],⟨areaIndex (4,5,7),false,(86427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 6, 2, 511, 518, 508, 507],⟨areaIndex (3,4,7),true,(25921/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[60, 499, 504, 506, 30, 535, 29],⟨areaIndex (0,5,8),true,(48013/500000)⟩⟩,
   .regular ⟨.polynomial 28,[507, 8],⟨areaIndex (1,3,5),true,(145353/200000)⟩⟩, .regular ⟨.polynomial 29,[508, 9],⟨areaIndex (2,3,5),true,(145353/200000)⟩⟩,
   .regular ⟨.polynomial 31,[109, 50, 5],⟨areaIndex (0,1,8),true,(189729/500000)⟩⟩, .regular ⟨.polynomial 52,[86, 51, 7],⟨areaIndex (0,2,8),true,(324181/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(324181/1000000)⟩, ⟨areaIndex (0,1,8),true,(189729/500000)⟩, ⟨areaIndex (2,3,5),true,(145353/200000)⟩,
   ⟨areaIndex (1,3,5),true,(145353/200000)⟩, ⟨areaIndex (0,5,8),true,(48013/500000)⟩, ⟨areaIndex (3,4,7),true,(25921/200000)⟩,
   ⟨areaIndex (4,5,7),false,(86427/200000)⟩, ⟨areaIndex (1,7,8),true,(125099/1000000)⟩, ⟨areaIndex (2,7,8),true,(119631/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(150653/1000000)⟩, ⟨areaIndex (3,5,8),true,(38227/250000)⟩, ⟨areaIndex (0,3,8),true,(67999/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 32,[87, 536, 17],⟨areaIndex (0,2,9),true,(1249/3125)⟩⟩, .regular ⟨.polynomial 33,[12, 27, 510],⟨areaIndex (0,3,9),true,(324829/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[530, 9, 513],⟨areaIndex (1,3,7),true,(311099/1000000)⟩⟩, .regular ⟨.polynomial 35,[530, 31, 17],⟨areaIndex (1,4,5),true,(93011/250000)⟩⟩,
   .regular ⟨.polynomial 36,[525, 12, 515],⟨areaIndex (2,3,7),true,(305631/1000000)⟩⟩, .regular ⟨.polynomial 37,[522, 13, 17],⟨areaIndex (2,5,8),true,(169773/500000)⟩⟩,
   .regular ⟨.polynomial 48,[523, 23, 33],⟨areaIndex (2,5,9),true,(211753/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 516, 512],⟨areaIndex (3,5,9),true,(84727/250000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 514, 513],⟨areaIndex (4,5,9),true,(336653/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 520, 537, 22, 33],⟨areaIndex (3,5,8),true,(152909/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[552, 37, 550, 1, 16],⟨areaIndex (0,5,9),true,(100247/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 547, 2, 122, 33, 551, 495],⟨areaIndex (0,4,7),true,(623/5000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(623/5000)⟩, ⟨areaIndex (0,5,9),true,(100247/1000000)⟩, ⟨areaIndex (3,5,8),true,(152909/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(336653/1000000)⟩, ⟨areaIndex (3,5,9),true,(84727/250000)⟩, ⟨areaIndex (2,5,9),true,(211753/500000)⟩,
   ⟨areaIndex (2,5,8),true,(169773/500000)⟩, ⟨areaIndex (2,3,7),true,(305631/1000000)⟩, ⟨areaIndex (1,4,5),true,(93011/250000)⟩,
   ⟨areaIndex (1,3,7),true,(311099/1000000)⟩, ⟨areaIndex (0,3,9),true,(324829/1000000)⟩, ⟨areaIndex (0,2,9),true,(1249/3125)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[4, 545, 5, 9, 532, 40, 467],⟨areaIndex (1,7,9),true,(190929/1000000)⟩⟩, .regular ⟨.polynomial 10,[523, 561, 549, 15, 11, 530, 494],⟨areaIndex (0,3,7),true,(29373/200000)⟩⟩,
   .regular ⟨.polynomial 43,[566, 19, 161, 2, 63, 541, 516],⟨areaIndex (2,4,7),true,(25637/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 551, 50, 2, 565, 525, 517],⟨areaIndex (5,7,9),true,(64581/500000)⟩⟩,
   .regular ⟨.polynomial 46,[65, 521, 51, 31, 564, 525, 471],⟨areaIndex (0,8,9),true,(95833/1000000)⟩⟩, .regular ⟨.polynomial 47,[164, 522, 20, 32, 143, 526, 472],⟨areaIndex (1,8,9),true,(61119/500000)⟩⟩,
   .regular ⟨.polynomial 14,[520, 129, 15],⟨areaIndex (0,3,7),false,(414237/1000000)⟩⟩, .regular ⟨.polynomial 14,[521, 130, 5],⟨areaIndex (1,3,7),false,(578471/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[522, 21, 548],⟨areaIndex (0,3,8),false,(408021/1000000)⟩⟩, .regular ⟨.polynomial 54,[132, 9, 548],⟨areaIndex (0,1,4),true,(372743/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[109, 10, 7],⟨areaIndex (0,2,4),true,(166241/500000)⟩⟩, .regular ⟨.polynomial 56,[3, 551, 534],⟨areaIndex (1,7,8),false,(392471/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(392471/1000000)⟩, ⟨areaIndex (0,2,4),true,(166241/500000)⟩, ⟨areaIndex (0,1,4),true,(372743/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(408021/1000000)⟩, ⟨areaIndex (1,3,7),false,(578471/1000000)⟩, ⟨areaIndex (0,3,7),false,(414237/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(61119/500000)⟩, ⟨areaIndex (0,8,9),true,(95833/1000000)⟩, ⟨areaIndex (5,7,9),true,(64581/500000)⟩,
   ⟨areaIndex (2,4,7),true,(25637/250000)⟩, ⟨areaIndex (0,3,7),true,(29373/200000)⟩, ⟨areaIndex (1,7,9),true,(190929/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 19,[53, 6, 530],⟨areaIndex (1,4,9),true,(31827/100000)⟩⟩, .regular ⟨.polynomial 57,[53, 12, 9],⟨areaIndex (1,5,9),true,(426563/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[481, 21, 543],⟨areaIndex (3,5,7),false,(508369/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 544, 41],⟨areaIndex (2,4,5),true,(9203/25000)⟩⟩,
   .regular ⟨.polynomial 59,[545, 45, 12],⟨areaIndex (2,5,9),true,(105877/250000)⟩⟩, .regular ⟨.polynomial 21,[19, 538, 534],⟨areaIndex (3,5,9),true,(338909/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [540, 10] ⟨areaIndex (1,3,9),true,(24247/200000)⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (3,4,5),false,(54647/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(15797/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[535, 30, 19, 144, 534, 528],⟨areaIndex (0,4,7),false,(124109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[536, 31, 20, 145, 33, 565, 554],⟨areaIndex (2,7,9),true,(201359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[537, 563, 46, 36, 587, 533],⟨areaIndex (0,2,8),false,(651027/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(651027/1000000)⟩, ⟨areaIndex (2,7,9),true,(201359/1000000)⟩, ⟨areaIndex (0,4,7),false,(124109/250000)⟩,
   ⟨areaIndex (2,3,4),false,(15797/25000)⟩, ⟨areaIndex (3,4,5),false,(54647/200000)⟩, ⟨areaIndex (1,3,9),true,(24247/200000)⟩,
   ⟨areaIndex (3,5,9),true,(338909/1000000)⟩, ⟨areaIndex (2,5,9),true,(105877/250000)⟩, ⟨areaIndex (2,4,5),true,(9203/25000)⟩,
   ⟨areaIndex (3,5,7),false,(508369/1000000)⟩, ⟨areaIndex (1,5,9),true,(426563/1000000)⟩, ⟨areaIndex (1,4,9),true,(31827/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[538, 564, 47, 37, 584, 162, 491],⟨areaIndex (2,5,8),false,(644887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[539, 565, 48, 38, 36, 568, 557],⟨areaIndex (2,8,9),true,(7837/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,2, true⟩,[534, 3, 574, 125, 534],⟨areaIndex (0,2,7),false,(399641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[535, 4, 575, 126, 74, 41, 9],⟨areaIndex (3,5,7),true,(4487/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[536, 5, 576, 127, 44, 34, 545],⟨areaIndex (5,7,8),true,(31729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[21, 552, 48, 569, 91, 27],⟨areaIndex (0,3,8),true,(135999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,7, true⟩,[22, 553, 49, 570, 153, 23],⟨areaIndex (0,7,8),false,(256103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[23, 554, 50, 571, 577, 10, 28],⟨areaIndex (2,4,8),false,(39727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[24, 555, 51, 572, 40, 558, 58],⟨areaIndex (4,5,8),true,(75327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[531, 59, 73, 572, 208, 563, 39],⟨areaIndex (2,7,8),true,(7477/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[501, 6, 563, 41, 501],⟨areaIndex (2,3,7),false,(11793/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[502, 37, 41, 568, 501, 15],⟨areaIndex (4,5,8),false,(239723/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(239723/500000)⟩, ⟨areaIndex (2,3,7),false,(11793/20000)⟩, ⟨areaIndex (2,7,8),true,(7477/62500)⟩,
   ⟨areaIndex (4,5,8),true,(75327/500000)⟩, ⟨areaIndex (2,4,8),false,(39727/100000)⟩, ⟨areaIndex (0,7,8),false,(256103/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(135999/1000000)⟩, ⟨areaIndex (5,7,8),true,(31729/250000)⟩, ⟨areaIndex (3,5,7),true,(4487/20000)⟩,
   ⟨areaIndex (0,2,7),false,(399641/1000000)⟩, ⟨areaIndex (2,8,9),true,(7837/62500)⟩, ⟨areaIndex (2,5,8),false,(644887/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,1,3, true⟩,[1, 559, 2, 569, 195, 28],⟨areaIndex (1,3,8),false,(35313/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(35313/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(12223797053/20000000000)⟩, ⟨areaIndex (0,1,3),true,(349533/500000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,4),true,(372743/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(17695120143/50000000000)⟩, ⟨areaIndex (0,1,7),true,(155143/1000000)⟩, ⟨areaIndex (0,2,4),true,(166241/500000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(5283393881/10000000000)⟩, ⟨areaIndex (0,2,7),true,(52667/500000)⟩,
   ⟨areaIndex (0,2,7),false,(399641/1000000)⟩, ⟨areaIndex (0,2,8),true,(324181/1000000)⟩, ⟨areaIndex (0,2,8),false,(651027/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(1249/3125)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,5),true,(105739/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(29373/200000)⟩, ⟨areaIndex (0,3,8),true,(135999/1000000)⟩, ⟨areaIndex (0,3,8),false,(408021/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(5283393881/10000000000)⟩, ⟨areaIndex (0,4,7),true,(623/5000)⟩,
   ⟨areaIndex (0,4,7),false,(124109/250000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(100247/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6201/62500)⟩, ⟨areaIndex (0,7,8),false,(256103/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(95833/1000000)⟩, ⟨areaIndex (1,2,3),true,(106141/1000000)⟩, ⟨areaIndex (1,2,3),false,(65811013/100000000)⟩,
   ⟨areaIndex (1,2,5),true,(106141/1000000)⟩, ⟨areaIndex (1,2,5),false,(72559/100000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(145353/200000)⟩, ⟨areaIndex (1,3,5),false,(197116907/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(311099/1000000)⟩, ⟨areaIndex (1,3,7),false,(578471/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),false,(35313/100000)⟩, ⟨areaIndex (1,3,9),true,(24247/200000)⟩, ⟨areaIndex (1,3,9),false,(131621322171/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(93011/250000)⟩, ⟨areaIndex (1,4,5),false,(176119/200000)⟩, ⟨areaIndex (1,4,9),true,(31827/100000)⟩,
   ⟨areaIndex (1,4,9),false,(20982989703/25000000000)⟩, ⟨areaIndex (1,5,9),true,(426563/1000000)⟩, ⟨areaIndex (1,5,9),false,(186881027821/200000000000)⟩,
   ⟨areaIndex (1,7,8),true,(125099/1000000)⟩, ⟨areaIndex (1,7,8),false,(392471/1000000)⟩, ⟨areaIndex (1,7,9),true,(190929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,4),false,(15797/25000)⟩, ⟨areaIndex (2,3,5),true,(145353/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(305631/1000000)⟩, ⟨areaIndex (2,3,7),false,(11793/20000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(122276153/250000000)⟩, ⟨areaIndex (2,4,5),true,(9203/25000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(39727/100000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(169773/500000)⟩, ⟨areaIndex (2,5,8),false,(644887/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(105877/250000)⟩, ⟨areaIndex (2,5,9),false,(210644353/250000000)⟩, ⟨areaIndex (2,7,8),true,(7477/62500)⟩,
   ⟨areaIndex (2,7,9),true,(201359/1000000)⟩, ⟨areaIndex (2,8,9),true,(7837/62500)⟩, ⟨areaIndex (2,8,9),false,(416159/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(54647/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(4487/20000)⟩, ⟨areaIndex (3,5,7),false,(508369/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(75327/500000)⟩,
   ⟨areaIndex (4,5,8),false,(239723/500000)⟩, ⟨areaIndex (4,5,9),true,(336653/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),false,(27003/40000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(31729/250000)⟩,
   ⟨areaIndex (5,7,9),true,(64581/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmppmStage2
