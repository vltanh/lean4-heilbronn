module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((85821/500000),(7689/10000)), ((11227/100000),(201211/500000)), ((504751/1000000),(881577/1000000)), ((39677/62500),(907/1000)), ((11227/100000),(42463/62500)), ((39677/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((352097/1000000),(760217/1000000)), ((140281/1000000),(539277/1000000)), ((353247/1000000),(907/1000)), ((49119/125000),(801157/1000000)), ((71/100),(1)), ((30221/250000),(103427/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(127331728687/250000000000)⟩, ⟨areaIndex (3,5,9),false,(406543/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(151254681677/200000000000)⟩, ⟨areaIndex (2,4,5),false,(47077103087/62500000000)⟩, ⟨areaIndex (2,3,5),false,(953058157/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(851229267/1000000000)⟩, ⟨areaIndex (1,4,5),false,(42463/62500)⟩, ⟨areaIndex (1,3,5),false,(98955889/100000000)⟩,
   ⟨areaIndex (1,3,4),false,(88773/100000)⟩, ⟨areaIndex (1,2,5),false,(769307/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(26963855977/31250000000)⟩, ⟨areaIndex (0,3,9),false,(196529/250000)⟩, ⟨areaIndex (0,3,5),false,(414179/500000)⟩,
   ⟨areaIndex (0,2,9),false,(128364272897/200000000000)⟩, ⟨areaIndex (0,2,5),false,(365130680283/500000000000)⟩, ⟨areaIndex (0,2,4),false,(423438154251/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,9),false,(14812686869/20000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,2),false,(5915201523/10000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(39677/62500)⟩, ⟨areaIndex (1,3,4),true,(173175849/500000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(85796097/625000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(11227/100000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (127331728687/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406543/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (151254681677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (47077103087/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953058157/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (851229267/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (42463/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98955889/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (88773/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (769307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (26963855977/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (196529/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (414179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (128364272897/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (365130680283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (423438154251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (14812686869/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (5915201523/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (39677/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (173175849/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (85796097/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (11227/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 1 2 3 5 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 4 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 5 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 0 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 2 3 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,1,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 7 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 1 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 1 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 9 0 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 8 9 0 2 3 4

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 0 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,3,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,4,7)

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 34, 38, 35, 4],⟨areaIndex (2,3,7),true,(60067/500000)⟩⟩, .regular ⟨.polynomial 1,[60, 42, 53, 47, 21],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 31, 53, 45, 9],⟨areaIndex (0,3,5),true,(24907/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 67, 36, 66, 1, 64, 8],⟨areaIndex (0,1,8),true,(101459/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 46, 38, 48, 39, 47, 15],⟨areaIndex (4,5,7),true,(168871/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 46, 37, 48, 38, 47, 16],⟨areaIndex (5,7,8),true,(134921/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 43, 53, 44, 54, 5, 24],⟨areaIndex (5,7,9),true,(94721/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 41, 35, 65, 60, 43, 12],⟨areaIndex (0,4,7),true,(24459/200000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 30, 45, 58, 63, 35, 21],⟨areaIndex (2,4,8),true,(126111/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 39, 45, 32, 47, 31, 15],⟨areaIndex (5,8,9),true,(7279/62500)⟩⟩,
   .regular ⟨.polynomial 10,[6, 62, 51],⟨areaIndex (0,1,3),true,(287459/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 3, 46],⟨areaIndex (0,2,4),true,(61659/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(61659/200000)⟩, ⟨areaIndex (0,1,3),true,(287459/1000000)⟩, ⟨areaIndex (5,8,9),true,(7279/62500)⟩,
   ⟨areaIndex (2,4,8),true,(126111/1000000)⟩, ⟨areaIndex (0,4,7),true,(24459/200000)⟩, ⟨areaIndex (5,7,9),true,(94721/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(134921/1000000)⟩, ⟨areaIndex (4,5,7),true,(168871/1000000)⟩, ⟨areaIndex (0,1,8),true,(101459/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(24907/250000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(60067/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 54, 11],⟨areaIndex (1,2,3),true,(153067/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 4, 40],⟨areaIndex (2,3,4),true,(10277/31250)⟩⟩,
   .regular ⟨.polynomial 14,[49, 48, 9],⟨areaIndex (2,4,5),true,(354871/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 47, 9],⟨areaIndex (2,5,8),true,(320921/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 47, 9],⟨areaIndex (2,5,9),true,(280721/1000000)⟩⟩, .regular ⟨.polynomial 17,[42, 41, 11],⟨areaIndex (3,5,7),true,(320921/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 41, 8],⟨areaIndex (3,5,9),true,(4726/15625)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(153067/500000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(20973/31250)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(645129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[43, 64, 75, 19, 82, 10],⟨areaIndex (2,3,8),true,(56407/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(56407/500000)⟩, ⟨areaIndex (2,3,4),false,(645129/1000000)⟩, ⟨areaIndex (2,4,5),false,(20973/31250)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(153067/500000)⟩, ⟨areaIndex (3,5,9),true,(4726/15625)⟩,
   ⟨areaIndex (3,5,7),true,(320921/1000000)⟩, ⟨areaIndex (2,5,9),true,(280721/1000000)⟩, ⟨areaIndex (2,5,8),true,(320921/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(354871/1000000)⟩, ⟨areaIndex (2,3,4),true,(10277/31250)⟩, ⟨areaIndex (1,2,3),true,(153067/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 23, 77, 81, 75, 9, 53],⟨areaIndex (4,5,7),true,(21879/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[43, 1, 77, 81, 76, 10, 54],⟨areaIndex (4,5,8),true,(15043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[37, 25, 68, 71, 88, 14, 80],⟨areaIndex (0,4,7),true,(141889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[38, 26, 69, 72, 88, 85, 24],⟨areaIndex (0,5,7),true,(1467/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 53, 12, 4, 92, 17, 89],⟨areaIndex (0,1,8),true,(40451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 63, 64, 47, 83, 26],⟨areaIndex (0,3,7),false,(610983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 5, 64, 65, 16, 68],⟨areaIndex (2,3,7),true,(141739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 6, 65, 66, 10, 60],⟨areaIndex (3,5,7),false,(321373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 7, 66, 67, 69, 58, 13],⟨areaIndex (3,7,9),true,(147799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[36, 26, 64, 67, 97, 94, 93],⟨areaIndex (0,1,7),true,(3621/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[37, 27, 65, 68, 25, 8, 56],⟨areaIndex (4,7,8),true,(100509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[37, 57, 58, 62, 94, 23, 90],⟨areaIndex (0,2,8),true,(169269/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(169269/500000)⟩, ⟨areaIndex (4,7,8),true,(100509/1000000)⟩, ⟨areaIndex (0,1,7),true,(3621/31250)⟩,
   ⟨areaIndex (3,7,9),true,(147799/1000000)⟩, ⟨areaIndex (3,5,7),false,(321373/500000)⟩, ⟨areaIndex (2,3,7),true,(141739/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(610983/1000000)⟩, ⟨areaIndex (0,1,8),true,(40451/250000)⟩, ⟨areaIndex (0,5,7),true,(1467/15625)⟩,
   ⟨areaIndex (0,4,7),true,(141889/1000000)⟩, ⟨areaIndex (4,5,8),true,(15043/125000)⟩, ⟨areaIndex (4,5,7),true,(21879/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[38, 58, 59, 63, 89, 9, 83],⟨areaIndex (0,7,8),true,(31119/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[39, 59, 60, 64, 75, 22, 20],⟨areaIndex (2,5,8),true,(346039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 60, 61, 65, 7, 73, 69],⟨areaIndex (2,7,8),true,(99531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[41, 61, 62, 66, 21, 14, 32],⟨areaIndex (5,7,8),true,(27159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[8, 0, 64, 65, 78, 9],⟨areaIndex (2,3,8),true,(30231/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 1, 65, 66, 78, 24, 72],⟨areaIndex (2,8,9),true,(120161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 66],⟨areaIndex (0,2,3),true,(699381/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 67],⟨areaIndex (2,3,5),true,(699381/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 96, 85],⟨areaIndex (0,1,3),true,(86951/250000)⟩⟩, .regular ⟨.polynomial 25,[97, 8, 69],⟨areaIndex (0,3,7),true,(77619/250000)⟩⟩,
   .regular ⟨.polynomial 26,[91, 88, 15],⟨areaIndex (1,2,3),true,(327739/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 38, 74],⟨areaIndex (2,3,4),true,(68007/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(68007/200000)⟩, ⟨areaIndex (1,2,3),true,(327739/1000000)⟩, ⟨areaIndex (0,3,7),true,(77619/250000)⟩,
   ⟨areaIndex (0,1,3),true,(86951/250000)⟩, ⟨areaIndex (2,3,5),true,(699381/1000000)⟩, ⟨areaIndex (0,2,3),true,(699381/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120161/1000000)⟩, ⟨areaIndex (2,3,8),true,(30231/250000)⟩, ⟨areaIndex (5,7,8),true,(27159/200000)⟩,
   ⟨areaIndex (2,7,8),true,(99531/1000000)⟩, ⟨areaIndex (2,5,8),true,(346039/1000000)⟩, ⟨areaIndex (0,7,8),true,(31119/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[83, 82, 23],⟨areaIndex (2,4,5),true,(45129/125000)⟩⟩, .regular ⟨.polynomial 29,[76, 73, 14],⟨areaIndex (3,4,7),true,(286509/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 84, 6, 85, 28],⟨areaIndex (2,3,7),true,(4501/31250)⟩⟩, .regular ⟨.polynomial 30,[8, 75, 103, 0, 21],⟨areaIndex (2,3,8),true,(128379/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[113, 8, 49, 32, 60],⟨areaIndex (0,2,5),true,(1931/20000)⟩⟩, .regular ⟨.polynomial 32,[0, 82, 104, 9, 31],⟨areaIndex (0,3,5),true,(27573/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 26, 83, 111, 5, 8, 33],⟨areaIndex (0,4,7),true,(168319/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 97, 89, 99, 90, 98, 66],⟨areaIndex (4,5,7),true,(22483/125000)⟩⟩,
   .regular ⟨.polynomial 5,[90, 97, 17, 99, 18, 98, 67],⟨areaIndex (5,7,8),true,(149879/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 19, 98, 4, 109, 37, 36],⟨areaIndex (0,1,8),true,(173983/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 92, 8, 38, 100, 9, 37],⟨areaIndex (1,4,7),true,(33847/200000)⟩⟩, .regular ⟨.polynomial 36,[16, 33, 5, 50, 6, 86, 38],⟨areaIndex (0,4,8),true,(118031/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(118031/1000000)⟩, ⟨areaIndex (1,4,7),true,(33847/200000)⟩, ⟨areaIndex (0,1,8),true,(173983/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(149879/1000000)⟩, ⟨areaIndex (4,5,7),true,(22483/125000)⟩, ⟨areaIndex (0,4,7),true,(168319/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27573/250000)⟩, ⟨areaIndex (0,2,5),true,(1931/20000)⟩, ⟨areaIndex (2,3,8),true,(128379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4501/31250)⟩, ⟨areaIndex (3,4,7),true,(286509/1000000)⟩, ⟨areaIndex (2,4,5),true,(45129/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[17, 82, 97, 0, 115, 87, 73],⟨areaIndex (2,4,8),true,(32427/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 35, 104, 0, 41, 88, 40],⟨areaIndex (1,4,8),true,(165661/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 109, 8, 102, 123, 29, 82],⟨areaIndex (5,7,9),true,(1259/12500)⟩⟩, .regular ⟨.polynomial 9,[92, 21, 14, 86, 19, 85, 40],⟨areaIndex (5,8,9),true,(42547/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 116, 105],⟨areaIndex (0,1,3),true,(359983/1000000)⟩⟩, .regular ⟨.polynomial 11,[122, 10, 100],⟨areaIndex (0,2,4),true,(354319/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 108, 15],⟨areaIndex (1,2,3),true,(20627/62500)⟩⟩, .regular ⟨.polynomial 39,[112, 8, 102],⟨areaIndex (1,2,4),true,(71047/200000)⟩⟩,
   .regular ⟨.polynomial 40,[109, 6, 95],⟨areaIndex (1,3,4),true,(351661/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 8, 96],⟨areaIndex (2,3,4),true,(351087/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 104, 14],⟨areaIndex (2,4,5),true,(45733/125000)⟩⟩, .regular ⟨.polynomial 16,[105, 102, 8],⟨areaIndex (2,5,9),true,(896/3125)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(896/3125)⟩, ⟨areaIndex (2,4,5),true,(45733/125000)⟩, ⟨areaIndex (2,3,4),true,(351087/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(351661/1000000)⟩, ⟨areaIndex (1,2,4),true,(71047/200000)⟩, ⟨areaIndex (1,2,3),true,(20627/62500)⟩,
   ⟨areaIndex (0,2,4),true,(354319/1000000)⟩, ⟨areaIndex (0,1,3),true,(359983/1000000)⟩, ⟨areaIndex (5,8,9),true,(42547/250000)⟩,
   ⟨areaIndex (5,7,9),true,(1259/12500)⟩, ⟨areaIndex (1,4,8),true,(165661/1000000)⟩, ⟨areaIndex (2,4,8),true,(32427/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[97, 96, 15],⟨areaIndex (3,5,7),true,(335879/1000000)⟩⟩, .regular ⟨.polynomial 18,[98, 96, 9],⟨areaIndex (3,5,9),true,(89047/250000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(20627/62500)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(648913/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(79267/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[96, 117, 124, 43, 17, 15, 99],⟨areaIndex (4,7,8),true,(52633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[96, 27, 32, 135, 129, 7, 107],⟨areaIndex (4,5,7),true,(188119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[97, 27, 131, 43, 130, 8, 108],⟨areaIndex (4,5,8),true,(30373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[91, 29, 122, 125, 141, 27, 26],⟨areaIndex (0,5,7),true,(5987/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[60, 8, 115, 30, 145, 16, 142],⟨areaIndex (0,1,7),true,(963/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[61, 107, 44, 30, 146, 17, 143],⟨areaIndex (0,1,8),true,(194859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 117, 118, 101, 137, 29],⟨areaIndex (0,3,7),false,(599877/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(599877/1000000)⟩, ⟨areaIndex (0,1,8),true,(194859/1000000)⟩, ⟨areaIndex (0,1,7),true,(963/8000)⟩,
   ⟨areaIndex (0,5,7),true,(5987/62500)⟩, ⟨areaIndex (4,5,8),true,(30373/250000)⟩, ⟨areaIndex (4,5,7),true,(188119/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52633/500000)⟩, ⟨areaIndex (2,3,4),false,(79267/125000)⟩, ⟨areaIndex (2,4,5),false,(648913/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20627/62500)⟩, ⟨areaIndex (3,5,9),true,(89047/250000)⟩, ⟨areaIndex (3,5,7),true,(335879/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 118, 119, 16, 9],⟨areaIndex (1,2,7),true,(9821/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 119, 120, 15, 41],⟨areaIndex (2,3,7),true,(150549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 120, 121, 65, 115],⟨areaIndex (3,5,7),false,(19803/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 121, 122, 124, 113, 13],⟨areaIndex (3,7,9),true,(2459/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[90, 110, 111, 115, 45, 22, 143],⟨areaIndex (0,2,8),true,(172713/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[91, 111, 112, 116, 45, 18, 17],⟨areaIndex (2,5,8),true,(22039/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[92, 112, 113, 117, 4, 125, 121],⟨areaIndex (2,7,8),true,(100711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 34, 115, 116, 128, 19, 122],⟨areaIndex (2,8,9),true,(121429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[93, 28, 115, 117, 46, 11, 139],⟨areaIndex (0,7,8),true,(138839/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 117],⟨areaIndex (0,2,3),true,(700561/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 118],⟨areaIndex (2,3,5),true,(700561/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 147, 136],⟨areaIndex (0,1,3),true,(380859/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(380859/1000000)⟩, ⟨areaIndex (2,3,5),true,(700561/1000000)⟩, ⟨areaIndex (0,2,3),true,(700561/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(138839/1000000)⟩, ⟨areaIndex (2,8,9),true,(121429/1000000)⟩, ⟨areaIndex (2,7,8),true,(100711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(22039/62500)⟩, ⟨areaIndex (0,2,8),true,(172713/500000)⟩, ⟨areaIndex (3,7,9),true,(2459/15625)⟩,
   ⟨areaIndex (3,5,7),false,(19803/31250)⟩, ⟨areaIndex (2,3,7),true,(150549/1000000)⟩, ⟨areaIndex (1,2,7),true,(9821/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[148, 3, 120],⟨areaIndex (0,3,7),true,(324839/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 139, 11],⟨areaIndex (1,2,3),true,(341759/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 39, 133],⟨areaIndex (1,2,4),true,(72089/200000)⟩⟩, .regular ⟨.polynomial 28,[134, 133, 20],⟨areaIndex (2,4,5),true,(374119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[127, 124, 22],⟨areaIndex (3,4,7),true,(145633/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 135, 26, 136, 25],⟨areaIndex (1,2,7),true,(24739/250000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 136, 7, 137, 26],⟨areaIndex (2,3,7),true,(75359/500000)⟩⟩, .regular ⟨.polynomial 43,[116, 26, 157, 140, 9],⟨areaIndex (3,4,9),false,(173339/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 128, 156, 1, 20],⟨areaIndex (2,3,8),true,(5279/40000)⟩⟩, .regular ⟨.polynomial 31,[166, 10, 51, 30, 113],⟨areaIndex (0,2,5),true,(102623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 135, 157, 11, 30],⟨areaIndex (0,3,5),true,(115109/1000000)⟩⟩, .regular ⟨.polynomial 5,[141, 148, 16, 150, 17, 149, 118],⟨areaIndex (5,7,8),true,(949/6250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(949/6250)⟩, ⟨areaIndex (0,3,5),true,(115109/1000000)⟩, ⟨areaIndex (0,2,5),true,(102623/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5279/40000)⟩, ⟨areaIndex (3,4,9),false,(173339/250000)⟩, ⟨areaIndex (2,3,7),true,(75359/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24739/250000)⟩, ⟨areaIndex (3,4,7),true,(145633/500000)⟩, ⟨areaIndex (2,4,5),true,(374119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(72089/200000)⟩, ⟨areaIndex (1,2,3),true,(341759/1000000)⟩, ⟨areaIndex (0,3,7),true,(324839/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[162, 142, 7, 2, 11, 8, 87],⟨areaIndex (0,4,7),true,(9051/50000)⟩⟩, .regular ⟨.polynomial 35,[40, 143, 8, 34, 151, 9, 88],⟨areaIndex (1,4,7),true,(90201/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 49, 4, 137, 89],⟨areaIndex (0,4,8),true,(120823/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 133, 148, 0, 166, 138, 124],⟨areaIndex (2,4,8),true,(65089/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 155, 0, 37, 139, 91],⟨areaIndex (1,4,8),true,(170733/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 160, 6, 144, 7, 25, 131],⟨areaIndex (5,7,9),true,(12913/125000)⟩⟩,
   .regular ⟨.polynomial 9,[143, 22, 14, 137, 19, 136, 37],⟨areaIndex (5,8,9),true,(21927/125000)⟩⟩, .regular ⟨.polynomial 11,[172, 6, 150],⟨areaIndex (0,2,4),true,(18351/50000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 158, 13],⟨areaIndex (1,2,3),true,(171337/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 152],⟨areaIndex (1,2,4),true,(186179/500000)⟩⟩,
   .regular ⟨.polynomial 40,[159, 5, 145],⟨areaIndex (1,3,4),true,(356733/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 146],⟨areaIndex (2,3,4),true,(355153/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(355153/1000000)⟩, ⟨areaIndex (1,3,4),true,(356733/1000000)⟩, ⟨areaIndex (1,2,4),true,(186179/500000)⟩,
   ⟨areaIndex (1,2,3),true,(171337/500000)⟩, ⟨areaIndex (0,2,4),true,(18351/50000)⟩, ⟨areaIndex (5,8,9),true,(21927/125000)⟩,
   ⟨areaIndex (5,7,9),true,(12913/125000)⟩, ⟨areaIndex (1,4,8),true,(170733/1000000)⟩, ⟨areaIndex (2,4,8),true,(65089/500000)⟩,
   ⟨areaIndex (0,4,8),true,(120823/1000000)⟩, ⟨areaIndex (1,4,7),true,(90201/500000)⟩, ⟨areaIndex (0,4,7),true,(9051/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[154, 151, 6],⟨areaIndex (2,5,9),true,(36163/125000)⟩⟩, .regular ⟨.polynomial 17,[146, 145, 13],⟨areaIndex (3,5,7),true,(4223/12500)⟩⟩,
   .regular ⟨.polynomial 18,[147, 145, 7],⟨areaIndex (3,5,9),true,(45177/125000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(171337/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(644847/1000000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(625881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[145, 166, 173, 44, 15, 13, 148],⟨areaIndex (4,7,8),true,(53127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[145, 24, 30, 184, 178, 27, 156],⟨areaIndex (4,5,7),true,(19553/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[146, 23, 180, 39, 179, 28, 157],⟨areaIndex (4,5,8),true,(61177/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[140, 26, 171, 27, 190, 23, 22],⟨areaIndex (0,5,7),true,(48721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[109, 8, 164, 27, 194, 34, 191],⟨areaIndex (0,1,7),true,(24503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[110, 156, 41, 26, 195, 35, 192],⟨areaIndex (0,1,8),true,(204913/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(204913/1000000)⟩, ⟨areaIndex (0,1,7),true,(24503/200000)⟩, ⟨areaIndex (0,5,7),true,(48721/500000)⟩,
   ⟨areaIndex (4,5,8),true,(61177/500000)⟩, ⟨areaIndex (4,5,7),true,(19553/100000)⟩, ⟨areaIndex (4,7,8),true,(53127/500000)⟩,
   ⟨areaIndex (2,3,4),false,(625881/1000000)⟩, ⟨areaIndex (2,4,5),false,(644847/1000000)⟩, ⟨areaIndex (1,2,5),true,(171337/500000)⟩,
   ⟨areaIndex (3,5,9),true,(45177/125000)⟩, ⟨areaIndex (3,5,7),true,(4223/12500)⟩, ⟨areaIndex (2,5,9),true,(36163/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 166, 167, 150, 186, 25],⟨areaIndex (0,3,7),false,(597349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 167, 168, 15, 9],⟨areaIndex (1,2,7),true,(51561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 168, 169, 14, 39],⟨areaIndex (2,3,7),true,(30451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 169, 170, 114, 164],⟨areaIndex (3,5,7),false,(157993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 170, 171, 173, 162, 13],⟨areaIndex (3,7,9),true,(31707/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 159, 160, 164, 43, 21, 192],⟨areaIndex (0,2,8),true,(6947/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 160, 161, 165, 43, 38, 17],⟨areaIndex (2,5,8),true,(177921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 161, 162, 166, 4, 174, 170],⟨areaIndex (2,7,8),true,(100947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 164, 165, 177, 19, 171],⟨areaIndex (2,8,9),true,(121887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[142, 26, 164, 166, 44, 11, 188],⟨areaIndex (0,7,8),true,(5741/40000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 166],⟨areaIndex (0,2,3),true,(700797/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 167],⟨areaIndex (2,3,5),true,(700797/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700797/1000000)⟩, ⟨areaIndex (0,2,3),true,(700797/1000000)⟩, ⟨areaIndex (0,7,8),true,(5741/40000)⟩,
   ⟨areaIndex (2,8,9),true,(121887/1000000)⟩, ⟨areaIndex (2,7,8),true,(100947/1000000)⟩, ⟨areaIndex (2,5,8),true,(177921/500000)⟩,
   ⟨areaIndex (0,2,8),true,(6947/20000)⟩, ⟨areaIndex (3,7,9),true,(31707/200000)⟩, ⟨areaIndex (3,5,7),false,(157993/250000)⟩,
   ⟨areaIndex (2,3,7),true,(30451/200000)⟩, ⟨areaIndex (1,2,7),true,(51561/500000)⟩, ⟨areaIndex (0,3,7),false,(597349/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[12, 196, 185],⟨areaIndex (0,1,3),true,(390913/1000000)⟩⟩, .regular ⟨.polynomial 25,[197, 3, 169],⟨areaIndex (0,3,7),true,(13181/40000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 188, 11],⟨areaIndex (1,2,3),true,(348377/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 182],⟨areaIndex (1,2,4),true,(94131/250000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 182, 20],⟨areaIndex (2,4,5),true,(38153/100000)⟩⟩, .regular ⟨.polynomial 29,[176, 173, 22],⟨areaIndex (3,4,7),true,(146127/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 184, 26, 185, 25],⟨areaIndex (1,2,7),true,(51861/500000)⟩⟩, .regular ⟨.polynomial 0,[31, 185, 7, 186, 26],⟨areaIndex (2,3,7),true,(152289/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[165, 26, 206, 189, 9],⟨areaIndex (3,4,9),false,(683863/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 177, 205, 1, 20],⟨areaIndex (2,3,8),true,(26563/200000)⟩⟩,
   .regular ⟨.polynomial 31,[215, 10, 47, 30, 162],⟨areaIndex (0,2,5),true,(52861/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 184, 206, 11, 30],⟨areaIndex (0,3,5),true,(29079/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(29079/250000)⟩, ⟨areaIndex (0,2,5),true,(52861/500000)⟩, ⟨areaIndex (2,3,8),true,(26563/200000)⟩,
   ⟨areaIndex (3,4,9),false,(683863/1000000)⟩, ⟨areaIndex (2,3,7),true,(152289/1000000)⟩, ⟨areaIndex (1,2,7),true,(51861/500000)⟩,
   ⟨areaIndex (3,4,7),true,(146127/500000)⟩, ⟨areaIndex (2,4,5),true,(38153/100000)⟩, ⟨areaIndex (1,2,4),true,(94131/250000)⟩,
   ⟨areaIndex (1,2,3),true,(348377/1000000)⟩, ⟨areaIndex (0,3,7),true,(13181/40000)⟩, ⟨areaIndex (0,1,3),true,(390913/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[190, 197, 16, 199, 17, 198, 167],⟨areaIndex (5,7,8),true,(19061/125000)⟩⟩, .regular ⟨.polynomial 7,[211, 191, 7, 2, 11, 8, 136],⟨areaIndex (0,4,7),true,(46689/250000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 192, 8, 34, 200, 9, 137],⟨areaIndex (1,4,7),true,(37223/200000)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 186, 138],⟨areaIndex (0,4,8),true,(122071/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 182, 197, 0, 215, 187, 173],⟨areaIndex (2,4,8),true,(65177/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 204, 0, 37, 188, 140],⟨areaIndex (1,4,8),true,(17337/100000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 209, 6, 193, 7, 25, 180],⟨areaIndex (5,7,9),true,(5207/50000)⟩⟩, .regular ⟨.polynomial 9,[192, 22, 14, 186, 19, 185, 37],⟨areaIndex (5,8,9),true,(89467/500000)⟩⟩,
   .regular ⟨.polynomial 11,[221, 6, 199],⟨areaIndex (0,2,4),true,(93189/250000)⟩⟩, .regular ⟨.polynomial 12,[14, 207, 13],⟨areaIndex (1,2,3),true,(349011/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 7, 201],⟨areaIndex (1,2,4),true,(382837/1000000)⟩⟩, .regular ⟨.polynomial 40,[208, 5, 194],⟨areaIndex (1,3,4),true,(35937/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(35937/100000)⟩, ⟨areaIndex (1,2,4),true,(382837/1000000)⟩, ⟨areaIndex (1,2,3),true,(349011/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(93189/250000)⟩, ⟨areaIndex (5,8,9),true,(89467/500000)⟩, ⟨areaIndex (5,7,9),true,(5207/50000)⟩,
   ⟨areaIndex (1,4,8),true,(17337/100000)⟩, ⟨areaIndex (2,4,8),true,(65177/500000)⟩, ⟨areaIndex (0,4,8),true,(122071/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37223/200000)⟩, ⟨areaIndex (0,4,7),true,(46689/250000)⟩, ⟨areaIndex (5,7,8),true,(19061/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[14, 7, 195],⟨areaIndex (2,3,4),true,(356169/1000000)⟩⟩, .regular ⟨.polynomial 16,[203, 200, 6],⟨areaIndex (2,5,9),true,(14507/50000)⟩⟩,
   .regular ⟨.polynomial 17,[195, 194, 13],⟨areaIndex (3,5,7),true,(42311/125000)⟩⟩, .regular ⟨.polynomial 18,[196, 194, 7],⟨areaIndex (3,5,9),true,(182467/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(349011/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(643831/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(61847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[194, 215, 222, 44, 15, 13, 197],⟨areaIndex (4,7,8),true,(53371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[194, 24, 30, 233, 227, 27, 205],⟨areaIndex (4,5,7),true,(199751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[195, 23, 229, 39, 228, 28, 206],⟨areaIndex (4,5,8),true,(123127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[189, 26, 220, 27, 239, 23, 22],⟨areaIndex (0,5,7),true,(98189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 8, 213, 27, 243, 34, 240],⟨areaIndex (0,1,7),true,(61773/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(61773/500000)⟩, ⟨areaIndex (0,5,7),true,(98189/1000000)⟩, ⟨areaIndex (4,5,8),true,(123127/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(199751/1000000)⟩, ⟨areaIndex (4,7,8),true,(53371/500000)⟩, ⟨areaIndex (2,3,4),false,(61847/100000)⟩,
   ⟨areaIndex (2,4,5),false,(643831/1000000)⟩, ⟨areaIndex (1,2,5),true,(349011/1000000)⟩, ⟨areaIndex (3,5,9),true,(182467/500000)⟩,
   ⟨areaIndex (3,5,7),true,(42311/125000)⟩, ⟨areaIndex (2,5,9),true,(14507/50000)⟩, ⟨areaIndex (2,3,4),true,(356169/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 205, 41, 26, 244, 35, 241],⟨areaIndex (0,1,8),true,(209879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 215, 216, 199, 235, 25],⟨areaIndex (0,3,7),false,(74589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 216, 217, 15, 9],⟨areaIndex (1,2,7),true,(105713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 217, 218, 14, 39],⟨areaIndex (2,3,7),true,(38169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 218, 219, 163, 213],⟨areaIndex (3,5,7),false,(315769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 219, 220, 222, 211, 13],⟨areaIndex (3,7,9),true,(159147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 208, 209, 213, 43, 21, 241],⟨areaIndex (0,2,8),true,(349111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 209, 210, 214, 43, 38, 17],⟨areaIndex (2,5,8),true,(179207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 210, 211, 215, 4, 223, 219],⟨areaIndex (2,7,8),true,(20223/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 213, 214, 226, 19, 220],⟨areaIndex (2,8,9),true,(12203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[191, 26, 213, 215, 44, 11, 237],⟨areaIndex (0,7,8),true,(29129/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 215],⟨areaIndex (0,2,3),true,(140193/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(140193/200000)⟩, ⟨areaIndex (0,7,8),true,(29129/200000)⟩, ⟨areaIndex (2,8,9),true,(12203/100000)⟩,
   ⟨areaIndex (2,7,8),true,(20223/200000)⟩, ⟨areaIndex (2,5,8),true,(179207/500000)⟩, ⟨areaIndex (0,2,8),true,(349111/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(159147/1000000)⟩, ⟨areaIndex (3,5,7),false,(315769/500000)⟩, ⟨areaIndex (2,3,7),true,(38169/250000)⟩,
   ⟨areaIndex (1,2,7),true,(105713/1000000)⟩, ⟨areaIndex (0,3,7),false,(74589/125000)⟩, ⟨areaIndex (0,1,8),true,(209879/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[3, 216],⟨areaIndex (2,3,5),true,(140193/200000)⟩⟩, .regular ⟨.polynomial 24,[12, 245, 234],⟨areaIndex (0,1,3),true,(395879/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[246, 3, 218],⟨areaIndex (0,3,7),true,(66329/200000)⟩⟩, .regular ⟨.polynomial 26,[12, 237, 11],⟨areaIndex (1,2,3),true,(351389/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 231],⟨areaIndex (1,2,4),true,(96207/250000)⟩⟩, .regular ⟨.polynomial 28,[232, 231, 20],⟨areaIndex (2,4,5),true,(385751/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 222, 22],⟨areaIndex (3,4,7),true,(146371/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 233, 26, 234, 25],⟨areaIndex (1,2,7),true,(106001/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 234, 7, 235, 26],⟨areaIndex (2,3,7),true,(1527/10000)⟩⟩, .regular ⟨.polynomial 43,[214, 26, 255, 238, 9],⟨areaIndex (3,4,9),false,(168847/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 226, 254, 1, 20],⟨areaIndex (2,3,8),true,(133047/1000000)⟩⟩, .regular ⟨.polynomial 31,[264, 10, 47, 30, 211],⟨areaIndex (0,2,5),true,(106901/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(106901/1000000)⟩, ⟨areaIndex (2,3,8),true,(133047/1000000)⟩, ⟨areaIndex (3,4,9),false,(168847/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1527/10000)⟩, ⟨areaIndex (1,2,7),true,(106001/1000000)⟩, ⟨areaIndex (3,4,7),true,(146371/500000)⟩,
   ⟨areaIndex (2,4,5),true,(385751/1000000)⟩, ⟨areaIndex (1,2,4),true,(96207/250000)⟩, ⟨areaIndex (1,2,3),true,(351389/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66329/200000)⟩, ⟨areaIndex (0,1,3),true,(395879/1000000)⟩, ⟨areaIndex (2,3,5),true,(140193/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[0, 233, 255, 11, 30],⟨areaIndex (0,3,5),true,(58347/500000)⟩⟩, .regular ⟨.polynomial 5,[239, 246, 16, 248, 17, 247, 216],⟨areaIndex (5,7,8),true,(76493/500000)⟩⟩,
   .regular ⟨.polynomial 7,[260, 240, 7, 2, 11, 8, 185],⟨areaIndex (0,4,7),true,(47407/250000)⟩⟩, .regular ⟨.polynomial 35,[39, 241, 8, 34, 249, 9, 186],⟨areaIndex (1,4,7),true,(189047/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 235, 187],⟨areaIndex (0,4,8),true,(122889/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 231, 246, 0, 264, 236, 222],⟨areaIndex (2,4,8),true,(130471/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 253, 0, 37, 237, 189],⟨areaIndex (1,4,8),true,(174807/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 258, 6, 242, 7, 25, 229],⟨areaIndex (5,7,9),true,(653/6250)⟩⟩,
   .regular ⟨.polynomial 9,[241, 22, 14, 235, 19, 234, 37],⟨areaIndex (5,8,9),true,(568/3125)⟩⟩, .regular ⟨.polynomial 11,[270, 6, 248],⟨areaIndex (0,2,4),true,(93907/250000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 256, 13],⟨areaIndex (1,2,3),true,(351701/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 250],⟨areaIndex (1,2,4),true,(24253/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(24253/62500)⟩, ⟨areaIndex (1,2,3),true,(351701/1000000)⟩, ⟨areaIndex (0,2,4),true,(93907/250000)⟩,
   ⟨areaIndex (5,8,9),true,(568/3125)⟩, ⟨areaIndex (5,7,9),true,(653/6250)⟩, ⟨areaIndex (1,4,8),true,(174807/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(130471/1000000)⟩, ⟨areaIndex (0,4,8),true,(122889/1000000)⟩, ⟨areaIndex (1,4,7),true,(189047/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(47407/250000)⟩, ⟨areaIndex (5,7,8),true,(76493/500000)⟩, ⟨areaIndex (0,3,5),true,(58347/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[257, 5, 243],⟨areaIndex (1,3,4),true,(360807/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 244],⟨areaIndex (2,3,4),true,(178259/500000)⟩⟩,
   .regular ⟨.polynomial 16,[252, 249, 6],⟨areaIndex (2,5,9),true,(3631/12500)⟩⟩, .regular ⟨.polynomial 17,[244, 243, 13],⟨areaIndex (3,5,7),true,(169493/500000)⟩⟩,
   .regular ⟨.polynomial 18,[245, 243, 7],⟨areaIndex (3,5,9),true,(4597/12500)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(351701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(321741/500000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(614249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[243, 264, 271, 44, 15, 13, 246],⟨areaIndex (4,7,8),true,(4281/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[243, 24, 30, 282, 276, 27, 254],⟨areaIndex (4,5,7),true,(20201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[244, 23, 278, 39, 277, 28, 255],⟨areaIndex (4,5,8),true,(7723/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[238, 26, 269, 27, 288, 23, 22],⟨areaIndex (0,5,7),true,(98481/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98481/1000000)⟩, ⟨areaIndex (4,5,8),true,(7723/62500)⟩, ⟨areaIndex (4,5,7),true,(20201/100000)⟩,
   ⟨areaIndex (4,7,8),true,(4281/40000)⟩, ⟨areaIndex (2,3,4),false,(614249/1000000)⟩, ⟨areaIndex (2,4,5),false,(321741/500000)⟩,
   ⟨areaIndex (1,2,5),true,(351701/1000000)⟩, ⟨areaIndex (3,5,9),true,(4597/12500)⟩, ⟨areaIndex (3,5,7),true,(169493/500000)⟩,
   ⟨areaIndex (2,5,9),true,(3631/12500)⟩, ⟨areaIndex (2,3,4),true,(178259/500000)⟩, ⟨areaIndex (1,3,4),true,(360807/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[207, 8, 262, 27, 292, 34, 289],⟨areaIndex (0,1,7),true,(24811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[208, 254, 41, 26, 293, 35, 290],⟨areaIndex (0,1,8),true,(106343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 264, 265, 248, 284, 25],⟨areaIndex (0,3,7),false,(298249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 265, 266, 15, 9],⟨areaIndex (1,2,7),true,(106913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 266, 267, 14, 39],⟨areaIndex (2,3,7),true,(152833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 267, 268, 212, 262],⟨areaIndex (3,5,7),false,(631389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 268, 269, 271, 260, 13],⟨areaIndex (3,7,9),true,(159591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 257, 258, 262, 43, 21, 290],⟨areaIndex (0,2,8),true,(350409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 258, 259, 263, 43, 38, 17],⟨areaIndex (2,5,8),true,(360121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 259, 260, 264, 4, 272, 268],⟨areaIndex (2,7,8),true,(50619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 262, 263, 275, 19, 269],⟨areaIndex (2,8,9),true,(122087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[240, 26, 262, 264, 44, 11, 286],⟨areaIndex (0,7,8),true,(73487/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(73487/500000)⟩, ⟨areaIndex (2,8,9),true,(122087/1000000)⟩, ⟨areaIndex (2,7,8),true,(50619/500000)⟩,
   ⟨areaIndex (2,5,8),true,(360121/1000000)⟩, ⟨areaIndex (0,2,8),true,(350409/1000000)⟩, ⟨areaIndex (3,7,9),true,(159591/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631389/1000000)⟩, ⟨areaIndex (2,3,7),true,(152833/1000000)⟩, ⟨areaIndex (1,2,7),true,(106913/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(298249/500000)⟩, ⟨areaIndex (0,1,8),true,(106343/500000)⟩, ⟨areaIndex (0,1,7),true,(24811/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[2, 264],⟨areaIndex (0,2,3),true,(21909/31250)⟩⟩, .regular ⟨.polynomial 23,[3, 265],⟨areaIndex (2,3,5),true,(21909/31250)⟩⟩,
   .regular ⟨.polynomial 24,[12, 294, 283],⟨areaIndex (0,1,3),true,(199343/500000)⟩⟩, .regular ⟨.polynomial 25,[295, 3, 267],⟨areaIndex (0,3,7),true,(166487/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 286, 11],⟨areaIndex (1,2,3),true,(176373/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 280],⟨areaIndex (1,2,4),true,(2431/6250)⟩⟩,
   .regular ⟨.polynomial 28,[281, 280, 20],⟨areaIndex (2,4,5),true,(38801/100000)⟩⟩, .regular ⟨.polynomial 29,[274, 271, 22],⟨areaIndex (3,4,7),true,(11721/40000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 282, 26, 283, 25],⟨areaIndex (1,2,7),true,(26761/250000)⟩⟩, .regular ⟨.polynomial 0,[31, 283, 7, 284, 26],⟨areaIndex (2,3,7),true,(152851/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[263, 26, 304, 287, 9],⟨areaIndex (3,4,9),false,(83817/125000)⟩⟩, .regular ⟨.polynomial 30,[10, 275, 303, 1, 20],⟨areaIndex (2,3,8),true,(133137/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(133137/1000000)⟩, ⟨areaIndex (3,4,9),false,(83817/125000)⟩, ⟨areaIndex (2,3,7),true,(152851/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26761/250000)⟩, ⟨areaIndex (3,4,7),true,(11721/40000)⟩, ⟨areaIndex (2,4,5),true,(38801/100000)⟩,
   ⟨areaIndex (1,2,4),true,(2431/6250)⟩, ⟨areaIndex (1,2,3),true,(176373/500000)⟩, ⟨areaIndex (0,3,7),true,(166487/500000)⟩,
   ⟨areaIndex (0,1,3),true,(199343/500000)⟩, ⟨areaIndex (2,3,5),true,(21909/31250)⟩, ⟨areaIndex (0,2,3),true,(21909/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[313, 10, 47, 30, 260],⟨areaIndex (0,2,5),true,(107363/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 282, 304, 11, 30],⟨areaIndex (0,3,5),true,(58421/500000)⟩⟩,
   .regular ⟨.polynomial 5,[288, 295, 16, 297, 17, 296, 265],⟨areaIndex (5,7,8),true,(153327/1000000)⟩⟩, .regular ⟨.polynomial 7,[309, 289, 7, 2, 11, 8, 234],⟨areaIndex (0,4,7),true,(38241/200000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 290, 8, 34, 298, 9, 235],⟨areaIndex (1,4,7),true,(47601/250000)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 284, 236],⟨areaIndex (0,4,8),true,(123331/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 280, 295, 0, 313, 285, 271],⟨areaIndex (2,4,8),true,(130537/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 302, 0, 37, 286, 238],⟨areaIndex (1,4,8),true,(35097/200000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 307, 6, 291, 7, 25, 278],⟨areaIndex (5,7,9),true,(20929/200000)⟩⟩, .regular ⟨.polynomial 9,[290, 22, 14, 284, 19, 283, 37],⟨areaIndex (5,8,9),true,(91689/500000)⟩⟩,
   .regular ⟨.polynomial 11,[319, 6, 297],⟨areaIndex (0,2,4),true,(75441/200000)⟩⟩, .regular ⟨.polynomial 12,[14, 305, 13],⟨areaIndex (1,2,3),true,(70579/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(70579/200000)⟩, ⟨areaIndex (0,2,4),true,(75441/200000)⟩, ⟨areaIndex (5,8,9),true,(91689/500000)⟩,
   ⟨areaIndex (5,7,9),true,(20929/200000)⟩, ⟨areaIndex (1,4,8),true,(35097/200000)⟩, ⟨areaIndex (2,4,8),true,(130537/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123331/1000000)⟩, ⟨areaIndex (1,4,7),true,(47601/250000)⟩, ⟨areaIndex (0,4,7),true,(38241/200000)⟩,
   ⟨areaIndex (5,7,8),true,(153327/1000000)⟩, ⟨areaIndex (0,3,5),true,(58421/500000)⟩, ⟨areaIndex (0,2,5),true,(107363/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[15, 7, 299],⟨areaIndex (1,2,4),true,(24403/62500)⟩⟩, .regular ⟨.polynomial 40,[306, 5, 292],⟨areaIndex (1,3,4),true,(72297/200000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 7, 293],⟨areaIndex (2,3,4),true,(178337/500000)⟩⟩, .regular ⟨.polynomial 16,[301, 298, 6],⟨areaIndex (2,5,9),true,(58129/200000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 292, 13],⟨areaIndex (3,5,7),true,(339327/1000000)⟩⟩, .regular ⟨.polynomial 18,[294, 292, 7],⟨areaIndex (3,5,9),true,(184689/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(70579/200000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(321663/500000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(61199/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[292, 313, 320, 44, 15, 13, 295],⟨areaIndex (4,7,8),true,(53583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[292, 24, 30, 331, 325, 27, 303],⟨areaIndex (4,5,7),true,(203291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[293, 23, 327, 39, 326, 28, 304],⟨areaIndex (4,5,8),true,(30951/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(30951/250000)⟩, ⟨areaIndex (4,5,7),true,(203291/1000000)⟩, ⟨areaIndex (4,7,8),true,(53583/500000)⟩,
   ⟨areaIndex (2,3,4),false,(61199/100000)⟩, ⟨areaIndex (2,4,5),false,(321663/500000)⟩, ⟨areaIndex (1,2,5),true,(70579/200000)⟩,
   ⟨areaIndex (3,5,9),true,(184689/500000)⟩, ⟨areaIndex (3,5,7),true,(339327/1000000)⟩, ⟨areaIndex (2,5,9),true,(58129/200000)⟩,
   ⟨areaIndex (2,3,4),true,(178337/500000)⟩, ⟨areaIndex (1,3,4),true,(72297/200000)⟩, ⟨areaIndex (1,2,4),true,(24403/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[287, 26, 318, 27, 337, 23, 22],⟨areaIndex (0,5,7),true,(49301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[256, 8, 311, 27, 341, 34, 338],⟨areaIndex (0,1,7),true,(124343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[257, 303, 41, 26, 342, 35, 339],⟨areaIndex (0,1,8),true,(214371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 313, 314, 297, 333, 25],⟨areaIndex (0,3,7),false,(119281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 314, 315, 15, 9],⟨areaIndex (1,2,7),true,(53729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 315, 316, 14, 39],⟨areaIndex (2,3,7),true,(152911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 316, 317, 261, 311],⟨areaIndex (3,5,7),false,(315661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 317, 318, 320, 309, 13],⟨areaIndex (3,7,9),true,(159841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 306, 307, 311, 43, 21, 339],⟨areaIndex (0,2,8),true,(175581/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 307, 308, 312, 43, 38, 17],⟨areaIndex (2,5,8),true,(14443/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 308, 309, 313, 4, 321, 317],⟨areaIndex (2,7,8),true,(101309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 311, 312, 324, 19, 318],⟨areaIndex (2,8,9),true,(24423/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(24423/200000)⟩, ⟨areaIndex (2,7,8),true,(101309/1000000)⟩, ⟨areaIndex (2,5,8),true,(14443/40000)⟩,
   ⟨areaIndex (0,2,8),true,(175581/500000)⟩, ⟨areaIndex (3,7,9),true,(159841/1000000)⟩, ⟨areaIndex (3,5,7),false,(315661/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152911/1000000)⟩, ⟨areaIndex (1,2,7),true,(53729/500000)⟩, ⟨areaIndex (0,3,7),false,(119281/200000)⟩,
   ⟨areaIndex (0,1,8),true,(214371/1000000)⟩, ⟨areaIndex (0,1,7),true,(124343/1000000)⟩, ⟨areaIndex (0,5,7),true,(49301/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[289, 26, 311, 313, 44, 11, 335],⟨areaIndex (0,7,8),true,(73881/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 313],⟨areaIndex (0,2,3),true,(701159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 314],⟨areaIndex (2,3,5),true,(701159/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 343, 332],⟨areaIndex (0,1,3),true,(400371/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[344, 3, 316],⟨areaIndex (0,3,7),true,(166881/500000)⟩⟩, .regular ⟨.polynomial 26,[12, 335, 11],⟨areaIndex (1,2,3),true,(353369/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 329],⟨areaIndex (1,2,4),true,(195431/500000)⟩⟩, .regular ⟨.polynomial 28,[330, 329, 20],⟨areaIndex (2,4,5),true,(389291/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[323, 320, 22],⟨areaIndex (3,4,7),true,(146583/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 331, 26, 332, 25],⟨areaIndex (1,2,7),true,(53759/500000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 332, 7, 333, 26],⟨areaIndex (2,3,7),true,(152921/1000000)⟩⟩, .regular ⟨.polynomial 43,[312, 26, 353, 336, 9],⟨areaIndex (3,4,9),false,(20873/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(20873/31250)⟩, ⟨areaIndex (2,3,7),true,(152921/1000000)⟩, ⟨areaIndex (1,2,7),true,(53759/500000)⟩,
   ⟨areaIndex (3,4,7),true,(146583/500000)⟩, ⟨areaIndex (2,4,5),true,(389291/1000000)⟩, ⟨areaIndex (1,2,4),true,(195431/500000)⟩,
   ⟨areaIndex (1,2,3),true,(353369/1000000)⟩, ⟨areaIndex (0,3,7),true,(166881/500000)⟩, ⟨areaIndex (0,1,3),true,(400371/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701159/1000000)⟩, ⟨areaIndex (0,2,3),true,(701159/1000000)⟩, ⟨areaIndex (0,7,8),true,(73881/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[10, 324, 352, 1, 20],⟨areaIndex (2,3,8),true,(6659/50000)⟩⟩, .regular ⟨.polynomial 31,[362, 10, 47, 30, 309],⟨areaIndex (0,2,5),true,(107563/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 331, 353, 11, 30],⟨areaIndex (0,3,5),true,(116909/1000000)⟩⟩, .regular ⟨.polynomial 5,[337, 344, 16, 346, 17, 345, 314],⟨areaIndex (5,7,8),true,(1919/12500)⟩⟩,
   .regular ⟨.polynomial 7,[358, 338, 7, 2, 11, 8, 283],⟨areaIndex (0,4,7),true,(38419/200000)⟩⟩, .regular ⟨.polynomial 35,[39, 339, 8, 34, 347, 9, 284],⟨areaIndex (1,4,7),true,(95523/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 333, 285],⟨areaIndex (0,4,8),true,(123561/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 329, 344, 0, 362, 334, 320],⟨areaIndex (2,4,8),true,(130573/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 351, 0, 37, 335, 287],⟨areaIndex (1,4,8),true,(175809/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 356, 6, 340, 7, 25, 327],⟨areaIndex (5,7,9),true,(4189/40000)⟩⟩,
   .regular ⟨.polynomial 9,[339, 22, 14, 333, 19, 332, 37],⟨areaIndex (5,8,9),true,(36853/200000)⟩⟩, .regular ⟨.polynomial 11,[368, 6, 346],⟨areaIndex (0,2,4),true,(75619/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(75619/200000)⟩, ⟨areaIndex (5,8,9),true,(36853/200000)⟩, ⟨areaIndex (5,7,9),true,(4189/40000)⟩,
   ⟨areaIndex (1,4,8),true,(175809/1000000)⟩, ⟨areaIndex (2,4,8),true,(130573/1000000)⟩, ⟨areaIndex (0,4,8),true,(123561/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(95523/500000)⟩, ⟨areaIndex (0,4,7),true,(38419/200000)⟩, ⟨areaIndex (5,7,8),true,(1919/12500)⟩,
   ⟨areaIndex (0,3,5),true,(116909/1000000)⟩, ⟨areaIndex (0,2,5),true,(107563/1000000)⟩, ⟨areaIndex (2,3,8),true,(6659/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[14, 354, 13],⟨areaIndex (1,2,3),true,(353439/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 348],⟨areaIndex (1,2,4),true,(97891/250000)⟩⟩,
   .regular ⟨.polynomial 40,[355, 5, 341],⟨areaIndex (1,3,4),true,(361809/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 342],⟨areaIndex (2,3,4),true,(356753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[350, 347, 6],⟨areaIndex (2,5,9),true,(11629/40000)⟩⟩, .regular ⟨.polynomial 17,[342, 341, 13],⟨areaIndex (3,5,7),true,(1061/3125)⟩⟩,
   .regular ⟨.polynomial 18,[343, 341, 7],⟨areaIndex (3,5,9),true,(74053/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(353439/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(643247/1000000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(610709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[341, 362, 369, 44, 15, 13, 344],⟨areaIndex (4,7,8),true,(21447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[341, 24, 30, 380, 374, 27, 352],⟨areaIndex (4,5,7),true,(3188/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3188/15625)⟩, ⟨areaIndex (4,7,8),true,(21447/200000)⟩, ⟨areaIndex (2,3,4),false,(610709/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(643247/1000000)⟩, ⟨areaIndex (1,2,5),true,(353439/1000000)⟩, ⟨areaIndex (3,5,9),true,(74053/200000)⟩,
   ⟨areaIndex (3,5,7),true,(1061/3125)⟩, ⟨areaIndex (2,5,9),true,(11629/40000)⟩, ⟨areaIndex (2,3,4),true,(356753/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(361809/1000000)⟩, ⟨areaIndex (1,2,4),true,(97891/250000)⟩, ⟨areaIndex (1,2,3),true,(353439/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[342, 23, 376, 39, 375, 28, 353],⟨areaIndex (4,5,8),true,(61969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[336, 26, 367, 27, 386, 23, 22],⟨areaIndex (0,5,7),true,(19731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[305, 8, 360, 27, 390, 34, 387],⟨areaIndex (0,1,7),true,(31129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[306, 352, 41, 26, 391, 35, 388],⟨areaIndex (0,1,8),true,(215363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 362, 363, 346, 382, 25],⟨areaIndex (0,3,7),false,(596359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 363, 364, 15, 9],⟨areaIndex (1,2,7),true,(107711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 364, 365, 14, 39],⟨areaIndex (2,3,7),true,(152951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 365, 366, 310, 360],⟨areaIndex (3,5,7),false,(78911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 366, 367, 369, 358, 13],⟨areaIndex (3,7,9),true,(79989/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 355, 356, 360, 43, 21, 388],⟨areaIndex (0,2,8),true,(43947/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 356, 357, 361, 43, 38, 17],⟨areaIndex (2,5,8),true,(72319/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 357, 358, 362, 4, 370, 366],⟨areaIndex (2,7,8),true,(101347/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101347/1000000)⟩, ⟨areaIndex (2,5,8),true,(72319/200000)⟩, ⟨areaIndex (0,2,8),true,(43947/125000)⟩,
   ⟨areaIndex (3,7,9),true,(79989/500000)⟩, ⟨areaIndex (3,5,7),false,(78911/125000)⟩, ⟨areaIndex (2,3,7),true,(152951/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107711/1000000)⟩, ⟨areaIndex (0,3,7),false,(596359/1000000)⟩, ⟨areaIndex (0,1,8),true,(215363/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31129/250000)⟩, ⟨areaIndex (0,5,7),true,(19731/200000)⟩, ⟨areaIndex (4,5,8),true,(61969/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 360, 361, 373, 19, 367],⟨areaIndex (2,8,9),true,(7633/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[338, 26, 360, 362, 44, 11, 384],⟨areaIndex (0,7,8),true,(148209/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 362],⟨areaIndex (0,2,3),true,(701197/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 363],⟨areaIndex (2,3,5),true,(701197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 392, 381],⟨areaIndex (0,1,3),true,(401363/1000000)⟩⟩, .regular ⟨.polynomial 25,[393, 3, 365],⟨areaIndex (0,3,7),true,(334209/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 384, 11],⟨areaIndex (1,2,3),true,(176831/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 378],⟨areaIndex (1,2,4),true,(391757/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[379, 378, 20],⟨areaIndex (2,4,5),true,(24377/62500)⟩⟩, .regular ⟨.polynomial 29,[372, 369, 22],⟨areaIndex (3,4,7),true,(58647/200000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 380, 26, 381, 25],⟨areaIndex (1,2,7),true,(107739/1000000)⟩⟩, .regular ⟨.polynomial 0,[31, 381, 7, 382, 26],⟨areaIndex (2,3,7),true,(152957/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152957/1000000)⟩, ⟨areaIndex (1,2,7),true,(107739/1000000)⟩, ⟨areaIndex (3,4,7),true,(58647/200000)⟩,
   ⟨areaIndex (2,4,5),true,(24377/62500)⟩, ⟨areaIndex (1,2,4),true,(391757/1000000)⟩, ⟨areaIndex (1,2,3),true,(176831/500000)⟩,
   ⟨areaIndex (0,3,7),true,(334209/1000000)⟩, ⟨areaIndex (0,1,3),true,(401363/1000000)⟩, ⟨areaIndex (2,3,5),true,(701197/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701197/1000000)⟩, ⟨areaIndex (0,7,8),true,(148209/1000000)⟩, ⟨areaIndex (2,8,9),true,(7633/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[361, 26, 402, 385, 9],⟨areaIndex (3,4,9),false,(666463/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 373, 401, 1, 20],⟨areaIndex (2,3,8),true,(66601/500000)⟩⟩,
   .regular ⟨.polynomial 31,[411, 10, 47, 30, 358],⟨areaIndex (0,2,5),true,(21531/200000)⟩⟩, .regular ⟨.polynomial 32,[0, 380, 402, 11, 30],⟨areaIndex (0,3,5),true,(116943/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[386, 393, 16, 395, 17, 394, 363],⟨areaIndex (5,7,8),true,(19203/125000)⟩⟩, .regular ⟨.polynomial 7,[407, 387, 7, 2, 11, 8, 332],⟨areaIndex (0,4,7),true,(96299/500000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 388, 8, 34, 396, 9, 333],⟨areaIndex (1,4,7),true,(95679/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 382, 334],⟨areaIndex (0,4,8),true,(123689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 378, 393, 0, 411, 383, 369],⟨areaIndex (2,4,8),true,(130593/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 400, 0, 37, 384, 336],⟨areaIndex (1,4,8),true,(175971/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 405, 6, 389, 7, 25, 376],⟨areaIndex (5,7,9),true,(52383/500000)⟩⟩, .regular ⟨.polynomial 9,[388, 22, 14, 382, 19, 381, 37],⟨areaIndex (5,8,9),true,(46193/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(46193/250000)⟩, ⟨areaIndex (5,7,9),true,(52383/500000)⟩, ⟨areaIndex (1,4,8),true,(175971/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(130593/1000000)⟩, ⟨areaIndex (0,4,8),true,(123689/1000000)⟩, ⟨areaIndex (1,4,7),true,(95679/500000)⟩,
   ⟨areaIndex (0,4,7),true,(96299/500000)⟩, ⟨areaIndex (5,7,8),true,(19203/125000)⟩, ⟨areaIndex (0,3,5),true,(116943/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21531/200000)⟩, ⟨areaIndex (2,3,8),true,(66601/500000)⟩, ⟨areaIndex (3,4,9),false,(666463/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 11,[417, 6, 395],⟨areaIndex (0,2,4),true,(189299/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 403, 13],⟨areaIndex (1,2,3),true,(11053/31250)⟩⟩,
   .regular ⟨.polynomial 39,[15, 7, 397],⟨areaIndex (1,2,4),true,(392097/1000000)⟩⟩, .regular ⟨.polynomial 40,[404, 5, 390],⟨areaIndex (1,3,4),true,(361971/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 7, 391],⟨areaIndex (2,3,4),true,(71359/200000)⟩⟩, .regular ⟨.polynomial 16,[399, 396, 6],⟨areaIndex (2,5,9),true,(145383/500000)⟩⟩,
   .regular ⟨.polynomial 17,[391, 390, 13],⟨areaIndex (3,5,7),true,(42453/125000)⟩⟩, .regular ⟨.polynomial 18,[392, 390, 7],⟨areaIndex (3,5,9),true,(92693/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(11053/31250)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(128641/200000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(38123/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[390, 411, 418, 44, 15, 13, 393],⟨areaIndex (4,7,8),true,(13409/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(13409/125000)⟩, ⟨areaIndex (2,3,4),false,(38123/62500)⟩, ⟨areaIndex (2,4,5),false,(128641/200000)⟩,
   ⟨areaIndex (1,2,5),true,(11053/31250)⟩, ⟨areaIndex (3,5,9),true,(92693/250000)⟩, ⟨areaIndex (3,5,7),true,(42453/125000)⟩,
   ⟨areaIndex (2,5,9),true,(145383/500000)⟩, ⟨areaIndex (2,3,4),true,(71359/200000)⟩, ⟨areaIndex (1,3,4),true,(361971/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(392097/1000000)⟩, ⟨areaIndex (1,2,3),true,(11053/31250)⟩, ⟨areaIndex (0,2,4),true,(189299/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[390, 24, 30, 429, 423, 27, 401],⟨areaIndex (4,5,7),true,(204459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[391, 23, 425, 39, 424, 28, 402],⟨areaIndex (4,5,8),true,(24803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[385, 26, 416, 27, 435, 23, 22],⟨areaIndex (0,5,7),true,(2467/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[354, 8, 409, 27, 439, 34, 436],⟨areaIndex (0,1,7),true,(62309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[355, 401, 41, 26, 440, 35, 437],⟨areaIndex (0,1,8),true,(43187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 411, 412, 395, 431, 25],⟨areaIndex (0,3,7),false,(119267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 412, 413, 15, 9],⟨areaIndex (1,2,7),true,(107833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 413, 414, 14, 39],⟨areaIndex (2,3,7),true,(152973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 414, 415, 359, 409],⟨areaIndex (3,5,7),false,(63127/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 415, 416, 418, 407, 13],⟨areaIndex (3,7,9),true,(20007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 404, 405, 409, 43, 21, 437],⟨areaIndex (0,2,8),true,(87953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 405, 406, 410, 43, 38, 17],⟨areaIndex (2,5,8),true,(36189/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36189/100000)⟩, ⟨areaIndex (0,2,8),true,(87953/250000)⟩, ⟨areaIndex (3,7,9),true,(20007/125000)⟩,
   ⟨areaIndex (3,5,7),false,(63127/100000)⟩, ⟨areaIndex (2,3,7),true,(152973/1000000)⟩, ⟨areaIndex (1,2,7),true,(107833/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(119267/200000)⟩, ⟨areaIndex (0,1,8),true,(43187/200000)⟩, ⟨areaIndex (0,1,7),true,(62309/500000)⟩,
   ⟨areaIndex (0,5,7),true,(2467/25000)⟩, ⟨areaIndex (4,5,8),true,(24803/200000)⟩, ⟨areaIndex (4,5,7),true,(204459/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 406, 407, 411, 4, 419, 415],⟨areaIndex (2,7,8),true,(12671/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 409, 410, 422, 19, 416],⟨areaIndex (2,8,9),true,(24427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[387, 26, 409, 411, 44, 11, 433],⟨areaIndex (0,7,8),true,(148463/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 411],⟨areaIndex (0,2,3),true,(350609/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 412],⟨areaIndex (2,3,5),true,(350609/500000)⟩⟩, .regular ⟨.polynomial 24,[12, 441, 430],⟨areaIndex (0,1,3),true,(80387/200000)⟩⟩,
   .regular ⟨.polynomial 25,[442, 3, 414],⟨areaIndex (0,3,7),true,(334463/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 433, 11],⟨areaIndex (1,2,3),true,(176903/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 427],⟨areaIndex (1,2,4),true,(392191/1000000)⟩⟩, .regular ⟨.polynomial 28,[428, 427, 20],⟨areaIndex (2,4,5),true,(390459/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[421, 418, 22],⟨areaIndex (3,4,7),true,(36659/125000)⟩⟩, .regular ⟨.polynomial 42,[2, 429, 26, 430, 25],⟨areaIndex (1,2,7),true,(53923/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(53923/500000)⟩, ⟨areaIndex (3,4,7),true,(36659/125000)⟩, ⟨areaIndex (2,4,5),true,(390459/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(392191/1000000)⟩, ⟨areaIndex (1,2,3),true,(176903/500000)⟩, ⟨areaIndex (0,3,7),true,(334463/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(80387/200000)⟩, ⟨areaIndex (2,3,5),true,(350609/500000)⟩, ⟨areaIndex (0,2,3),true,(350609/500000)⟩,
   ⟨areaIndex (0,7,8),true,(148463/1000000)⟩, ⟨areaIndex (2,8,9),true,(24427/200000)⟩, ⟨areaIndex (2,7,8),true,(12671/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 0,[31, 430, 7, 431, 26],⟨areaIndex (2,3,7),true,(9561/62500)⟩⟩, .regular ⟨.polynomial 43,[410, 26, 451, 434, 9],⟨areaIndex (3,4,9),false,(665613/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 422, 450, 1, 20],⟨areaIndex (2,3,8),true,(133213/1000000)⟩⟩, .regular ⟨.polynomial 31,[460, 10, 47, 30, 407],⟨areaIndex (0,2,5),true,(1077/10000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 429, 451, 11, 30],⟨areaIndex (0,3,5),true,(731/6250)⟩⟩, .regular ⟨.polynomial 5,[435, 442, 16, 444, 17, 443, 412],⟨areaIndex (5,7,8),true,(153683/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[456, 436, 7, 2, 11, 8, 381],⟨areaIndex (0,4,7),true,(48221/250000)⟩⟩, .regular ⟨.polynomial 35,[39, 437, 8, 34, 445, 9, 382],⟨areaIndex (1,4,7),true,(47879/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 431, 383],⟨areaIndex (0,4,8),true,(123761/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 427, 442, 0, 460, 432, 418],⟨areaIndex (2,4,8),true,(32651/250000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 449, 0, 37, 433, 385],⟨areaIndex (1,4,8),true,(35211/200000)⟩⟩, .regular ⟨.polynomial 44,[18, 454, 6, 438, 7, 25, 425],⟨areaIndex (5,7,9),true,(104787/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(104787/1000000)⟩, ⟨areaIndex (1,4,8),true,(35211/200000)⟩, ⟨areaIndex (2,4,8),true,(32651/250000)⟩,
   ⟨areaIndex (0,4,8),true,(123761/1000000)⟩, ⟨areaIndex (1,4,7),true,(47879/250000)⟩, ⟨areaIndex (0,4,7),true,(48221/250000)⟩,
   ⟨areaIndex (5,7,8),true,(153683/1000000)⟩, ⟨areaIndex (0,3,5),true,(731/6250)⟩, ⟨areaIndex (0,2,5),true,(1077/10000)⟩,
   ⟨areaIndex (2,3,8),true,(133213/1000000)⟩, ⟨areaIndex (3,4,9),false,(665613/1000000)⟩, ⟨areaIndex (2,3,7),true,(9561/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[20, 430, 462, 22, 47, 431, 37],⟨areaIndex (0,8,9),true,(96061/500000)⟩⟩, .regular ⟨.polynomial 9,[438, 23, 15, 432, 20, 431, 38],⟨areaIndex (5,8,9),true,(92533/500000)⟩⟩,
   .regular ⟨.polynomial 11,[467, 7, 445],⟨areaIndex (0,2,4),true,(94721/250000)⟩⟩, .regular ⟨.polynomial 46,[463, 2, 434],⟨areaIndex (0,3,9),true,(189061/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 454, 15],⟨areaIndex (1,2,3),true,(176911/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 9, 448],⟨areaIndex (1,2,4),true,(196181/500000)⟩⟩,
   .regular ⟨.polynomial 40,[455, 7, 441],⟨areaIndex (1,3,4),true,(72411/200000)⟩⟩, .regular ⟨.polynomial 13,[16, 9, 442],⟨areaIndex (2,3,4),true,(356817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[450, 447, 8],⟨areaIndex (2,5,9),true,(290787/1000000)⟩⟩, .regular ⟨.polynomial 17,[442, 441, 15],⟨areaIndex (3,5,7),true,(339683/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[443, 441, 8],⟨areaIndex (3,5,9),true,(185533/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(176911/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(176911/500000)⟩, ⟨areaIndex (3,5,9),true,(185533/500000)⟩, ⟨areaIndex (3,5,7),true,(339683/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(290787/1000000)⟩, ⟨areaIndex (2,3,4),true,(356817/1000000)⟩, ⟨areaIndex (1,3,4),true,(72411/200000)⟩,
   ⟨areaIndex (1,2,4),true,(196181/500000)⟩, ⟨areaIndex (1,2,3),true,(176911/500000)⟩, ⟨areaIndex (0,3,9),true,(189061/500000)⟩,
   ⟨areaIndex (0,2,4),true,(94721/250000)⟩, ⟨areaIndex (5,8,9),true,(92533/500000)⟩, ⟨areaIndex (0,8,9),true,(96061/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 20,[31],⟨areaIndex (3,4,5),false,(149391/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(643183/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28],⟨areaIndex (2,3,4),false,(609541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[442, 463, 470, 47, 18, 16, 445],⟨areaIndex (4,7,8),true,(107291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[442, 27, 33, 481, 475, 30, 453],⟨areaIndex (4,5,7),true,(6397/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[443, 26, 477, 42, 476, 31, 454],⟨areaIndex (4,5,8),true,(6203/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[437, 29, 468, 30, 487, 26, 25],⟨areaIndex (0,5,7),true,(98693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[406, 9, 461, 30, 491, 37, 488],⟨areaIndex (0,1,7),true,(31169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[407, 453, 44, 29, 492, 38, 489],⟨areaIndex (0,1,8),true,(27033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 463, 464, 447, 483, 28],⟨areaIndex (0,3,7),false,(596323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[8, 5, 464, 465, 447, 481],⟨areaIndex (0,4,7),false,(147131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 6, 465, 466, 17, 11],⟨areaIndex (1,2,7),true,(107893/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(107893/1000000)⟩, ⟨areaIndex (0,4,7),false,(147131/250000)⟩, ⟨areaIndex (0,3,7),false,(596323/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(27033/125000)⟩, ⟨areaIndex (0,1,7),true,(31169/250000)⟩, ⟨areaIndex (0,5,7),true,(98693/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6203/50000)⟩, ⟨areaIndex (4,5,7),true,(6397/31250)⟩, ⟨areaIndex (4,7,8),true,(107291/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(609541/1000000)⟩, ⟨areaIndex (2,4,5),false,(643183/1000000)⟩, ⟨areaIndex (3,4,5),false,(149391/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 7, 466, 467, 16, 43],⟨areaIndex (2,3,7),true,(19123/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 467, 468, 10, 12],⟨areaIndex (3,4,7),false,(59559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 9, 468, 469, 413, 463],⟨areaIndex (3,5,7),false,(631261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 10, 469, 470, 472, 461, 16],⟨areaIndex (3,7,9),true,(1601/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[38, 458, 459, 463, 48, 25, 491],⟨areaIndex (0,2,8),true,(87987/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[39, 459, 460, 464, 48, 43, 20],⟨areaIndex (2,5,8),true,(362059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 460, 461, 465, 5, 473, 469],⟨areaIndex (2,7,8),true,(101381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 37, 463, 464, 476, 22, 470],⟨areaIndex (2,8,9),true,(61069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[441, 30, 463, 465, 49, 13, 487],⟨areaIndex (0,7,8),true,(14861/100000)⟩⟩, .regular ⟨.polynomial 22,[2, 465],⟨areaIndex (0,2,3),true,(701231/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 466],⟨areaIndex (2,3,5),true,(701231/1000000)⟩⟩, .regular ⟨.polynomial 25,[495, 2, 467],⟨areaIndex (0,3,7),true,(33461/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(33461/100000)⟩, ⟨areaIndex (2,3,5),true,(701231/1000000)⟩, ⟨areaIndex (0,2,3),true,(701231/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14861/100000)⟩, ⟨areaIndex (2,8,9),true,(61069/500000)⟩, ⟨areaIndex (2,7,8),true,(101381/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(362059/1000000)⟩, ⟨areaIndex (0,2,8),true,(87987/250000)⟩, ⟨areaIndex (3,7,9),true,(1601/10000)⟩,
   ⟨areaIndex (3,5,7),false,(631261/1000000)⟩, ⟨areaIndex (3,4,7),false,(59559/125000)⟩, ⟨areaIndex (2,3,7),true,(19123/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 25,[14, 496, 468],⟨areaIndex (0,7,8),false,(410323/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 487, 12],⟨areaIndex (1,2,3),true,(353877/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 42, 481],⟨areaIndex (1,2,4),true,(392409/1000000)⟩⟩, .regular ⟨.polynomial 28,[482, 481, 22],⟨areaIndex (2,4,5),true,(24419/62500)⟩⟩,
   .regular ⟨.polynomial 29,[475, 472, 24],⟨areaIndex (3,4,7),true,(293291/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 483, 29, 484, 27],⟨areaIndex (1,2,7),true,(1079/10000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 484, 7, 485, 28],⟨areaIndex (2,3,7),true,(76493/500000)⟩⟩, .regular ⟨.polynomial 43,[464, 28, 505, 488, 9],⟨areaIndex (3,4,9),false,(332561/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 476, 504, 1, 22],⟨areaIndex (2,3,8),true,(6661/50000)⟩⟩, .regular ⟨.polynomial 31,[514, 10, 52, 33, 461],⟨areaIndex (0,2,5),true,(53861/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 483, 505, 11, 32],⟨areaIndex (0,3,5),true,(116969/1000000)⟩⟩, .regular ⟨.polynomial 5,[489, 496, 16, 498, 17, 497, 466],⟨areaIndex (5,7,8),true,(76859/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(76859/500000)⟩, ⟨areaIndex (0,3,5),true,(116969/1000000)⟩, ⟨areaIndex (0,2,5),true,(53861/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6661/50000)⟩, ⟨areaIndex (3,4,9),false,(332561/500000)⟩, ⟨areaIndex (2,3,7),true,(76493/500000)⟩,
   ⟨areaIndex (1,2,7),true,(1079/10000)⟩, ⟨areaIndex (3,4,7),true,(293291/1000000)⟩, ⟨areaIndex (2,4,5),true,(24419/62500)⟩,
   ⟨areaIndex (1,2,4),true,(392409/1000000)⟩, ⟨areaIndex (1,2,3),true,(353877/1000000)⟩, ⟨areaIndex (0,7,8),false,(410323/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 7,[510, 490, 7, 2, 12, 8, 435],⟨areaIndex (0,4,7),true,(193047/1000000)⟩⟩, .regular ⟨.polynomial 47,[511, 40, 483, 3, 45, 9, 436],⟨areaIndex (0,4,9),true,(60007/250000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 492, 9, 38, 500, 10, 437],⟨areaIndex (1,4,7),true,(95799/500000)⟩⟩, .regular ⟨.polynomial 48,[40, 494, 42, 10, 496, 34, 438],⟨areaIndex (4,7,9),true,(153067/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 34, 5, 54, 6, 487, 439],⟨areaIndex (0,4,8),true,(123803/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 483, 498, 0, 516, 488, 474],⟨areaIndex (2,4,8),true,(13061/100000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 36, 505, 0, 42, 489, 441],⟨areaIndex (1,4,8),true,(1761/10000)⟩⟩, .regular ⟨.polynomial 44,[20, 510, 8, 494, 9, 27, 481],⟨areaIndex (5,7,9),true,(104799/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 486, 518, 24, 53, 487, 41],⟨areaIndex (0,8,9),true,(192303/1000000)⟩⟩, .regular ⟨.polynomial 9,[494, 25, 17, 488, 22, 487, 42],⟨areaIndex (5,8,9),true,(37047/200000)⟩⟩,
   .regular ⟨.polynomial 49,[484, 518, 13],⟨areaIndex (0,2,8),false,(332213/500000)⟩⟩, .regular ⟨.polynomial 11,[524, 10, 502],⟨areaIndex (0,2,4),true,(379047/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(379047/1000000)⟩, ⟨areaIndex (0,2,8),false,(332213/500000)⟩, ⟨areaIndex (5,8,9),true,(37047/200000)⟩,
   ⟨areaIndex (0,8,9),true,(192303/1000000)⟩, ⟨areaIndex (5,7,9),true,(104799/1000000)⟩, ⟨areaIndex (1,4,8),true,(1761/10000)⟩,
   ⟨areaIndex (2,4,8),true,(13061/100000)⟩, ⟨areaIndex (0,4,8),true,(123803/1000000)⟩, ⟨areaIndex (4,7,9),true,(153067/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(95799/500000)⟩, ⟨areaIndex (0,4,9),true,(60007/250000)⟩, ⟨areaIndex (0,4,7),true,(193047/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[24, 37, 34],⟨areaIndex (0,3,4),false,(365193/500000)⟩⟩, .regular ⟨.polynomial 46,[521, 4, 492],⟨areaIndex (0,3,9),true,(378303/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 512, 19],⟨areaIndex (1,2,3),true,(176943/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 12, 506],⟨areaIndex (1,2,4),true,(196249/500000)⟩⟩,
   .regular ⟨.polynomial 40,[513, 9, 499],⟨areaIndex (1,3,4),true,(3621/10000)⟩⟩, .regular ⟨.polynomial 13,[20, 11, 500],⟨areaIndex (2,3,4),true,(35683/100000)⟩⟩,
   .regular ⟨.polynomial 16,[508, 505, 10],⟨areaIndex (2,5,9),true,(290799/1000000)⟩⟩, .regular ⟨.polynomial 17,[500, 499, 19],⟨areaIndex (3,5,7),true,(169859/500000)⟩⟩,
   .regular ⟨.polynomial 18,[501, 499, 10],⟨areaIndex (3,5,9),true,(74247/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(176943/500000)⟩⟩,
   .regular ⟨.polynomial 20,[35],⟨areaIndex (3,4,5),false,(298769/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(64317/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(64317/100000)⟩, ⟨areaIndex (3,4,5),false,(298769/1000000)⟩, ⟨areaIndex (1,2,5),true,(176943/500000)⟩,
   ⟨areaIndex (3,5,9),true,(74247/200000)⟩, ⟨areaIndex (3,5,7),true,(169859/500000)⟩, ⟨areaIndex (2,5,9),true,(290799/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(35683/100000)⟩, ⟨areaIndex (1,3,4),true,(3621/10000)⟩, ⟨areaIndex (1,2,4),true,(196249/500000)⟩,
   ⟨areaIndex (1,2,3),true,(176943/500000)⟩, ⟨areaIndex (0,3,9),true,(378303/1000000)⟩, ⟨areaIndex (0,3,4),false,(365193/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (2,3,4),false,(38081/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[501, 522, 533, 52, 27, 3, 460],⟨areaIndex (2,5,8),false,(325157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[501, 522, 529, 54, 21, 19, 504],⟨areaIndex (4,7,8),true,(53651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[501, 32, 39, 540, 534, 35, 512],⟨areaIndex (4,5,7),true,(40969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[502, 31, 536, 47, 535, 36, 513],⟨areaIndex (4,5,8),true,(24817/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,5,7, true⟩,[55, 509, 44, 537, 58, 50],⟨areaIndex (5,7,8),false,(104743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[465, 10, 520, 35, 8, 529],⟨areaIndex (1,5,7),true,(197641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 521, 522, 505, 541, 32],⟨areaIndex (0,3,7),false,(149079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[8, 4, 522, 523, 505, 539],⟨areaIndex (0,4,7),false,(588519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 5, 523, 524, 17, 11],⟨areaIndex (1,2,7),true,(26981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 6, 524, 525, 16, 47],⟨areaIndex (2,3,7),true,(152991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 525, 526, 10, 12],⟨areaIndex (3,4,7),false,(238147/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(238147/500000)⟩, ⟨areaIndex (2,3,7),true,(152991/1000000)⟩, ⟨areaIndex (1,2,7),true,(26981/250000)⟩,
   ⟨areaIndex (0,4,7),false,(588519/1000000)⟩, ⟨areaIndex (0,3,7),false,(149079/250000)⟩, ⟨areaIndex (1,5,7),true,(197641/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(104743/250000)⟩, ⟨areaIndex (4,5,8),true,(24817/200000)⟩, ⟨areaIndex (4,5,7),true,(40969/200000)⟩,
   ⟨areaIndex (4,7,8),true,(53651/500000)⟩, ⟨areaIndex (2,5,8),false,(325157/500000)⟩, ⟨areaIndex (2,3,4),false,(38081/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 8, 526, 527, 471, 521],⟨areaIndex (3,5,7),false,(126251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 9, 527, 528, 530, 519, 16],⟨areaIndex (3,7,9),true,(80063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 10, 528, 529, 14],⟨areaIndex (4,5,7),false,(45717/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[3, 12, 519, 522, 26, 6],⟨areaIndex (0,4,8),false,(560073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[4, 13, 520, 523, 525, 3],⟨areaIndex (3,5,8),false,(347627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[5, 14, 521, 524, 18, 2],⟨areaIndex (4,5,8),false,(332219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[46, 520, 521, 525, 56, 30, 553],⟨areaIndex (0,2,8),true,(176013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[47, 521, 522, 526, 56, 51, 24],⟨areaIndex (2,5,8),true,(90539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 522, 523, 527, 9, 535, 531],⟨areaIndex (2,7,8),true,(25347/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25347/250000)⟩, ⟨areaIndex (2,5,8),true,(90539/250000)⟩, ⟨areaIndex (0,2,8),true,(176013/500000)⟩,
   ⟨areaIndex (4,5,8),false,(332219/1000000)⟩, ⟨areaIndex (3,5,8),false,(347627/1000000)⟩, ⟨areaIndex (0,4,8),false,(560073/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(45717/100000)⟩, ⟨areaIndex (3,7,9),true,(80063/500000)⟩, ⟨areaIndex (3,5,7),false,(126251/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(5915201523/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,4),true,(11227/100000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(701231/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,2,5),true,(53861/500000)⟩, ⟨areaIndex (0,2,5),false,(365130680283/500000000000)⟩, ⟨areaIndex (0,2,8),true,(176013/500000)⟩,
   ⟨areaIndex (0,2,8),false,(332213/500000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,9),false,(128364272897/200000000000)⟩,
   ⟨areaIndex (0,3,4),true,(85796097/625000000)⟩, ⟨areaIndex (0,3,5),true,(116969/1000000)⟩, ⟨areaIndex (0,3,5),false,(414179/500000)⟩,
   ⟨areaIndex (0,3,7),true,(33461/100000)⟩, ⟨areaIndex (0,3,7),false,(149079/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(378303/1000000)⟩, ⟨areaIndex (0,3,9),false,(196529/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(123803/1000000)⟩, ⟨areaIndex (0,4,8),false,(560073/1000000)⟩, ⟨areaIndex (0,4,9),true,(60007/250000)⟩,
   ⟨areaIndex (0,4,9),false,(26963855977/31250000000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(410323/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(176943/500000)⟩,
   ⟨areaIndex (1,2,5),false,(769307/1000000)⟩, ⟨areaIndex (1,2,7),true,(26981/250000)⟩, ⟨areaIndex (1,3,4),true,(3621/10000)⟩,
   ⟨areaIndex (1,3,4),false,(88773/100000)⟩, ⟨areaIndex (1,3,5),true,(39677/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(95799/500000)⟩, ⟨areaIndex (1,5,7),true,(197641/1000000)⟩, ⟨areaIndex (2,3,4),true,(35683/100000)⟩,
   ⟨areaIndex (2,3,5),true,(701231/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(6661/50000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(24419/62500)⟩, ⟨areaIndex (2,4,5),false,(64317/100000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(13061/100000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(90539/250000)⟩, ⟨areaIndex (2,5,8),false,(325157/500000)⟩, ⟨areaIndex (2,5,9),true,(290799/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(151254681677/200000000000)⟩, ⟨areaIndex (2,7,8),true,(25347/250000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(293291/1000000)⟩, ⟨areaIndex (3,4,7),false,(238147/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(169859/500000)⟩,
   ⟨areaIndex (3,5,7),false,(126251/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(347627/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(74247/200000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(80063/500000)⟩,
   ⟨areaIndex (3,7,9),false,(127331728687/250000000000)⟩, ⟨areaIndex (4,5,7),true,(40969/200000)⟩, ⟨areaIndex (4,5,7),false,(45717/100000)⟩,
   ⟨areaIndex (4,5,8),true,(24817/200000)⟩, ⟨areaIndex (4,5,8),false,(332219/1000000)⟩, ⟨areaIndex (4,7,8),true,(53651/500000)⟩,
   ⟨areaIndex (4,7,9),true,(153067/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(76859/500000)⟩,
   ⟨areaIndex (5,7,8),false,(104743/250000)⟩, ⟨areaIndex (5,7,9),true,(104799/1000000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage2
