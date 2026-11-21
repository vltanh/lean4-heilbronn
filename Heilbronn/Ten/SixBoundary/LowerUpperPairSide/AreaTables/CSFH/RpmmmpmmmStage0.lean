module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30509/250000),(285053/1000000)), ((106177/1000000),(375891/1000000)), ((127039/250000),(867503/1000000)), ((416189/1000000),(821691/1000000)), ((106177/1000000),(569451/1000000)), ((63201/125000),(498559/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((428043/1000000),(226703/250000)), ((85199/250000),(92963/125000)), ((199177/1000000),(612731/1000000)), ((543731/1000000),(907/1000)), ((800177/1000000),(1)), ((24417/200000),(317451/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(712789555873/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(545311738969/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(373530635529/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(226993429347/250000000000)⟩, ⟨areaIndex (1,4,9),false,(893823/1000000)⟩, ⟨areaIndex (1,4,5),false,(7111164501/12500000000)⟩,
   ⟨areaIndex (1,3,4),false,(893823/1000000)⟩, ⟨areaIndex (1,2,4),false,(380663/500000)⟩, ⟨areaIndex (0,4,9),false,(877958797327/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(249158159991/500000000000)⟩, ⟨areaIndex (0,3,4),false,(846731716919/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(428036749243/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(260413048623/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(471996202671/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(18881404773/200000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(150341081187/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(393570680113/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(67877902967/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(106177/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153268283081/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (712789555873/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (545311738969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (373530635529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (226993429347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (893823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (7111164501/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (380663/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (877958797327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (249158159991/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (846731716919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (428036749243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (260413048623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (471996202671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (18881404773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (150341081187/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (393570680113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (67877902967/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106177/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (153268283081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (4,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (4,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 3 1 4 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 3 2 4 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 4 2 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 0 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 0 4 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 1 2 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 1 4 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 8 0 3 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 9 0 1 3 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 1 3 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 8 9 0 2 3 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 8 9 0 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,5,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,4,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (5,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((175583/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (1,2,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,4,9) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (1,8,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,4) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,4,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,8,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (4,5,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,0,5,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,5,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 2 1 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 3 2 4 7 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 4 0 2 3 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 8 0 4 5 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 4 5 7 8 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 4 8 0 1 5 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 8 1 2 4 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 7 8 0 2 5 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 7 8 0 3 4 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 7 8 1 2 5 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 8 9 1 3 4 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,2,4,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,4,9)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,3,4,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (0,3,7,8)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (0,4,5,9)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,7,8,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (1,2,4,9)

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (1,3,7,8)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (1,4,7,9)

def clause103 : Clause := [(relation103.index facts true).getD []]

def terms104 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause104 : Clause := [(terms104.index facts).getD []]

theorem clause104_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause104).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms104 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms104,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms105 : SignedPoly := [((1),[(0,2,5),(0,2,7)]), ((-20164/15625),[(0,2,5)]), ((-20164/15625),[(0,5,7)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms105 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 7)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation106 : Relation := .fan (0,2,4) 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (0,4,7) 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .fan (0,4,9) 7

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .fan (1,4,9) 7

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 0 3 1 4 5 7

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 0 3 4 7 8 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 0 7 1 2 3 4

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 0 7 3 4 5 9

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .six 3 7 0 1 5 9

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 5 7 0 2 3 9

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 5 7 1 2 3 9

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 5 8 0 2 4 9

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (0,4,7,9)

def clause123 : Clause := [(relation123.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hbox hs,
   clause51_holds S hbox hs,
   clause52_holds S hbox hs,
   clause53_holds S hbox hs,
   clause54_holds S hbox hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   clause104_holds S hs,
   clause105_holds S hs,
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11],⟨areaIndex (4,7,8),false,(5647/50000)⟩⟩, .regular ⟨.polynomial 1,[11, 47, 27],⟨areaIndex (0,3,8),false,(165183/250000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 46, 26],⟨areaIndex (0,3,5),true,(280407/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 49, 17],⟨areaIndex (0,8,9),false,(691959/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 27, 22],⟨areaIndex (3,4,8),false,(22457/62500)⟩⟩, .regular ⟨.polynomial 5,[5, 20, 18],⟨areaIndex (4,5,7),false,(52679/100000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 24, 18],⟨areaIndex (4,8,9),false,(34079/100000)⟩⟩, .regular ⟨.polynomial 6,[7, 25, 21],⟨areaIndex (5,8,9),false,(52679/100000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 44, 64, 50, 15],⟨areaIndex (0,1,9),true,(19549/200000)⟩⟩, .regular ⟨.polynomial 8,[52, 48, 51, 50, 13],⟨areaIndex (1,2,3),true,(50619/500000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 32, 7, 42, 13],⟨areaIndex (0,3,9),true,(2243/20000)⟩⟩, .regular ⟨.polynomial 10,[67, 28, 59, 47, 19],⟨areaIndex (1,4,5),true,(157443/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(157443/1000000)⟩, ⟨areaIndex (0,3,9),true,(2243/20000)⟩, ⟨areaIndex (1,2,3),true,(50619/500000)⟩,
   ⟨areaIndex (0,1,9),true,(19549/200000)⟩, ⟨areaIndex (5,8,9),false,(52679/100000)⟩, ⟨areaIndex (4,8,9),false,(34079/100000)⟩,
   ⟨areaIndex (4,5,7),false,(52679/100000)⟩, ⟨areaIndex (3,4,8),false,(22457/62500)⟩, ⟨areaIndex (0,8,9),false,(691959/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(280407/1000000)⟩, ⟨areaIndex (0,3,8),false,(165183/250000)⟩, ⟨areaIndex (4,7,8),false,(5647/50000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 29, 60, 41, 20],⟨areaIndex (2,4,5),true,(340659/1000000)⟩⟩, .regular ⟨.polynomial 12,[54, 43, 50, 47, 20],⟨areaIndex (3,4,8),true,(118857/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 44, 51, 45, 13],⟨areaIndex (1,2,4),true,(306321/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 44, 51, 45, 22],⟨areaIndex (4,8,9),true,(118857/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 0, 53, 33, 20],⟨areaIndex (4,5,8),true,(18629/200000)⟩⟩, .regular ⟨.polynomial 16,[0, 32, 34, 33, 11],⟨areaIndex (4,8,9),true,(138963/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 29, 34, 30, 11],⟨areaIndex (5,7,8),true,(25389/250000)⟩⟩, .regular ⟨.polynomial 18,[61, 44, 55, 51, 21],⟨areaIndex (1,3,9),true,(97971/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[62, 37, 55, 49, 24],⟨areaIndex (2,5,9),true,(76747/500000)⟩⟩, .regular ⟨.polynomial 20,[38, 32, 3, 34, 13],⟨areaIndex (4,7,9),true,(36763/250000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 11, 0, 79, 58, 71, 32],⟨areaIndex (1,7,9),true,(34949/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 72, 42, 76, 54, 20, 33],⟨areaIndex (2,5,7),true,(157677/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(157677/1000000)⟩, ⟨areaIndex (1,7,9),true,(34949/250000)⟩, ⟨areaIndex (4,7,9),true,(36763/250000)⟩,
   ⟨areaIndex (2,5,9),true,(76747/500000)⟩, ⟨areaIndex (1,3,9),true,(97971/1000000)⟩, ⟨areaIndex (5,7,8),true,(25389/250000)⟩,
   ⟨areaIndex (4,8,9),true,(138963/1000000)⟩, ⟨areaIndex (4,5,8),true,(18629/200000)⟩, ⟨areaIndex (4,8,9),true,(118857/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(306321/1000000)⟩, ⟨areaIndex (3,4,8),true,(118857/1000000)⟩, ⟨areaIndex (2,4,5),true,(340659/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52, 13, 35, 77, 51, 73, 22],⟨areaIndex (2,7,9),true,(93271/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 77, 52, 73, 4, 71, 33],⟨areaIndex (2,5,8),true,(85441/500000)⟩⟩,
   .regular ⟨.polynomial 25,[75, 62, 47, 82, 15, 64, 32],⟨areaIndex (0,7,9),true,(118263/1000000)⟩⟩, .regular ⟨.polynomial 26,[74, 50, 43, 24, 73, 51, 28],⟨areaIndex (0,7,8),true,(3477/31250)⟩⟩,
   .regular ⟨.polynomial 27,[13, 51, 58, 68, 65, 61, 29],⟨areaIndex (1,2,8),true,(205737/1000000)⟩⟩, .regular ⟨.polynomial 28,[67, 52, 45, 69, 66, 53, 30],⟨areaIndex (1,7,8),true,(143939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[27, 46, 54, 76, 79, 13, 25],⟨areaIndex (0,5,7),true,(30189/250000)⟩⟩, .regular ⟨.polynomial 30,[88, 9, 80, 67, 85, 56, 39],⟨areaIndex (1,3,7),true,(27259/250000)⟩⟩,
   .regular ⟨.polynomial 31,[73, 43, 57, 2, 12, 48, 36],⟨areaIndex (3,7,8),true,(97379/1000000)⟩⟩, .regular ⟨.polynomial 32,[86, 44, 82, 60, 84, 53, 29],⟨areaIndex (2,3,7),true,(18839/200000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 45, 81, 54, 83, 16, 30],⟨areaIndex (3,4,7),true,(18681/125000)⟩⟩, .regular ⟨.polynomial 34,[45, 84, 0],⟨areaIndex (0,4,7),false,(151071/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(151071/250000)⟩, ⟨areaIndex (3,4,7),true,(18681/125000)⟩, ⟨areaIndex (2,3,7),true,(18839/200000)⟩,
   ⟨areaIndex (3,7,8),true,(97379/1000000)⟩, ⟨areaIndex (1,3,7),true,(27259/250000)⟩, ⟨areaIndex (0,5,7),true,(30189/250000)⟩,
   ⟨areaIndex (1,7,8),true,(143939/1000000)⟩, ⟨areaIndex (1,2,8),true,(205737/1000000)⟩, ⟨areaIndex (0,7,8),true,(3477/31250)⟩,
   ⟨areaIndex (0,7,9),true,(118263/1000000)⟩, ⟨areaIndex (2,5,8),true,(85441/500000)⟩, ⟨areaIndex (2,7,9),true,(93271/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[85, 5, 60],⟨areaIndex (0,3,5),true,(76689/250000)⟩⟩, .regular ⟨.polynomial 36,[46, 45, 54],⟨areaIndex (0,5,9),false,(170569/250000)⟩⟩,
   .regular ⟨.polynomial 37,[84, 10, 54],⟨areaIndex (0,4,7),true,(18579/62500)⟩⟩, .regular ⟨.polynomial 38,[85, 47, 21],⟨areaIndex (0,8,9),false,(161499/250000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 77, 70],⟨areaIndex (1,2,4),true,(391737/1000000)⟩⟩, .regular ⟨.polynomial 40,[78, 11, 57],⟨areaIndex (1,4,7),true,(329939/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[79, 46, 24],⟨areaIndex (1,8,9),false,(33093/50000)⟩⟩, .regular ⟨.polynomial 42,[13, 20, 54],⟨areaIndex (1,8,9),true,(75347/200000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 75, 9],⟨areaIndex (2,3,4),true,(336643/1000000)⟩⟩, .regular ⟨.polynomial 44,[75, 19, 28],⟨areaIndex (2,4,5),true,(357027/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[77, 21, 24],⟨areaIndex (2,4,9),true,(333323/1000000)⟩⟩, .regular ⟨.polynomial 46,[75, 22, 58],⟨areaIndex (2,8,9),true,(279271/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(279271/1000000)⟩, ⟨areaIndex (2,4,9),true,(333323/1000000)⟩, ⟨areaIndex (2,4,5),true,(357027/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(336643/1000000)⟩, ⟨areaIndex (1,8,9),true,(75347/200000)⟩, ⟨areaIndex (1,8,9),false,(33093/50000)⟩,
   ⟨areaIndex (1,4,7),true,(329939/1000000)⟩, ⟨areaIndex (1,2,4),true,(391737/1000000)⟩, ⟨areaIndex (0,8,9),false,(161499/250000)⟩,
   ⟨areaIndex (0,4,7),true,(18579/62500)⟩, ⟨areaIndex (0,5,9),false,(170569/250000)⟩, ⟨areaIndex (0,3,5),true,(76689/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[34, 71, 31],⟨areaIndex (3,4,5),true,(152501/500000)⟩⟩, .regular ⟨.polynomial 48,[49, 27, 62],⟨areaIndex (4,5,7),false,(236369/500000)⟩⟩,
   .regular ⟨.polynomial 49,[31, 63, 61],⟨areaIndex (5,8,9),true,(71889/250000)⟩⟩, .regular ⟨.polynomial 50,[101],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 51,[93],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (2,4,9),false,(642973/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7],⟨areaIndex (2,4,5),false,(666677/1000000)⟩⟩, .regular ⟨.polynomial 53,[72],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 54,[73],⟨areaIndex (3,4,9),false,(36783/200000)⟩⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [16, 2] ⟨areaIndex (1,2,5),true,(68223/500000)⟩,
   .support 56 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [10, 18] ⟨areaIndex (0,2,9),true,(102919/1000000)⟩, .regular ⟨.polynomial 57,[10],⟨areaIndex (2,3,5),false,(347499/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(347499/500000)⟩, ⟨areaIndex (0,2,9),true,(102919/1000000)⟩, ⟨areaIndex (1,2,5),true,(68223/500000)⟩,
   ⟨areaIndex (3,4,9),false,(36783/200000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(666677/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(642973/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (5,8,9),true,(71889/250000)⟩, ⟨areaIndex (4,5,7),false,(236369/500000)⟩, ⟨areaIndex (3,4,5),true,(152501/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[15],⟨areaIndex (2,4,5),false,(663357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[71, 26, 22, 110, 52, 41, 97],⟨areaIndex (1,7,9),true,(163313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[26, 78, 34, 108, 112, 27],⟨areaIndex (3,4,8),true,(129807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[23, 74, 36, 35, 113, 0, 88],⟨areaIndex (3,4,7),true,(9313/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[71, 94, 101, 35, 54, 70],⟨areaIndex (1,3,8),false,(331543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[71, 1, 23, 33, 120, 28, 113],⟨areaIndex (0,5,7),true,(2686/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[72, 2, 24, 34, 72],⟨areaIndex (1,4,7),false,(598527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 34, 37, 35, 109, 99, 19],⟨areaIndex (2,7,9),true,(123629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[1, 84, 38, 105, 109, 4],⟨areaIndex (3,4,8),true,(17097/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[73, 51, 25, 106, 57, 86],⟨areaIndex (4,5,8),true,(48343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[27, 81, 8, 40, 111, 1, 95],⟨areaIndex (3,4,7),true,(753/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 95, 47, 37, 129, 128, 126],⟨areaIndex (0,1,7),true,(106673/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(106673/1000000)⟩, ⟨areaIndex (3,4,7),true,(753/4000)⟩, ⟨areaIndex (4,5,8),true,(48343/500000)⟩,
   ⟨areaIndex (3,4,8),true,(17097/125000)⟩, ⟨areaIndex (2,7,9),true,(123629/1000000)⟩, ⟨areaIndex (1,4,7),false,(598527/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2686/15625)⟩, ⟨areaIndex (1,3,8),false,(331543/500000)⟩, ⟨areaIndex (3,4,7),true,(9313/50000)⟩,
   ⟨areaIndex (3,4,8),true,(129807/1000000)⟩, ⟨areaIndex (1,7,9),true,(163313/1000000)⟩, ⟨areaIndex (2,4,5),false,(663357/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[73, 2, 95, 3, 129, 128, 127],⟨areaIndex (0,1,8),true,(105933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[23, 54, 89, 3, 98, 95, 94],⟨areaIndex (3,8,9),true,(129591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[24, 55, 90, 4, 91, 52],⟨areaIndex (4,8,9),true,(166603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[75, 24, 0, 5, 34, 17, 117],⟨areaIndex (1,2,8),true,(27959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, false⟩,[76, 25, 1, 6, 64, 80],⟨areaIndex (1,4,8),false,(143759/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[77, 26, 2, 7, 78, 20],⟨areaIndex (3,4,8),false,(276299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[78, 27, 3, 8, 78],⟨areaIndex (5,8,9),false,(449501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,4, false⟩,[0, 90, 92, 60, 67, 2, 83],⟨areaIndex (1,4,7),false,(550879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[1, 91, 93, 61, 97, 5],⟨areaIndex (4,7,9),true,(35611/200000)⟩⟩, .regular ⟨.polynomial 59,[48, 97],⟨areaIndex (0,3,4),true,(697229/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 98],⟨areaIndex (1,3,4),true,(697229/1000000)⟩⟩, .regular ⟨.polynomial 2,[132, 17, 107],⟨areaIndex (0,3,5),true,(22369/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(22369/62500)⟩, ⟨areaIndex (1,3,4),true,(697229/1000000)⟩, ⟨areaIndex (0,3,4),true,(697229/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(35611/200000)⟩, ⟨areaIndex (1,4,7),false,(550879/1000000)⟩, ⟨areaIndex (5,8,9),false,(449501/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(276299/1000000)⟩, ⟨areaIndex (1,4,8),false,(143759/500000)⟩, ⟨areaIndex (1,2,8),true,(27959/125000)⟩,
   ⟨areaIndex (4,8,9),true,(166603/1000000)⟩, ⟨areaIndex (3,8,9),true,(129591/1000000)⟩, ⟨areaIndex (0,1,8),true,(105933/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[92, 130, 9],⟨areaIndex (0,8,9),false,(154589/250000)⟩⟩, .regular ⟨.polynomial 61,[9, 122, 115],⟨areaIndex (1,2,4),true,(51209/125000)⟩⟩,
   .regular ⟨.polynomial 62,[90, 123, 11],⟨areaIndex (1,8,9),false,(31711/50000)⟩⟩, .regular ⟨.polynomial 63,[57, 25, 98],⟨areaIndex (1,8,9),true,(100063/250000)⟩⟩,
   .regular ⟨.polynomial 64,[54, 119, 17],⟨areaIndex (2,3,4),true,(75089/200000)⟩⟩, .regular ⟨.polynomial 65,[120, 21, 8],⟨areaIndex (2,4,9),true,(98671/250000)⟩⟩,
   .regular ⟨.polynomial 66,[118, 22, 101],⟨areaIndex (2,8,9),true,(309629/1000000)⟩⟩, .regular ⟨.polynomial 67,[21, 107, 72],⟨areaIndex (4,5,7),true,(145621/500000)⟩⟩,
   .regular ⟨.polynomial 5,[92, 11, 105],⟨areaIndex (4,5,7),false,(88347/200000)⟩⟩, .regular ⟨.polynomial 68,[151, 9, 148, 146, 41],⟨areaIndex (0,2,5),true,(47823/250000)⟩⟩,
   .regular ⟨.polynomial 69,[149, 139, 85, 142, 56],⟨areaIndex (0,1,4),true,(107921/1000000)⟩⟩, .regular ⟨.polynomial 69,[150, 140, 86, 143, 42],⟨areaIndex (0,5,9),true,(60157/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(60157/250000)⟩, ⟨areaIndex (0,1,4),true,(107921/1000000)⟩, ⟨areaIndex (0,2,5),true,(47823/250000)⟩,
   ⟨areaIndex (4,5,7),false,(88347/200000)⟩, ⟨areaIndex (4,5,7),true,(145621/500000)⟩, ⟨areaIndex (2,8,9),true,(309629/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(98671/250000)⟩, ⟨areaIndex (2,3,4),true,(75089/200000)⟩, ⟨areaIndex (1,8,9),true,(100063/250000)⟩,
   ⟨areaIndex (1,8,9),false,(31711/50000)⟩, ⟨areaIndex (1,2,4),true,(51209/125000)⟩, ⟨areaIndex (0,8,9),false,(154589/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 70,[154, 136, 151, 86, 44],⟨areaIndex (1,2,5),true,(87109/500000)⟩⟩, .regular ⟨.polynomial 7,[155, 133, 2, 139, 104],⟨areaIndex (0,1,9),true,(48979/500000)⟩⟩,
   .regular ⟨.polynomial 71,[4, 7, 39, 72, 42],⟨areaIndex (0,2,8),true,(125517/500000)⟩⟩, .regular ⟨.polynomial 72,[2, 131, 141, 132, 43],⟨areaIndex (1,2,3),true,(91519/500000)⟩⟩,
   .regular ⟨.polynomial 73,[3, 9, 142, 74, 44],⟨areaIndex (1,2,8),true,(114109/500000)⟩⟩, .regular ⟨.polynomial 74,[154, 30, 150, 12, 111],⟨areaIndex (2,3,7),true,(127/1250)⟩⟩,
   .regular ⟨.polynomial 10,[7, 119, 150, 138, 110],⟨areaIndex (1,4,5),true,(79411/500000)⟩⟩, .regular ⟨.polynomial 11,[111, 42, 151, 13, 120],⟨areaIndex (0,2,4),false,(12286/15625)⟩⟩,
   .regular ⟨.polynomial 75,[113, 47, 112, 105, 121],⟨areaIndex (0,3,4),false,(205479/250000)⟩⟩, .regular ⟨.polynomial 75,[23, 122, 114, 48, 106],⟨areaIndex (0,4,9),true,(359637/500000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 123, 115, 49, 114],⟨areaIndex (3,4,5),true,(446751/1000000)⟩⟩, .regular ⟨.polynomial 76,[21, 124, 4, 17, 111],⟨areaIndex (2,4,5),true,(48527/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(48527/125000)⟩, ⟨areaIndex (3,4,5),true,(446751/1000000)⟩, ⟨areaIndex (0,4,9),true,(359637/500000)⟩,
   ⟨areaIndex (0,3,4),false,(205479/250000)⟩, ⟨areaIndex (0,2,4),false,(12286/15625)⟩, ⟨areaIndex (1,4,5),true,(79411/500000)⟩,
   ⟨areaIndex (2,3,7),true,(127/1250)⟩, ⟨areaIndex (1,2,8),true,(114109/500000)⟩, ⟨areaIndex (1,2,3),true,(91519/500000)⟩,
   ⟨areaIndex (0,2,8),true,(125517/500000)⟩, ⟨areaIndex (0,1,9),true,(48979/500000)⟩, ⟨areaIndex (1,2,5),true,(87109/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 77,[113, 51, 112, 109, 125],⟨areaIndex (1,3,4),false,(213271/250000)⟩⟩, .regular ⟨.polynomial 77,[26, 126, 114, 52, 110],⟨areaIndex (1,4,9),true,(695471/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 126, 147, 39, 30],⟨areaIndex (3,4,8),true,(149487/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 36, 148, 128, 115],⟨areaIndex (4,5,8),true,(25453/250000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 31, 129, 128, 19],⟨areaIndex (4,8,9),true,(46787/250000)⟩⟩, .regular ⟨.polynomial 79,[15, 23, 7, 155, 117],⟨areaIndex (0,2,9),true,(118093/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 131, 18, 4, 122],⟨areaIndex (1,5,9),true,(53609/200000)⟩⟩, .regular ⟨.polynomial 81,[1, 137, 19, 147, 59],⟨areaIndex (0,3,9),true,(36161/200000)⟩⟩,
   .regular ⟨.polynomial 82,[2, 133, 20, 26, 124],⟨areaIndex (2,5,9),true,(100761/500000)⟩⟩, .regular ⟨.polynomial 82,[125, 61, 21, 27, 134],⟨areaIndex (0,2,9),false,(50053/200000)⟩⟩,
   .regular ⟨.polynomial 82,[126, 62, 4, 135, 28],⟨areaIndex (0,5,9),false,(236517/500000)⟩⟩, .regular ⟨.polynomial 83,[161, 141, 4, 151, 63],⟨areaIndex (1,3,9),true,(83129/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(83129/500000)⟩, ⟨areaIndex (0,5,9),false,(236517/500000)⟩, ⟨areaIndex (0,2,9),false,(50053/200000)⟩,
   ⟨areaIndex (2,5,9),true,(100761/500000)⟩, ⟨areaIndex (0,3,9),true,(36161/200000)⟩, ⟨areaIndex (1,5,9),true,(53609/200000)⟩,
   ⟨areaIndex (0,2,9),true,(118093/1000000)⟩, ⟨areaIndex (4,8,9),true,(46787/250000)⟩, ⟨areaIndex (4,5,8),true,(25453/250000)⟩,
   ⟨areaIndex (3,4,8),true,(149487/1000000)⟩, ⟨areaIndex (1,4,9),true,(695471/1000000)⟩, ⟨areaIndex (1,3,4),false,(213271/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[124, 64, 5, 30, 137],⟨areaIndex (1,2,9),false,(241667/1000000)⟩⟩, .regular ⟨.polynomial 19,[125, 65, 163, 138, 31],⟨areaIndex (1,5,9),false,(529457/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[139, 133, 9, 135, 43],⟨areaIndex (4,7,9),true,(91153/500000)⟩⟩, .regular ⟨.polynomial 84,[20, 9, 140, 181, 13, 29, 19],⟨areaIndex (1,5,9),true,(275129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 8, 1, 181, 14, 173, 19],⟨areaIndex (1,7,9),true,(46317/250000)⟩⟩, .regular ⟨.polynomial 22,[17, 174, 33, 178, 156, 41, 20],⟨areaIndex (2,5,7),true,(22579/125000)⟩⟩,
   .regular ⟨.polynomial 85,[157, 10, 3, 179, 36, 175, 21],⟨areaIndex (2,7,9),true,(125339/1000000)⟩⟩, .regular ⟨.polynomial 86,[180, 85, 25, 32, 176, 41, 18],⟨areaIndex (0,2,7),true,(162523/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[177, 18, 149, 33, 12, 86, 19],⟨areaIndex (0,7,9),true,(15751/100000)⟩⟩, .regular ⟨.polynomial 87,[177, 41, 146, 56, 33, 166, 137],⟨areaIndex (1,5,8),true,(151623/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[141, 22, 79, 161, 143, 160, 76],⟨areaIndex (5,7,8),true,(22239/200000)⟩⟩, .regular ⟨.polynomial 89,[186, 18, 35, 168, 33, 19, 9],⟨areaIndex (0,4,8),true,(11747/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(11747/125000)⟩, ⟨areaIndex (5,7,8),true,(22239/200000)⟩, ⟨areaIndex (1,5,8),true,(151623/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(15751/100000)⟩, ⟨areaIndex (0,2,7),true,(162523/1000000)⟩, ⟨areaIndex (2,7,9),true,(125339/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(22579/125000)⟩, ⟨areaIndex (1,7,9),true,(46317/250000)⟩, ⟨areaIndex (1,5,9),true,(275129/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(91153/500000)⟩, ⟨areaIndex (1,5,9),false,(529457/1000000)⟩, ⟨areaIndex (1,2,9),false,(241667/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[48, 148, 156, 0, 181, 20, 54],⟨areaIndex (0,5,7),true,(2912/15625)⟩⟩, .regular ⟨.polynomial 30,[190, 10, 182, 23, 61, 158, 141],⟨areaIndex (1,3,7),true,(58397/500000)⟩⟩,
   .regular ⟨.polynomial 90,[48, 83, 44, 4, 176, 22, 138],⟨areaIndex (2,5,8),true,(104671/500000)⟩⟩, .regular ⟨.polynomial 91,[41, 146, 39, 163, 21, 4, 79],⟨areaIndex (0,7,8),true,(87091/500000)⟩⟩,
   .regular ⟨.polynomial 92,[54, 147, 161, 0, 20, 152, 144],⟨areaIndex (3,7,8),true,(55729/500000)⟩⟩, .regular ⟨.polynomial 93,[40, 148, 13, 165, 179, 6, 81],⟨areaIndex (1,7,8),true,(4259/25000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 149, 187, 47, 10, 64, 53],⟨areaIndex (2,3,7),true,(121463/1000000)⟩⟩, .regular ⟨.polynomial 94,[56, 150, 97, 65, 5, 26, 52],⟨areaIndex (3,4,7),true,(5103/25000)⟩⟩,
   .regular ⟨.polynomial 95,[41, 8, 170],⟨areaIndex (0,2,4),true,(43801/100000)⟩⟩, .regular ⟨.polynomial 96,[23, 149, 51],⟨areaIndex (0,2,4),false,(36677/50000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 191, 2],⟨areaIndex (0,4,7),false,(131199/250000)⟩⟩, .regular ⟨.polynomial 97,[61, 151, 86],⟨areaIndex (0,3,9),false,(72929/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(72929/200000)⟩, ⟨areaIndex (0,4,7),false,(131199/250000)⟩, ⟨areaIndex (0,2,4),false,(36677/50000)⟩,
   ⟨areaIndex (0,2,4),true,(43801/100000)⟩, ⟨areaIndex (3,4,7),true,(5103/25000)⟩, ⟨areaIndex (2,3,7),true,(121463/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4259/25000)⟩, ⟨areaIndex (3,7,8),true,(55729/500000)⟩, ⟨areaIndex (0,7,8),true,(87091/500000)⟩,
   ⟨areaIndex (2,5,8),true,(104671/500000)⟩, ⟨areaIndex (1,3,7),true,(58397/500000)⟩, ⟨areaIndex (0,5,7),true,(2912/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[193, 11, 168],⟨areaIndex (0,3,5),true,(23273/62500)⟩⟩, .regular ⟨.polynomial 98,[194, 9, 8],⟨areaIndex (0,3,8),true,(4733/12500)⟩⟩,
   .regular ⟨.polynomial 99,[40, 27, 146],⟨areaIndex (0,4,5),false,(9331/20000)⟩⟩, .regular ⟨.polynomial 37,[15, 11, 163],⟨areaIndex (0,4,7),true,(180579/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 156, 35],⟨areaIndex (0,8,9),false,(119367/200000)⟩⟩, .regular ⟨.polynomial 100,[13, 20, 160],⟨areaIndex (0,8,9),true,(106173/250000)⟩⟩,
   .regular ⟨.polynomial 39,[49, 187, 180],⟨areaIndex (1,2,4),true,(207109/500000)⟩⟩, .regular ⟨.polynomial 101,[30, 155, 61],⟨areaIndex (1,2,4),false,(370403/500000)⟩⟩,
   .regular ⟨.polynomial 102,[18, 14, 15],⟨areaIndex (1,3,8),true,(99653/250000)⟩⟩, .regular ⟨.polynomial 40,[190, 15, 169],⟨areaIndex (1,4,7),true,(8909/25000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 29, 31],⟨areaIndex (1,4,9),true,(361967/500000)⟩⟩, .regular ⟨.polynomial 41,[192, 159, 42],⟨areaIndex (1,8,9),false,(24547/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(24547/40000)⟩, ⟨areaIndex (1,4,9),true,(361967/500000)⟩, ⟨areaIndex (1,4,7),true,(8909/25000)⟩,
   ⟨areaIndex (1,3,8),true,(99653/250000)⟩, ⟨areaIndex (1,2,4),false,(370403/500000)⟩, ⟨areaIndex (1,2,4),true,(207109/500000)⟩,
   ⟨areaIndex (0,8,9),true,(106173/250000)⟩, ⟨areaIndex (0,8,9),false,(119367/200000)⟩, ⟨areaIndex (0,4,7),true,(180579/500000)⟩,
   ⟨areaIndex (0,4,5),false,(9331/20000)⟩, ⟨areaIndex (0,3,8),true,(4733/12500)⟩, ⟨areaIndex (0,3,5),true,(23273/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[18, 31, 167],⟨areaIndex (1,8,9),true,(112157/250000)⟩⟩, .regular ⟨.polynomial 43,[18, 188, 17],⟨areaIndex (2,3,4),true,(418583/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[188, 23, 46],⟨areaIndex (2,4,5),true,(202077/500000)⟩⟩, .regular ⟨.polynomial 45,[190, 32, 36],⟨areaIndex (2,4,9),true,(80129/200000)⟩⟩,
   .regular ⟨.polynomial 46,[188, 33, 171],⟨areaIndex (2,8,9),true,(311339/1000000)⟩⟩, .regular ⟨.polynomial 48,[161, 38, 174],⟨areaIndex (4,5,7),false,(109371/250000)⟩⟩,
   .regular ⟨.polynomial 49,[31, 175, 173],⟨areaIndex (5,8,9),true,(59439/200000)⟩⟩, .regular ⟨.polynomial 50,[81],⟨areaIndex (0,1,3),false,(302771/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[5],⟨areaIndex (2,4,9),false,(297923/500000)⟩⟩, .support 104 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [222, 21] ⟨areaIndex (0,1,9),true,(24659/250000)⟩,
   .support 56 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [5, 17] ⟨areaIndex (0,2,9),true,(64849/500000)⟩, .regular ⟨.polynomial 57,[60],⟨areaIndex (2,3,5),false,(553249/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(553249/1000000)⟩, ⟨areaIndex (0,2,9),true,(64849/500000)⟩, ⟨areaIndex (0,1,9),true,(24659/250000)⟩,
   ⟨areaIndex (2,4,9),false,(297923/500000)⟩, ⟨areaIndex (0,1,3),false,(302771/1000000)⟩, ⟨areaIndex (5,8,9),true,(59439/200000)⟩,
   ⟨areaIndex (4,5,7),false,(109371/250000)⟩, ⟨areaIndex (2,8,9),true,(311339/1000000)⟩, ⟨areaIndex (2,4,9),true,(80129/200000)⟩,
   ⟨areaIndex (2,4,5),true,(202077/500000)⟩, ⟨areaIndex (2,3,4),true,(418583/1000000)⟩, ⟨areaIndex (1,8,9),true,(112157/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[10],⟨areaIndex (2,4,5),false,(581417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[64, 29, 21, 218, 53, 63],⟨areaIndex (0,7,9),true,(160833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[65, 30, 22, 219, 227, 87],⟨areaIndex (1,3,7),true,(23391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[66, 31, 23, 220, 76, 62],⟨areaIndex (1,4,7),false,(64737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[67, 32, 24, 221, 6, 52, 17],⟨areaIndex (1,7,9),true,(99551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[68, 33, 25, 222, 6, 205, 13],⟨areaIndex (2,7,9),true,(136923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[69, 63, 42, 28, 232, 74, 23],⟨areaIndex (1,2,8),true,(251273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[32, 191, 39, 43, 93, 35],⟨areaIndex (3,4,8),true,(160109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,5, false⟩,[184, 63, 26, 44, 82, 7, 120],⟨areaIndex (2,5,8),false,(48403/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[28, 188, 7, 41, 83, 0, 121],⟨areaIndex (2,5,7),false,(136687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 189, 8, 42, 96, 2, 203],⟨areaIndex (3,4,7),true,(51309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[70, 0, 25, 8, 234, 34, 227],⟨areaIndex (0,5,7),true,(2097/10000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(2097/10000)⟩, ⟨areaIndex (3,4,7),true,(51309/250000)⟩, ⟨areaIndex (2,5,7),false,(136687/500000)⟩,
   ⟨areaIndex (2,5,8),false,(48403/125000)⟩, ⟨areaIndex (3,4,8),true,(160109/1000000)⟩, ⟨areaIndex (1,2,8),true,(251273/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(136923/1000000)⟩, ⟨areaIndex (1,7,9),true,(99551/500000)⟩, ⟨areaIndex (1,4,7),false,(64737/125000)⟩,
   ⟨areaIndex (1,3,7),true,(23391/200000)⟩, ⟨areaIndex (0,7,9),true,(160833/1000000)⟩, ⟨areaIndex (2,4,5),false,(581417/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[71, 4, 217, 27, 235, 35, 228],⟨areaIndex (0,5,8),true,(24691/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[9, 197, 43, 218, 98, 2],⟨areaIndex (3,4,8),true,(81029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[186, 69, 25, 219, 240, 40, 64],⟨areaIndex (0,2,8),false,(510197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[187, 70, 26, 220, 240, 78, 67],⟨areaIndex (0,3,8),false,(513403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[188, 71, 27, 221, 89, 78],⟨areaIndex (0,4,8),true,(19487/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[189, 72, 28, 222, 19, 193],⟨areaIndex (0,8,9),false,(582131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[190, 73, 29, 223, 83, 203],⟨areaIndex (4,5,8),true,(52731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[31, 198, 14, 49, 245, 4, 69],⟨areaIndex (0,2,7),false,(346627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[32, 199, 15, 50, 105, 6, 213],⟨areaIndex (3,4,7),true,(206973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 213, 63, 50, 247, 246, 244],⟨areaIndex (0,1,7),true,(112677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[28, 59, 206, 3, 215, 212, 211],⟨areaIndex (3,8,9),true,(132539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[29, 60, 207, 4, 208, 68],⟨areaIndex (4,8,9),true,(191477/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(191477/1000000)⟩, ⟨areaIndex (3,8,9),true,(132539/1000000)⟩, ⟨areaIndex (0,1,7),true,(112677/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(206973/1000000)⟩, ⟨areaIndex (0,2,7),false,(346627/1000000)⟩, ⟨areaIndex (4,5,8),true,(52731/500000)⟩,
   ⟨areaIndex (0,8,9),false,(582131/1000000)⟩, ⟨areaIndex (0,4,8),true,(19487/200000)⟩, ⟨areaIndex (0,3,8),false,(513403/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(510197/1000000)⟩, ⟨areaIndex (3,4,8),true,(81029/500000)⟩, ⟨areaIndex (0,5,8),true,(24691/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[192, 29, 0, 5, 51, 98, 25],⟨areaIndex (0,2,8),true,(274793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, false⟩,[193, 30, 1, 6, 46, 74],⟨areaIndex (0,5,8),false,(17163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[194, 31, 2, 7, 195, 137],⟨areaIndex (3,4,8),false,(10579/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[195, 32, 3, 8, 195],⟨areaIndex (5,8,9),false,(415851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,5, false⟩,[0, 207, 209, 65, 2, 77],⟨areaIndex (0,5,7),false,(21139/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[1, 208, 210, 66, 214, 5],⟨areaIndex (4,7,9),true,(99013/500000)⟩⟩,
   .support 105 ⟨areaIndex (0,2,5), areaIndex (0,2,7), areaIndex (0,5,7), (20164/15625)⟩ [1, 10] ⟨areaIndex (0,2,5),false,(231217/500000)⟩, .regular ⟨.polynomial 59,[62, 215],⟨areaIndex (0,3,4),true,(177827/250000)⟩⟩,
   .regular ⟨.polynomial 60,[63, 216],⟨areaIndex (1,3,4),true,(177827/250000)⟩⟩, .regular ⟨.polynomial 106,[8, 16, 231],⟨areaIndex (0,2,4),true,(116307/250000)⟩⟩,
   .regular ⟨.polynomial 2,[251, 22, 226],⟨areaIndex (0,3,5),true,(3957/10000)⟩⟩, .regular ⟨.polynomial 107,[18, 67, 219],⟨areaIndex (0,4,7),true,(364617/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(364617/1000000)⟩, ⟨areaIndex (0,3,5),true,(3957/10000)⟩, ⟨areaIndex (0,2,4),true,(116307/250000)⟩,
   ⟨areaIndex (1,3,4),true,(177827/250000)⟩, ⟨areaIndex (0,3,4),true,(177827/250000)⟩, ⟨areaIndex (0,2,5),false,(231217/500000)⟩,
   ⟨areaIndex (4,7,9),true,(99013/500000)⟩, ⟨areaIndex (0,5,7),false,(21139/62500)⟩, ⟨areaIndex (5,8,9),false,(415851/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(10579/40000)⟩, ⟨areaIndex (0,5,8),false,(17163/50000)⟩, ⟨areaIndex (0,2,8),true,(274793/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 108,[0, 34, 6],⟨areaIndex (0,4,9),true,(180869/250000)⟩⟩, .regular ⟨.polynomial 61,[30, 242, 235],⟨areaIndex (1,2,4),true,(437273/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[52, 33, 8],⟨areaIndex (1,4,9),true,(47093/62500)⟩⟩, .regular ⟨.polynomial 62,[211, 244, 15],⟨areaIndex (1,8,9),false,(304673/500000)⟩⟩,
   .regular ⟨.polynomial 64,[69, 239, 19],⟨areaIndex (2,3,4),true,(105359/250000)⟩⟩, .regular ⟨.polynomial 65,[240, 35, 11],⟨areaIndex (2,4,9),true,(427949/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[238, 36, 221],⟨areaIndex (2,8,9),true,(322923/1000000)⟩⟩, .regular ⟨.polynomial 5,[211, 13, 224],⟨areaIndex (4,5,7),false,(105441/250000)⟩⟩,
   .regular ⟨.polynomial 68,[270, 9, 267, 265, 48],⟨areaIndex (0,2,5),true,(102471/500000)⟩⟩, .regular ⟨.polynomial 110,[271, 261, 268, 11, 14],⟨areaIndex (0,1,4),true,(22453/200000)⟩⟩,
   .regular ⟨.polynomial 111,[272, 9, 0, 47, 72],⟨areaIndex (0,1,9),true,(111573/1000000)⟩⟩, .regular ⟨.polynomial 69,[270, 10, 0, 263, 96],⟨areaIndex (0,1,4),true,(164173/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(164173/1000000)⟩, ⟨areaIndex (0,1,9),true,(111573/1000000)⟩, ⟨areaIndex (0,1,4),true,(22453/200000)⟩,
   ⟨areaIndex (0,2,5),true,(102471/500000)⟩, ⟨areaIndex (4,5,7),false,(105441/250000)⟩, ⟨areaIndex (2,8,9),true,(322923/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(427949/1000000)⟩, ⟨areaIndex (2,3,4),true,(105359/250000)⟩, ⟨areaIndex (1,8,9),false,(304673/500000)⟩,
   ⟨areaIndex (1,4,9),true,(47093/62500)⟩, ⟨areaIndex (1,2,4),true,(437273/1000000)⟩, ⟨areaIndex (0,4,9),true,(180869/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 70,[274, 256, 271, 116, 52],⟨areaIndex (1,2,5),true,(100601/500000)⟩⟩, .regular ⟨.polynomial 7,[275, 10, 1, 259, 65],⟨areaIndex (0,1,9),true,(57601/500000)⟩⟩,
   .regular ⟨.polynomial 112,[273, 11, 0, 115, 96],⟨areaIndex (0,1,4),true,(41727/250000)⟩⟩, .regular ⟨.polynomial 71,[6, 8, 52, 84, 163],⟨areaIndex (0,2,8),true,(61001/200000)⟩⟩,
   .regular ⟨.polynomial 72,[3, 252, 262, 253, 164],⟨areaIndex (1,2,3),true,(191239/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 238, 269, 14, 229],⟨areaIndex (1,4,5),true,(847/4000)⟩⟩,
   .regular ⟨.polynomial 11,[230, 53, 270, 12, 239],⟨areaIndex (0,2,4),false,(339093/500000)⟩⟩, .regular ⟨.polynomial 11,[231, 54, 21, 240, 13],⟨areaIndex (0,4,5),false,(27397/62500)⟩⟩,
   .regular ⟨.polynomial 75,[0, 167, 232, 225, 241],⟨areaIndex (0,3,4),false,(32241/40000)⟩⟩, .regular ⟨.polynomial 75,[25, 242, 1, 168, 226],⟨areaIndex (0,4,9),true,(94677/125000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 243, 4, 16, 230],⟨areaIndex (2,4,5),true,(220449/500000)⟩⟩, .regular ⟨.polynomial 76,[231, 58, 21, 244, 17],⟨areaIndex (1,4,5),false,(505239/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(505239/1000000)⟩, ⟨areaIndex (2,4,5),true,(220449/500000)⟩, ⟨areaIndex (0,4,9),true,(94677/125000)⟩,
   ⟨areaIndex (0,3,4),false,(32241/40000)⟩, ⟨areaIndex (0,4,5),false,(27397/62500)⟩, ⟨areaIndex (0,2,4),false,(339093/500000)⟩,
   ⟨areaIndex (1,4,5),true,(847/4000)⟩, ⟨areaIndex (1,2,3),true,(191239/1000000)⟩, ⟨areaIndex (0,2,8),true,(61001/200000)⟩,
   ⟨areaIndex (0,1,4),true,(41727/250000)⟩, ⟨areaIndex (0,1,9),true,(57601/500000)⟩, ⟨areaIndex (1,2,5),true,(100601/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 77,[0, 171, 232, 229, 245],⟨areaIndex (1,3,4),false,(167243/200000)⟩⟩, .regular ⟨.polynomial 113,[7, 31, 75, 246, 233],⟨areaIndex (4,5,7),true,(64721/200000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 38, 267, 247, 234],⟨areaIndex (4,5,8),true,(11757/100000)⟩⟩, .regular ⟨.polynomial 16,[0, 33, 248, 247, 19],⟨areaIndex (4,8,9),true,(208229/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[19, 249, 280, 115, 63],⟨areaIndex (0,5,9),true,(13843/50000)⟩⟩, .regular ⟨.polynomial 79,[15, 23, 7, 275, 237],⟨areaIndex (0,2,9),true,(33491/250000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 256, 1, 266, 178],⟨areaIndex (0,3,9),true,(206287/1000000)⟩⟩, .regular ⟨.polynomial 82,[243, 179, 2, 25, 252],⟨areaIndex (0,2,9),false,(216389/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[244, 180, 2, 253, 26],⟨areaIndex (0,5,9),false,(410527/1000000)⟩⟩, .regular ⟨.polynomial 19,[241, 181, 279, 254, 27],⟨areaIndex (1,5,9),false,(488301/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[255, 249, 6, 251, 42],⟨areaIndex (4,7,9),true,(50443/250000)⟩⟩, .regular ⟨.polynomial 84,[17, 5, 256, 297, 32, 26, 16],⟨areaIndex (1,5,9),true,(364693/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(364693/1000000)⟩, ⟨areaIndex (4,7,9),true,(50443/250000)⟩, ⟨areaIndex (1,5,9),false,(488301/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(410527/1000000)⟩, ⟨areaIndex (0,2,9),false,(216389/1000000)⟩, ⟨areaIndex (0,3,9),true,(206287/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(33491/250000)⟩, ⟨areaIndex (0,5,9),true,(13843/50000)⟩, ⟨areaIndex (4,8,9),true,(208229/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11757/100000)⟩, ⟨areaIndex (4,5,7),true,(64721/200000)⟩, ⟨areaIndex (1,3,4),false,(167243/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 84,[18, 6, 257, 298, 33, 27, 2],⟨areaIndex (0,2,4),true,(506511/1000000)⟩⟩, .regular ⟨.polynomial 115,[19, 290, 11, 298, 87, 38, 16],⟨areaIndex (1,5,7),true,(260913/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 7, 3, 299, 35, 291, 17],⟨areaIndex (1,7,9),true,(216509/1000000)⟩⟩, .regular ⟨.polynomial 23,[271, 8, 254, 296, 32, 292, 59],⟨areaIndex (2,7,9),true,(72523/500000)⟩⟩,
   .regular ⟨.polynomial 116,[260, 9, 255, 44, 12, 293, 60],⟨areaIndex (4,7,9),true,(6373/31250)⟩⟩, .regular ⟨.polynomial 117,[24, 41, 36, 55, 39, 294, 16],⟨areaIndex (0,2,7),true,(47201/250000)⟩⟩,
   .regular ⟨.polynomial 118,[263, 295, 268, 42, 189, 49, 247],⟨areaIndex (0,7,9),true,(190837/1000000)⟩⟩, .regular ⟨.polynomial 88,[258, 20, 84, 278, 260, 277, 82],⟨areaIndex (5,7,8),true,(129717/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[303, 269, 8, 297, 30, 272, 11],⟨areaIndex (1,3,7),true,(64891/500000)⟩⟩, .regular ⟨.polynomial 89,[304, 17, 16, 286, 31, 18, 11],⟨areaIndex (0,4,8),true,(961/8000)⟩⟩,
   .regular ⟨.polynomial 29,[47, 266, 274, 0, 299, 19, 55],⟨areaIndex (0,5,7),true,(222727/1000000)⟩⟩, .regular ⟨.polynomial 120,[304, 264, 283, 0, 17, 275, 73],⟨areaIndex (0,3,9),true,(21371/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(21371/100000)⟩, ⟨areaIndex (0,5,7),true,(222727/1000000)⟩, ⟨areaIndex (0,4,8),true,(961/8000)⟩,
   ⟨areaIndex (1,3,7),true,(64891/500000)⟩, ⟨areaIndex (5,7,8),true,(129717/1000000)⟩, ⟨areaIndex (0,7,9),true,(190837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47201/250000)⟩, ⟨areaIndex (4,7,9),true,(6373/31250)⟩, ⟨areaIndex (2,7,9),true,(72523/500000)⟩,
   ⟨areaIndex (1,7,9),true,(216509/1000000)⟩, ⟨areaIndex (1,5,7),true,(260913/1000000)⟩, ⟨areaIndex (0,2,4),true,(506511/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 121,[31, 265, 284, 10, 294, 276, 74],⟨areaIndex (1,3,9),true,(185457/1000000)⟩⟩, .regular ⟨.polynomial 122,[12, 90, 43, 72, 19, 22, 261],⟨areaIndex (2,5,8),true,(249573/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[41, 265, 21, 282, 20, 6, 198],⟨areaIndex (0,7,8),true,(101609/500000)⟩⟩, .regular ⟨.polynomial 92,[55, 266, 280, 0, 3, 271, 263],⟨areaIndex (3,7,8),true,(119511/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[39, 267, 16, 284, 298, 8, 200],⟨areaIndex (1,7,8),true,(211411/1000000)⟩⟩, .regular ⟨.polynomial 32,[310, 268, 306, 46, 11, 66, 71],⟨areaIndex (2,3,7),true,(4311/31250)⟩⟩,
   .regular ⟨.polynomial 94,[57, 269, 104, 67, 9, 26, 50],⟨areaIndex (3,4,7),true,(230423/1000000)⟩⟩, .regular ⟨.polynomial 96,[23, 267, 49],⟨areaIndex (0,2,4),false,(666399/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 309, 1],⟨areaIndex (0,4,7),false,(241301/500000)⟩⟩, .regular ⟨.polynomial 35,[310, 10, 285],⟨areaIndex (0,3,5),true,(408727/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 7, 278],⟨areaIndex (0,4,7),true,(416343/1000000)⟩⟩, .regular ⟨.polynomial 123,[0, 16, 18],⟨areaIndex (0,4,9),true,(202779/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(202779/250000)⟩, ⟨areaIndex (0,4,7),true,(416343/1000000)⟩, ⟨areaIndex (0,3,5),true,(408727/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(241301/500000)⟩, ⟨areaIndex (0,2,4),false,(666399/1000000)⟩, ⟨areaIndex (3,4,7),true,(230423/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4311/31250)⟩, ⟨areaIndex (1,7,8),true,(211411/1000000)⟩, ⟨areaIndex (3,7,8),true,(119511/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101609/500000)⟩, ⟨areaIndex (2,5,8),true,(249573/1000000)⟩, ⟨areaIndex (1,3,9),true,(185457/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[14, 272, 32],⟨areaIndex (0,8,9),false,(109921/200000)⟩⟩, .regular ⟨.polynomial 100,[10, 0, 276],⟨areaIndex (0,7,9),false,(253387/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[303, 9, 282],⟨areaIndex (1,4,7),true,(397411/1000000)⟩⟩, .regular ⟨.polynomial 103,[0, 24, 22],⟨areaIndex (1,4,9),true,(12779/15625)⟩⟩,
   .regular ⟨.polynomial 41,[305, 272, 36],⟨areaIndex (1,8,9),false,(296297/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 26, 280],⟨areaIndex (1,8,9),true,(13023/25000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 1, 281],⟨areaIndex (1,7,9),false,(288183/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 302, 12],⟨areaIndex (2,3,4),true,(3691/8000)⟩⟩,
   .regular ⟨.polynomial 44,[302, 18, 41],⟨areaIndex (2,4,5),true,(460143/1000000)⟩⟩, .regular ⟨.polynomial 46,[301, 29, 284],⟨areaIndex (2,8,9),true,(165523/500000)⟩⟩,
   .regular ⟨.polynomial 51,[55],⟨areaIndex (1,3,4),false,(208273/250000)⟩⟩, .regular ⟨.polynomial 52,[2],⟨areaIndex (2,4,9),false,(539857/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(539857/1000000)⟩, ⟨areaIndex (1,3,4),false,(208273/250000)⟩, ⟨areaIndex (2,8,9),true,(165523/500000)⟩,
   ⟨areaIndex (2,4,5),true,(460143/1000000)⟩, ⟨areaIndex (2,3,4),true,(3691/8000)⟩, ⟨areaIndex (1,7,9),false,(288183/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(13023/25000)⟩, ⟨areaIndex (1,8,9),false,(296297/500000)⟩, ⟨areaIndex (1,4,9),true,(12779/15625)⟩,
   ⟨areaIndex (1,4,7),true,(397411/1000000)⟩, ⟨areaIndex (0,7,9),false,(253387/1000000)⟩, ⟨areaIndex (0,8,9),false,(109921/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 56 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 11] ⟨areaIndex (0,2,9),true,(19149/125000)⟩, .regular ⟨.polynomial 58,[5],⟨areaIndex (2,4,5),false,(4309/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[18, 308, 28, 58, 331, 53],⟨areaIndex (0,3,8),false,(499303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[54, 20, 16, 328, 27, 15],⟨areaIndex (0,7,9),true,(25497/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[55, 21, 17, 329, 61, 5],⟨areaIndex (1,4,7),false,(225547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[56, 22, 18, 330, 63, 28, 13],⟨areaIndex (1,7,9),true,(58141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[3, 26, 27, 331, 5, 314, 8],⟨areaIndex (2,7,9),true,(30349/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[22, 299, 28, 33, 64, 2],⟨areaIndex (1,4,8),false,(35513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[23, 300, 29, 34, 84, 25],⟨areaIndex (3,4,8),true,(194427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[20, 296, 5, 30, 66, 1, 289],⟨areaIndex (1,4,7),false,(6802/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[21, 297, 6, 31, 86, 1, 311],⟨areaIndex (3,4,7),true,(58817/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[22, 298, 7, 32, 23, 55],⟨areaIndex (4,7,9),true,(214531/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(214531/1000000)⟩, ⟨areaIndex (3,4,7),true,(58817/250000)⟩, ⟨areaIndex (1,4,7),false,(6802/15625)⟩,
   ⟨areaIndex (3,4,8),true,(194427/1000000)⟩, ⟨areaIndex (1,4,8),false,(35513/250000)⟩, ⟨areaIndex (2,7,9),true,(30349/200000)⟩,
   ⟨areaIndex (1,7,9),true,(58141/250000)⟩, ⟨areaIndex (1,4,7),false,(225547/500000)⟩, ⟨areaIndex (0,7,9),true,(25497/125000)⟩,
   ⟨areaIndex (0,3,8),false,(499303/1000000)⟩, ⟨areaIndex (2,4,5),false,(4309/8000)⟩, ⟨areaIndex (0,2,9),true,(19149/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[13, 1, 21, 39, 343, 26, 336],⟨areaIndex (0,5,7),true,(243611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 305, 32, 326, 71, 297, 23],⟨areaIndex (0,8,9),false,(13309/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[4, 306, 33, 327, 294, 19],⟨areaIndex (1,8,9),false,(57349/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 307, 34, 328, 23, 3],⟨areaIndex (4,8,9),true,(4411/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, false⟩,[296, 4, 10, 25, 70, 309],⟨areaIndex (4,5,7),true,(359389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[297, 1, 23, 330, 71, 310],⟨areaIndex (4,5,8),true,(62229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[3, 305, 12, 37, 26, 2],⟨areaIndex (4,7,9),true,(44413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 1, 41, 325, 19, 239],⟨areaIndex (2,8,9),false,(374737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,9, true⟩,[0, 307, 13, 324, 19, 6],⟨areaIndex (0,7,9),false,(115053/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(115053/500000)⟩, ⟨areaIndex (2,8,9),false,(374737/1000000)⟩, ⟨areaIndex (4,7,9),true,(44413/200000)⟩,
   ⟨areaIndex (4,5,8),true,(62229/500000)⟩, ⟨areaIndex (4,5,7),true,(359389/1000000)⟩, ⟨areaIndex (4,8,9),true,(4411/20000)⟩,
   ⟨areaIndex (1,8,9),false,(57349/100000)⟩, ⟨areaIndex (0,8,9),false,(13309/25000)⟩, ⟨areaIndex (0,5,7),true,(243611/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def zeroTest : BaryTest := ⟨(4,5,9), 7,0,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (4,5,9),false,(712789555873/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(44413/200000)⟩,
   ⟨areaIndex (4,5,7),true,(359389/1000000)⟩, ⟨areaIndex (0,4,7),true,(416343/1000000)⟩, ⟨areaIndex (0,5,7),true,(243611/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(115053/500000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : zeroInputs.all (state24.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-649284530643731/356394777936500000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmmStage0
