module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(38561/62500)), ((21139/200000),(562119/1000000)), ((28597/50000),(881577/1000000)), ((238133/500000),(907/1000)), ((28597/50000),(881577/1000000)), ((502887/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((72067/200000),(788577/1000000)), ((258329/1000000),(752683/1000000)), ((113867/1000000),(538171/1000000)), ((84759/250000),(418073/500000)), ((146209/200000),(1)), ((119863/1000000),(546699/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(34489994803/62500000000)⟩, ⟨areaIndex (4,5,9),false,(52173634303/62500000000)⟩, ⟨areaIndex (3,5,9),false,(162429963/200000000)⟩,
   ⟨areaIndex (2,5,9),false,(37036951303/50000000000)⟩, ⟨areaIndex (2,5,7),false,(32356325751/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(47340479/50000000)⟩, ⟨areaIndex (1,5,7),false,(152487365937/200000000000)⟩, ⟨areaIndex (1,4,9),false,(167683895113/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(67224835883/100000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(109081810981/125000000000)⟩, ⟨areaIndex (0,1,4),false,(23725528719/31250000000)⟩, ⟨areaIndex (0,1,3),false,(97500500107/125000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(152327959059/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(68032709863/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(15918189019/125000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(28597/50000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (34489994803/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (52173634303/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (162429963/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (37036951303/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (32356325751/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (47340479/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (152487365937/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (167683895113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (67224835883/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109081810981/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (23725528719/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (97500500107/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (152327959059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (68032709863/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15918189019/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (28597/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 2 1 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 4 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 4 5 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 7 3 4 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 1 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 3 5 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 3 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 8 4 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 1 3 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 0 2 4 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 0 3 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 1 2 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 3 4 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 1 2 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 0 2 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (5,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,5,7) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,5,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,9) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 2 4 5 7 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 3 5 2 4 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 4 9 3 5 7 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 9 0 3 4 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 5 9 0 3 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 9 2 3 4 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 7 9 0 2 4 5

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,5,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,3,5,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (3,5,8,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (2,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 21],⟨areaIndex (3,8,9),false,(12523/20000)⟩⟩, .regular ⟨.polynomial 1,[70, 60, 68, 65, 20],⟨areaIndex (0,2,5),true,(20847/200000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 43, 0, 56, 19],⟨areaIndex (1,2,5),true,(531/5000)⟩⟩, .regular ⟨.polynomial 3,[0, 45, 56, 46, 6],⟨areaIndex (1,2,3),true,(20093/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 46, 57, 47, 18],⟨areaIndex (2,5,9),true,(107231/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 34, 56, 47, 11],⟨areaIndex (1,3,9),true,(141807/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 33, 35, 34, 5],⟨areaIndex (3,5,7),true,(11689/100000)⟩⟩, .regular ⟨.polynomial 6,[71, 33, 66, 46, 12],⟨areaIndex (0,4,9),true,(239839/500000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 49, 67, 5, 17],⟨areaIndex (0,2,5),true,(106821/1000000)⟩⟩, .regular ⟨.polynomial 8,[76, 35, 68, 55, 18],⟨areaIndex (0,5,9),true,(6071/50000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 39, 61, 5, 16],⟨areaIndex (1,5,9),true,(78221/500000)⟩⟩, .regular ⟨.polynomial 10,[62, 34, 58, 4, 18],⟨areaIndex (3,5,8),true,(9891/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(9891/100000)⟩, ⟨areaIndex (1,5,9),true,(78221/500000)⟩, ⟨areaIndex (0,5,9),true,(6071/50000)⟩,
   ⟨areaIndex (0,2,5),true,(106821/1000000)⟩, ⟨areaIndex (0,4,9),true,(239839/500000)⟩, ⟨areaIndex (3,5,7),true,(11689/100000)⟩,
   ⟨areaIndex (1,3,9),true,(141807/1000000)⟩, ⟨areaIndex (2,5,9),true,(107231/1000000)⟩, ⟨areaIndex (1,2,3),true,(20093/200000)⟩,
   ⟨areaIndex (1,2,5),true,(531/5000)⟩, ⟨areaIndex (0,2,5),true,(20847/200000)⟩, ⟨areaIndex (3,8,9),false,(12523/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 33, 1, 0, 14],⟨areaIndex (1,5,8),true,(98523/1000000)⟩⟩, .regular ⟨.polynomial 12,[56, 36, 50, 6, 17],⟨areaIndex (3,5,8),true,(58267/500000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 35, 9, 0, 16],⟨areaIndex (2,5,8),true,(11857/125000)⟩⟩, .regular ⟨.polynomial 14,[49, 37, 8, 41, 17],⟨areaIndex (4,5,7),true,(131833/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 37, 45, 39, 16],⟨areaIndex (3,5,8),true,(8541/62500)⟩⟩, .regular ⟨.polynomial 16,[1, 38, 43, 40, 17],⟨areaIndex (4,5,8),true,(5567/40000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 40, 8, 43, 19],⟨areaIndex (0,7,9),true,(34769/200000)⟩⟩, .regular ⟨.polynomial 18,[72, 48, 8, 61, 29],⟨areaIndex (2,5,9),true,(56177/500000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 83, 49, 89, 14, 11, 38],⟨areaIndex (1,5,9),true,(165279/1000000)⟩⟩, .regular ⟨.polynomial 20,[59, 78, 44, 85, 6, 79, 36],⟨areaIndex (2,7,8),true,(56681/500000)⟩⟩,
   .regular ⟨.polynomial 21,[45, 14, 43, 80, 44, 79, 37],⟨areaIndex (7,8,9),true,(102081/1000000)⟩⟩, .regular ⟨.polynomial 22,[57, 4, 49, 83, 54, 79, 25],⟨areaIndex (0,4,7),true,(65663/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(65663/500000)⟩, ⟨areaIndex (7,8,9),true,(102081/1000000)⟩, ⟨areaIndex (2,7,8),true,(56681/500000)⟩,
   ⟨areaIndex (1,5,9),true,(165279/1000000)⟩, ⟨areaIndex (2,5,9),true,(56177/500000)⟩, ⟨areaIndex (0,7,9),true,(34769/200000)⟩,
   ⟨areaIndex (4,5,8),true,(5567/40000)⟩, ⟨areaIndex (3,5,8),true,(8541/62500)⟩, ⟨areaIndex (4,5,7),true,(131833/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11857/125000)⟩, ⟨areaIndex (3,5,8),true,(58267/500000)⟩, ⟨areaIndex (1,5,8),true,(98523/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76, 79, 58, 90, 75, 81, 33],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 24,[86, 65, 81, 69, 85, 66, 42],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 65, 48, 90, 16, 66, 31],⟨areaIndex (0,7,9),true,(13953/62500)⟩⟩, .regular ⟨.polynomial 26,[1, 66, 49, 71, 56, 67, 32],⟨areaIndex (3,7,9),true,(3921/31250)⟩⟩,
   .regular ⟨.polynomial 27,[50, 60, 53, 11, 54, 56, 27],⟨areaIndex (4,5,7),true,(164813/1000000)⟩⟩, .regular ⟨.polynomial 28,[58, 69, 9, 62, 71, 0, 35],⟨areaIndex (4,7,9),true,(2981/31250)⟩⟩,
   .regular ⟨.polynomial 29,[98, 52, 80, 20, 90, 9, 32],⟨areaIndex (0,1,7),true,(5147/40000)⟩⟩, .regular ⟨.polynomial 30,[95, 53, 71, 21, 7, 11, 32],⟨areaIndex (0,2,7),true,(55589/250000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 54, 65, 22, 92, 58, 34],⟨areaIndex (0,4,7),true,(137121/1000000)⟩⟩, .regular ⟨.polynomial 32,[87, 55, 73, 12, 81, 13, 34],⟨areaIndex (1,2,7),true,(124177/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 11, 60, 62, 65, 57, 36],⟨areaIndex (4,7,8),true,(101809/1000000)⟩⟩, .regular ⟨.polynomial 34,[89, 57, 84, 71, 32, 5, 40],⟨areaIndex (1,7,9),true,(135673/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(135673/1000000)⟩, ⟨areaIndex (4,7,8),true,(101809/1000000)⟩, ⟨areaIndex (1,2,7),true,(124177/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(137121/1000000)⟩, ⟨areaIndex (0,2,7),true,(55589/250000)⟩, ⟨areaIndex (0,1,7),true,(5147/40000)⟩,
   ⟨areaIndex (4,7,9),true,(2981/31250)⟩, ⟨areaIndex (4,5,7),true,(164813/1000000)⟩, ⟨areaIndex (3,7,9),true,(3921/31250)⟩,
   ⟨areaIndex (0,7,9),true,(13953/62500)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[100, 57, 95, 71, 27, 60, 41],⟨areaIndex (0,8,9),true,(61787/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 97, 87],⟨areaIndex (0,1,3),true,(12587/40000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 11, 10],⟨areaIndex (0,3,9),true,(11043/25000)⟩⟩, .regular ⟨.polynomial 38,[96, 94, 21],⟨areaIndex (0,4,5),true,(13007/40000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 88, 80],⟨areaIndex (1,2,4),true,(310177/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 86, 64],⟨areaIndex (1,5,7),true,(284523/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 20, 65],⟨areaIndex (2,5,7),true,(150609/500000)⟩⟩, .regular ⟨.polynomial 42,[71, 15, 20],⟨areaIndex (3,8,9),true,(320553/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 14, 21],⟨areaIndex (4,8,9),true,(149641/500000)⟩⟩, .regular ⟨.polynomial 44,[68, 66, 22],⟨areaIndex (5,7,9),true,(288081/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[72],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[73],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(288081/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(149641/500000)⟩, ⟨areaIndex (3,8,9),true,(320553/1000000)⟩, ⟨areaIndex (2,5,7),true,(150609/500000)⟩,
   ⟨areaIndex (1,5,7),true,(284523/1000000)⟩, ⟨areaIndex (1,2,4),true,(310177/1000000)⟩, ⟨areaIndex (0,4,5),true,(13007/40000)⟩,
   ⟨areaIndex (0,3,9),true,(11043/25000)⟩, ⟨areaIndex (0,1,3),true,(12587/40000)⟩, ⟨areaIndex (0,8,9),true,(61787/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[79],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 47,[83],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[79],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 48 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 63] ⟨areaIndex (1,2,3),true,(106349/1000000)⟩,
   .regular ⟨.polynomial 49,[0],⟨areaIndex (1,2,5),true,(106349/1000000)⟩⟩, .regular ⟨.polynomial 50,[13],⟨areaIndex (0,2,5),true,(13007/40000)⟩⟩,
   .regular ⟨.polynomial 51,[88],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[75, 105, 115, 24, 122, 66],⟨areaIndex (1,5,7),false,(371483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[73, 96, 23, 24, 17, 98, 87],⟨areaIndex (3,7,9),true,(129787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[73, 0, 30, 117, 17, 91, 83],⟨areaIndex (4,5,7),true,(20229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[74, 1, 31, 118, 115, 90, 13],⟨areaIndex (4,7,8),true,(29343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 41, 114, 116, 28, 107, 17],⟨areaIndex (1,7,8),true,(61177/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(61177/500000)⟩, ⟨areaIndex (4,7,8),true,(29343/250000)⟩, ⟨areaIndex (4,5,7),true,(20229/100000)⟩,
   ⟨areaIndex (3,7,9),true,(129787/1000000)⟩, ⟨areaIndex (1,5,7),false,(371483/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(13007/40000)⟩, ⟨areaIndex (1,2,5),true,(106349/1000000)⟩, ⟨areaIndex (1,2,3),true,(106349/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[75, 42, 115, 117, 120, 93, 34],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[72, 35, 19, 111, 114, 103, 41],⟨areaIndex (2,7,9),true,(94817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[70, 32, 26, 110, 128, 119, 25],⟨areaIndex (0,7,8),true,(96391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 86, 3, 50, 115, 97, 96],⟨areaIndex (3,4,8),true,(58141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[69, 6, 21, 104, 69],⟨areaIndex (2,5,7),false,(586287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[70, 7, 22, 105, 107, 96, 94],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 89, 44, 51, 12, 122],⟨areaIndex (0,5,8),true,(1209/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 90, 45, 52, 108, 9],⟨areaIndex (4,5,8),true,(71407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[18, 22, 2, 42, 30, 135, 133],⟨areaIndex (0,1,7),true,(174129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[19, 23, 3, 43, 18, 21],⟨areaIndex (3,4,7),false,(59007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[20, 24, 4, 44, 20],⟨areaIndex (3,5,7),false,(68531/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[21, 92, 27, 54, 33, 138, 136],⟨areaIndex (0,1,8),true,(11919/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(11919/100000)⟩, ⟨areaIndex (3,5,7),false,(68531/200000)⟩, ⟨areaIndex (3,4,7),false,(59007/500000)⟩,
   ⟨areaIndex (0,1,7),true,(174129/1000000)⟩, ⟨areaIndex (4,5,8),true,(71407/500000)⟩, ⟨areaIndex (0,5,8),true,(1209/12500)⟩,
   ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (2,5,7),false,(586287/1000000)⟩, ⟨areaIndex (3,4,8),true,(58141/500000)⟩,
   ⟨areaIndex (0,7,8),true,(96391/1000000)⟩, ⟨areaIndex (2,7,9),true,(94817/1000000)⟩, ⟨areaIndex (3,7,8),true,(12331/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[22, 93, 28, 55, 22],⟨areaIndex (3,8,9),false,(557481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 50, 7, 12, 56, 102],⟨areaIndex (3,5,7),true,(20143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[1, 51, 8, 13, 108, 6, 100],⟨areaIndex (4,5,7),true,(53331/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[26, 29, 45, 0, 34, 22, 128],⟨areaIndex (1,2,7),true,(174101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[27, 30, 46, 1, 27],⟨areaIndex (5,7,9),false,(478421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 98, 32, 9, 141, 23, 140],⟨areaIndex (0,2,8),true,(237863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 99, 33, 10, 119, 58],⟨areaIndex (2,5,8),true,(5119/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[2, 56, 100, 102, 5, 108],⟨areaIndex (3,5,8),true,(16623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[3, 57, 101, 103, 5, 106],⟨areaIndex (4,5,8),true,(88187/500000)⟩⟩, .regular ⟨.polynomial 52,[20, 104],⟨areaIndex (1,3,5),true,(349249/500000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 105],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 54,[24, 106],⟨areaIndex (2,4,5),true,(358611/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(358611/500000)⟩, ⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,3,5),true,(349249/500000)⟩,
   ⟨areaIndex (4,5,8),true,(88187/500000)⟩, ⟨areaIndex (3,5,8),true,(16623/100000)⟩, ⟨areaIndex (2,5,8),true,(5119/50000)⟩,
   ⟨areaIndex (0,2,8),true,(237863/1000000)⟩, ⟨areaIndex (5,7,9),false,(478421/1000000)⟩, ⟨areaIndex (1,2,7),true,(174101/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(53331/250000)⟩, ⟨areaIndex (3,5,7),true,(20143/125000)⟩, ⟨areaIndex (3,8,9),false,(557481/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[23, 107],⟨areaIndex (3,5,9),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 56,[26, 108],⟨areaIndex (4,5,9),true,(358611/500000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 146, 136],⟨areaIndex (0,1,3),true,(360129/1000000)⟩⟩, .regular ⟨.polynomial 58,[62, 20, 7],⟨areaIndex (0,3,5),true,(75081/200000)⟩⟩,
   .regular ⟨.polynomial 59,[145, 21, 7],⟨areaIndex (0,4,5),true,(183047/500000)⟩⟩, .regular ⟨.polynomial 60,[22, 26, 112],⟨areaIndex (0,5,7),true,(286111/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 138, 130],⟨areaIndex (1,2,4),true,(360101/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 69, 114],⟨areaIndex (2,5,7),true,(154371/500000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 18, 26],⟨areaIndex (5,7,9),false,(58699/125000)⟩⟩, .regular ⟨.polynomial 0,[43, 13, 114],⟨areaIndex (3,8,9),false,(527907/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 13, 115],⟨areaIndex (4,8,9),false,(517763/1000000)⟩⟩, .regular ⟨.polynomial 2,[164, 11, 41, 4, 112],⟨areaIndex (1,2,5),true,(208487/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(208487/1000000)⟩, ⟨areaIndex (4,8,9),false,(517763/1000000)⟩, ⟨areaIndex (3,8,9),false,(527907/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(58699/125000)⟩, ⟨areaIndex (2,5,7),true,(154371/500000)⟩, ⟨areaIndex (1,2,4),true,(360101/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(286111/1000000)⟩, ⟨areaIndex (0,4,5),true,(183047/500000)⟩, ⟨areaIndex (0,3,5),true,(75081/200000)⟩,
   ⟨areaIndex (0,1,3),true,(360129/1000000)⟩, ⟨areaIndex (4,5,9),true,(358611/500000)⟩, ⟨areaIndex (3,5,9),true,(349249/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[0, 138, 149, 13, 49],⟨areaIndex (1,2,3),true,(68913/250000)⟩⟩, .regular ⟨.polynomial 3,[1, 139, 150, 14, 111],⟨areaIndex (2,5,9),true,(121541/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 132, 10, 150, 109],⟨areaIndex (0,3,4),true,(69801/500000)⟩⟩, .regular ⟨.polynomial 5,[19, 33, 14, 38, 5],⟨areaIndex (3,5,7),true,(89887/500000)⟩⟩,
   .regular ⟨.polynomial 66,[140, 14, 139, 25, 105],⟨areaIndex (4,7,9),true,(19633/200000)⟩⟩, .regular ⟨.polynomial 67,[47, 15, 12, 3, 106],⟨areaIndex (0,5,9),true,(19689/62500)⟩⟩,
   .regular ⟨.polynomial 68,[12, 123, 0, 125, 9],⟨areaIndex (0,5,8),true,(119051/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 18, 21, 5, 48],⟨areaIndex (1,5,9),true,(3177/12500)⟩⟩,
   .regular ⟨.polynomial 11,[22, 125, 0, 24, 54],⟨areaIndex (1,5,8),true,(136201/1000000)⟩⟩, .regular ⟨.polynomial 69,[21, 126, 7, 24, 56],⟨areaIndex (2,5,8),true,(111973/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 127, 21, 129, 13],⟨areaIndex (3,5,8),true,(10871/62500)⟩⟩, .regular ⟨.polynomial 16,[32, 128, 21, 130, 14],⟨areaIndex (4,5,8),true,(184289/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(184289/1000000)⟩, ⟨areaIndex (3,5,8),true,(10871/62500)⟩, ⟨areaIndex (2,5,8),true,(111973/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(136201/1000000)⟩, ⟨areaIndex (1,5,9),true,(3177/12500)⟩, ⟨areaIndex (0,5,8),true,(119051/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(19689/62500)⟩, ⟨areaIndex (4,7,9),true,(19633/200000)⟩, ⟨areaIndex (3,5,7),true,(89887/500000)⟩,
   ⟨areaIndex (0,3,4),true,(69801/500000)⟩, ⟨areaIndex (2,5,9),true,(121541/1000000)⟩, ⟨areaIndex (1,2,3),true,(68913/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[158, 49, 156, 47, 38],⟨areaIndex (1,7,8),true,(21279/125000)⟩⟩, .regular ⟨.polynomial 71,[48, 63, 43, 132, 38],⟨areaIndex (7,8,9),true,(25077/200000)⟩⟩,
   .regular ⟨.polynomial 18,[163, 25, 6, 152, 120],⟨areaIndex (2,5,9),true,(62929/500000)⟩⟩, .regular ⟨.polynomial 72,[153, 25, 0, 142, 61],⟨areaIndex (2,4,9),true,(99609/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 169, 135, 176, 6, 79, 127],⟨areaIndex (2,7,8),true,(62673/500000)⟩⟩, .regular ⟨.polynomial 73,[38, 166, 67, 22, 12, 17, 64],⟨areaIndex (1,2,7),true,(45749/250000)⟩⟩,
   .regular ⟨.polynomial 74,[154, 29, 52, 148, 2, 14, 59],⟨areaIndex (4,7,9),true,(50543/500000)⟩⟩, .regular ⟨.polynomial 27,[69, 51, 0, 8, 29, 54, 21],⟨areaIndex (4,5,7),true,(115393/500000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 156, 5, 149, 158, 0, 61],⟨areaIndex (4,7,9),true,(108189/1000000)⟩⟩, .regular ⟨.polynomial 75,[140, 148, 56, 31, 10, 0, 22],⟨areaIndex (3,5,7),true,(189699/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[19, 139, 54, 16, 175, 33, 69],⟨areaIndex (0,3,8),true,(145559/1000000)⟩⟩, .regular ⟨.polynomial 77,[179, 140, 58, 17, 0, 73, 69],⟨areaIndex (0,7,8),true,(5187/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5187/50000)⟩, ⟨areaIndex (0,3,8),true,(145559/1000000)⟩, ⟨areaIndex (3,5,7),true,(189699/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(108189/1000000)⟩, ⟨areaIndex (4,5,7),true,(115393/500000)⟩, ⟨areaIndex (4,7,9),true,(50543/500000)⟩,
   ⟨areaIndex (1,2,7),true,(45749/250000)⟩, ⟨areaIndex (2,7,8),true,(62673/500000)⟩, ⟨areaIndex (2,4,9),true,(99609/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(62929/500000)⟩, ⟨areaIndex (7,8,9),true,(25077/200000)⟩, ⟨areaIndex (1,7,8),true,(21279/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 78,[164, 74, 153, 9, 160, 35, 71],⟨areaIndex (2,3,7),true,(70369/500000)⟩⟩, .regular ⟨.polynomial 79,[185, 75, 32, 59, 67, 4, 126],⟨areaIndex (0,7,9),true,(266179/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[179, 19, 14],⟨areaIndex (0,4,5),true,(19817/50000)⟩⟩, .regular ⟨.polynomial 80,[20, 3, 146],⟨areaIndex (0,5,7),true,(315791/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[135, 174, 6],⟨areaIndex (1,5,7),false,(44217/62500)⟩⟩, .regular ⟨.polynomial 41,[19, 12, 148],⟨areaIndex (2,5,7),true,(330319/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[19, 76, 147],⟨areaIndex (3,8,9),false,(520201/1000000)⟩⟩, .regular ⟨.polynomial 42,[66, 61, 17],⟨areaIndex (3,8,9),true,(190217/500000)⟩⟩,
   .regular ⟨.polynomial 43,[69, 11, 18],⟨areaIndex (4,8,9),true,(175473/500000)⟩⟩, .regular ⟨.polynomial 44,[152, 150, 19],⟨areaIndex (5,7,9),true,(62277/200000)⟩⟩,
   .regular ⟨.polynomial 49,[33],⟨areaIndex (1,2,5),true,(68913/250000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (0,2,5),true,(19817/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(19817/50000)⟩, ⟨areaIndex (1,2,5),true,(68913/250000)⟩, ⟨areaIndex (5,7,9),true,(62277/200000)⟩,
   ⟨areaIndex (4,8,9),true,(175473/500000)⟩, ⟨areaIndex (3,8,9),true,(190217/500000)⟩, ⟨areaIndex (3,8,9),false,(520201/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(330319/1000000)⟩, ⟨areaIndex (1,5,7),false,(44217/62500)⟩, ⟨areaIndex (0,5,7),true,(315791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(19817/50000)⟩, ⟨areaIndex (0,7,9),true,(266179/1000000)⟩, ⟨areaIndex (2,3,7),true,(70369/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[148, 66, 10, 192, 189, 68, 3],⟨areaIndex (4,7,8),true,(131349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[148, 25, 30, 190, 193, 166, 15],⟨areaIndex (3,7,8),true,(10459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[147, 174, 182, 20, 62, 56, 191],⟨areaIndex (0,7,8),true,(113503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 158, 26, 30, 187, 169, 168],⟨areaIndex (3,4,8),true,(2349/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[141, 20, 10, 176, 178, 167, 51],⟨areaIndex (3,7,9),true,(251/1600)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[87, 7, 0, 19, 87],⟨areaIndex (3,5,7),false,(318877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[88, 159, 10, 31, 88],⟨areaIndex (3,5,8),false,(313703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 29, 2, 5, 32, 54],⟨areaIndex (3,5,7),true,(192891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[13, 30, 3, 6, 174, 32, 54],⟨areaIndex (4,5,7),true,(246033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[92, 11, 24, 0, 92],⟨areaIndex (5,7,9),false,(86583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[0, 32, 163, 165, 18, 40],⟨areaIndex (0,5,8),true,(135513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 33, 164, 166, 3, 58],⟨areaIndex (3,5,8),true,(19149/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(19149/100000)⟩, ⟨areaIndex (0,5,8),true,(135513/1000000)⟩, ⟨areaIndex (5,7,9),false,(86583/200000)⟩,
   ⟨areaIndex (4,5,7),true,(246033/1000000)⟩, ⟨areaIndex (3,5,7),true,(192891/1000000)⟩, ⟨areaIndex (3,5,8),false,(313703/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(318877/1000000)⟩, ⟨areaIndex (3,7,9),true,(251/1600)⟩, ⟨areaIndex (3,4,8),true,(2349/20000)⟩,
   ⟨areaIndex (0,7,8),true,(113503/1000000)⟩, ⟨areaIndex (3,7,8),true,(10459/100000)⟩, ⟨areaIndex (4,7,8),true,(131349/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[2, 34, 165, 167, 3, 58],⟨areaIndex (4,5,8),true,(206929/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 168],⟨areaIndex (1,3,5),true,(17611/25000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 169],⟨areaIndex (2,3,5),true,(17611/25000)⟩⟩, .regular ⟨.polynomial 54,[14, 170],⟨areaIndex (2,4,5),true,(731199/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 171],⟨areaIndex (3,5,9),true,(17611/25000)⟩⟩, .regular ⟨.polynomial 56,[16, 172],⟨areaIndex (4,5,9),true,(731199/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[207, 7, 5],⟨areaIndex (0,4,5),true,(217721/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 16, 174],⟨areaIndex (0,5,7),true,(5344/15625)⟩⟩,
   .regular ⟨.polynomial 83,[31, 39, 18],⟨areaIndex (2,3,8),true,(185337/500000)⟩⟩, .regular ⟨.polynomial 0,[103, 9, 174],⟨areaIndex (3,8,9),false,(502647/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[105, 9, 175],⟨areaIndex (4,8,9),false,(60901/125000)⟩⟩, .regular ⟨.polynomial 3,[24, 197, 208, 8, 169],⟨areaIndex (2,5,9),true,(131337/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(131337/1000000)⟩, ⟨areaIndex (4,8,9),false,(60901/125000)⟩, ⟨areaIndex (3,8,9),false,(502647/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(185337/500000)⟩, ⟨areaIndex (0,5,7),true,(5344/15625)⟩, ⟨areaIndex (0,4,5),true,(217721/500000)⟩,
   ⟨areaIndex (4,5,9),true,(731199/1000000)⟩, ⟨areaIndex (3,5,9),true,(17611/25000)⟩, ⟨areaIndex (2,4,5),true,(731199/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17611/25000)⟩, ⟨areaIndex (1,3,5),true,(17611/25000)⟩, ⟨areaIndex (4,5,8),true,(206929/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[12, 19, 7, 22, 2],⟨areaIndex (3,5,7),true,(103171/500000)⟩⟩, .regular ⟨.polynomial 67,[25, 7, 6, 1, 162],⟨areaIndex (0,5,9),true,(98401/250000)⟩⟩,
   .regular ⟨.polynomial 68,[6, 179, 0, 181, 16],⟨areaIndex (0,5,8),true,(158027/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 10, 13, 3, 104],⟨areaIndex (1,5,9),true,(4939/15625)⟩⟩,
   .regular ⟨.polynomial 69,[12, 181, 4, 15, 111],⟨areaIndex (2,5,8),true,(120917/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 182, 12, 184, 19],⟨areaIndex (3,5,8),true,(24457/125000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 183, 12, 185, 20],⟨areaIndex (4,5,8),true,(209931/1000000)⟩⟩, .regular ⟨.polynomial 71,[29, 33, 26, 186, 25],⟨areaIndex (7,8,9),true,(29577/200000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 187, 3, 30, 25],⟨areaIndex (2,7,8),true,(150203/1000000)⟩⟩, .regular ⟨.polynomial 18,[218, 16, 5, 207, 175],⟨areaIndex (2,5,9),true,(67413/500000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 30, 49, 4, 16, 32, 12],⟨areaIndex (4,5,7),true,(133509/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 207, 1, 200, 209, 0, 112],⟨areaIndex (4,7,9),true,(113433/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(113433/1000000)⟩, ⟨areaIndex (4,5,7),true,(133509/500000)⟩, ⟨areaIndex (2,5,9),true,(67413/500000)⟩,
   ⟨areaIndex (2,7,8),true,(150203/1000000)⟩, ⟨areaIndex (7,8,9),true,(29577/200000)⟩, ⟨areaIndex (4,5,8),true,(209931/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(24457/125000)⟩, ⟨areaIndex (2,5,8),true,(120917/1000000)⟩, ⟨areaIndex (1,5,9),true,(4939/15625)⟩,
   ⟨areaIndex (0,5,8),true,(158027/1000000)⟩, ⟨areaIndex (0,5,9),true,(98401/250000)⟩, ⟨areaIndex (3,5,7),true,(103171/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 75,[191, 199, 34, 18, 6, 0, 13],⟨areaIndex (3,5,7),true,(220273/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 4, 192],⟨areaIndex (2,5,7),true,(9103/25000)⟩⟩,
   .regular ⟨.polynomial 82,[8, 120, 191],⟨areaIndex (3,8,9),false,(498481/1000000)⟩⟩, .regular ⟨.polynomial 44,[194, 192, 7],⟨areaIndex (5,7,9),true,(66777/200000)⟩⟩,
   .regular ⟨.polynomial 46,[22],⟨areaIndex (3,4,9),false,(74469/500000)⟩⟩, .regular ⟨.polynomial 47,[24],⟨areaIndex (3,4,5),false,(175697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 11, 15, 231, 234, 207, 5],⟨areaIndex (3,7,8),true,(54127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[180, 8, 5, 215, 217, 206, 26],⟨areaIndex (3,7,9),true,(78751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[5, 12, 0, 1, 210, 13, 26],⟨areaIndex (4,5,7),true,(134271/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[128, 5, 9, 0, 3, 4],⟨areaIndex (3,4,7),false,(46021/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(46021/500000)⟩, ⟨areaIndex (4,5,7),true,(134271/500000)⟩, ⟨areaIndex (3,7,9),true,(78751/500000)⟩,
   ⟨areaIndex (3,7,8),true,(54127/500000)⟩, ⟨areaIndex (3,4,5),false,(175697/1000000)⟩, ⟨areaIndex (3,4,9),false,(74469/500000)⟩,
   ⟨areaIndex (5,7,9),true,(66777/200000)⟩, ⟨areaIndex (3,8,9),false,(498481/1000000)⟩, ⟨areaIndex (2,5,7),true,(9103/25000)⟩,
   ⟨areaIndex (3,5,7),true,(220273/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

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
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  exact false_of_endpoints (l := 211) (u := 0)
    (index := areaIndex (3,4,7)) (low := (93/1000))
    (high := (46021/500000)) hb15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmmStage0
