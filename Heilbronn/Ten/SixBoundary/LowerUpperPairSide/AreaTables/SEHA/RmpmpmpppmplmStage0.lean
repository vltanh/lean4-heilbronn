module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31337/250000),(96421/200000)), ((69959/500000),(123409/250000)), ((135501/250000),(881001/1000000)), ((455671/1000000),(907/1000)), ((28949/200000),(123409/250000)), ((615213/1000000),(1)), ((13291/125000),(677443/1000000)), ((31373/250000),(154751/200000)), ((42421/125000),(907/1000)), ((263229/1000000),(774489/1000000)), ((13291/125000),(100159/250000)), ((332043/1000000),(852991/1000000)), ((793459/1000000),(1)), ((125487/1000000),(142589/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) true, Bracket.fact (1,6,8) true,
   Bracket.fact (3,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (0,6,7) true, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78316672967/125000000000)⟩, ⟨areaIndex (4,5,6),false,(502415175197/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(800721313/1000000000)⟩,
   ⟨areaIndex (2,5,9),false,(47945702089/62500000000)⟩, ⟨areaIndex (2,4,5),false,(128537803251/200000000000)⟩, ⟨areaIndex (2,3,9),false,(89482456987/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (1,5,9),false,(117485633851/125000000000)⟩, ⟨areaIndex (1,4,9),false,(859476274251/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(123409/250000)⟩, ⟨areaIndex (1,3,8),false,(195803072681/250000000000)⟩, ⟨areaIndex (1,3,5),false,(493493813/500000000)⟩,
   ⟨areaIndex (1,2,9),false,(105670283887/250000000000)⟩, ⟨areaIndex (1,2,5),false,(741083/1000000)⟩, ⟨areaIndex (1,2,4),false,(741083/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(672162281/1000000000)⟩, ⟨areaIndex (0,5,9),false,(218663/250000)⟩, ⟨areaIndex (0,4,9),false,(174926376089/200000000000)⟩,
   ⟨areaIndex (0,4,5),false,(26984982167/62500000000)⟩, ⟨areaIndex (0,3,6),false,(128891028697/200000000000)⟩, ⟨areaIndex (0,3,5),false,(218663/250000)⟩,
   ⟨areaIndex (0,2,4),false,(41622278599/50000000000)⟩, ⟨areaIndex (0,2,3),false,(171287583979/200000000000)⟩, ⟨areaIndex (0,1,9),false,(131417217659/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(26984982167/62500000000)⟩, ⟨areaIndex (0,1,4),false,(123409/250000)⟩, ⟨areaIndex (0,1,3),false,(34592423411/50000000000)⟩,
   ⟨areaIndex (0,1,2),false,(71455963943/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(126591/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(15407576589/50000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78316672967/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (502415175197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (800721313/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47945702089/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (128537803251/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (89482456987/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (117485633851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (859476274251/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (195803072681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493493813/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (105670283887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (741083/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (741083/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (672162281/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218663/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (174926376089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (26984982167/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (128891028697/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218663/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (41622278599/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (171287583979/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (131417217659/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (26984982167/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (34592423411/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (71455963943/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (126591/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15407576589/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,3) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 2 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 2 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 5 6 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 8 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 5 0 1 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 6 1 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 1 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 7 2 3 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 2 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 1 3 5 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 1 2 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 6 7 0 1 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,3,6)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,4,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,5,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,6,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (5,6,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[(1,2,8),(0,1,2)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(0,2,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((20164/15625),[(0,4,7)]), ((-20164/15625),[(1,4,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .fan (0,1,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,1,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,4) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,7) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,8) 6

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,5,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,4,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,5,7) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,5,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (3,5,9) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,6,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (4,5,9) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (5,6,7) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 6 0 2 4 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 7 2 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 5 0 1 3 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 6 1 4 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 6 7 0 1 3 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,2,5,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,4,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,5,7,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,2,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (3,4,6) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (4,5,6) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 3 0 5 6 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,6,7)

def clause86 : Clause := [(relation86.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 77, 36],⟨areaIndex (0,7,9),false,(62829/125000)⟩⟩, .regular ⟨.polynomial 1,[16, 69, 63],⟨areaIndex (2,3,6),false,(486163/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 70, 56],⟨areaIndex (1,5,6),false,(555083/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 55, 42],⟨areaIndex (2,4,8),false,(45669/100000)⟩⟩,
   .regular ⟨.polynomial 4,[93, 79, 91, 87, 25],⟨areaIndex (0,1,9),true,(54351/500000)⟩⟩, .regular ⟨.polynomial 5,[75, 67, 73, 69, 20],⟨areaIndex (1,4,6),true,(54331/500000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 67, 86, 70, 32],⟨areaIndex (3,4,7),true,(109489/1000000)⟩⟩, .regular ⟨.polynomial 7,[88, 49, 87, 52, 26],⟨areaIndex (3,5,7),true,(140411/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 0, 69, 66, 19],⟨areaIndex (2,3,7),true,(26271/250000)⟩⟩, .regular ⟨.polynomial 9,[96, 64, 84, 79, 30],⟨areaIndex (1,4,9),true,(326107/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 70, 86, 74, 35],⟨areaIndex (3,4,8),true,(153453/1000000)⟩⟩, .regular ⟨.polynomial 11,[97, 69, 92, 80, 22],⟨areaIndex (0,2,5),true,(7213/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(7213/50000)⟩, ⟨areaIndex (3,4,8),true,(153453/1000000)⟩, ⟨areaIndex (1,4,9),true,(326107/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26271/250000)⟩, ⟨areaIndex (3,5,7),true,(140411/1000000)⟩, ⟨areaIndex (3,4,7),true,(109489/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(54331/500000)⟩, ⟨areaIndex (0,1,9),true,(54351/500000)⟩, ⟨areaIndex (2,4,8),false,(45669/100000)⟩,
   ⟨areaIndex (1,5,6),false,(555083/1000000)⟩, ⟨areaIndex (2,3,6),false,(486163/1000000)⟩, ⟨areaIndex (0,7,9),false,(62829/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 56, 75, 64, 18],⟨areaIndex (1,5,8),true,(23823/250000)⟩⟩, .regular ⟨.polynomial 13,[71, 43, 65, 56, 16],⟨areaIndex (3,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[82, 59, 76, 68, 12],⟨areaIndex (1,5,6),true,(37637/250000)⟩⟩, .regular ⟨.polynomial 14,[83, 60, 77, 69, 12],⟨areaIndex (2,3,6),true,(26371/200000)⟩⟩,
   .regular ⟨.polynomial 15,[93, 47, 90, 52, 15],⟨areaIndex (4,5,7),true,(25811/250000)⟩⟩, .regular ⟨.polynomial 16,[12, 72, 92, 82, 25],⟨areaIndex (0,2,9),true,(110381/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[88, 98, 74, 106, 85, 100, 40],⟨areaIndex (1,4,7),true,(80489/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 80, 72, 107, 93, 90, 30],⟨areaIndex (0,2,7),true,(171327/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 80, 52, 90, 72, 1, 29],⟨areaIndex (2,7,8),true,(135453/1000000)⟩⟩, .regular ⟨.polynomial 20,[73, 11, 51, 91, 72, 81, 30],⟨areaIndex (2,8,9),true,(166563/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 82, 54, 16, 55, 3, 31],⟨areaIndex (6,7,8),true,(51681/500000)⟩⟩, .regular ⟨.polynomial 22,[79, 107, 100, 89, 3, 83, 44],⟨areaIndex (1,7,8),true,(123039/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123039/1000000)⟩, ⟨areaIndex (6,7,8),true,(51681/500000)⟩, ⟨areaIndex (2,8,9),true,(166563/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(135453/1000000)⟩, ⟨areaIndex (0,2,7),true,(171327/1000000)⟩, ⟨areaIndex (1,4,7),true,(80489/500000)⟩,
   ⟨areaIndex (0,2,9),true,(110381/1000000)⟩, ⟨areaIndex (4,5,7),true,(25811/250000)⟩, ⟨areaIndex (2,3,6),true,(26371/200000)⟩,
   ⟨areaIndex (1,5,6),true,(37637/250000)⟩, ⟨areaIndex (3,5,8),true,(117957/1000000)⟩, ⟨areaIndex (1,5,8),true,(23823/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[111, 76, 84, 12, 100, 93, 28],⟨areaIndex (0,1,8),true,(5081/50000)⟩⟩, .regular ⟨.polynomial 24,[89, 74, 14, 93, 85, 9, 35],⟨areaIndex (2,4,6),true,(23501/250000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 73, 101, 93, 21, 82, 34],⟨areaIndex (0,2,7),true,(53447/200000)⟩⟩, .regular ⟨.polynomial 26,[72, 83, 81, 20, 11, 10, 33],⟨areaIndex (4,6,7),true,(46513/500000)⟩⟩,
   .regular ⟨.polynomial 27,[117, 65, 95, 104, 1, 88, 24],⟨areaIndex (0,1,7),true,(130173/1000000)⟩⟩, .regular ⟨.polynomial 28,[74, 89, 14, 18, 91, 68, 40],⟨areaIndex (4,6,8),true,(48781/500000)⟩⟩,
   .regular ⟨.polynomial 29,[100, 60, 90, 81, 96, 68, 37],⟨areaIndex (2,4,8),true,(8627/62500)⟩⟩, .regular ⟨.polynomial 30,[118, 60, 106, 90, 26, 3, 39],⟨areaIndex (0,6,7),true,(117049/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 112, 93],⟨areaIndex (0,1,3),true,(316173/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 109, 93],⟨areaIndex (0,1,4),true,(14381/50000)⟩⟩,
   .regular ⟨.polynomial 33,[113, 110, 23],⟨areaIndex (0,3,4),true,(339453/1000000)⟩⟩, .regular ⟨.polynomial 34,[114, 108, 21],⟨areaIndex (0,3,5),true,(303957/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(303957/1000000)⟩, ⟨areaIndex (0,3,4),true,(339453/1000000)⟩, ⟨areaIndex (0,1,4),true,(14381/50000)⟩,
   ⟨areaIndex (0,1,3),true,(316173/1000000)⟩, ⟨areaIndex (0,6,7),true,(117049/1000000)⟩, ⟨areaIndex (2,4,8),true,(8627/62500)⟩,
   ⟨areaIndex (4,6,8),true,(48781/500000)⟩, ⟨areaIndex (0,1,7),true,(130173/1000000)⟩, ⟨areaIndex (4,6,7),true,(46513/500000)⟩,
   ⟨areaIndex (0,2,7),true,(53447/200000)⟩, ⟨areaIndex (2,4,6),true,(23501/250000)⟩, ⟨areaIndex (0,1,8),true,(5081/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[104, 98, 20],⟨areaIndex (1,2,3),true,(63571/200000)⟩⟩, .regular ⟨.polynomial 36,[105, 31, 11],⟨areaIndex (1,2,4),true,(147833/500000)⟩⟩,
   .regular ⟨.polynomial 37,[106, 23, 92],⟨areaIndex (1,2,5),true,(84137/250000)⟩⟩, .regular ⟨.polynomial 38,[100, 15, 80],⟨areaIndex (1,3,8),true,(309039/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 16, 72],⟨areaIndex (1,5,7),true,(311331/1000000)⟩⟩, .regular ⟨.polynomial 40,[32, 97, 34],⟨areaIndex (2,3,4),true,(307573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 94, 81],⟨areaIndex (2,4,5),true,(5063/15625)⟩⟩, .regular ⟨.polynomial 42,[95, 22, 75],⟨areaIndex (2,5,7),true,(321453/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[96, 22, 74],⟨areaIndex (2,5,9),true,(352563/1000000)⟩⟩, .regular ⟨.polynomial 44,[84, 15, 78],⟨areaIndex (4,5,6),true,(141781/500000)⟩⟩,
   .regular ⟨.polynomial 45,[79, 78, 23],⟨areaIndex (5,6,7),true,(144681/500000)⟩⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [113, 74] ⟨areaIndex (0,2,8),true,(4539/25000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(4539/25000)⟩, ⟨areaIndex (5,6,7),true,(144681/500000)⟩, ⟨areaIndex (4,5,6),true,(141781/500000)⟩,
   ⟨areaIndex (2,5,9),true,(352563/1000000)⟩, ⟨areaIndex (2,5,7),true,(321453/1000000)⟩, ⟨areaIndex (2,4,5),true,(5063/15625)⟩,
   ⟨areaIndex (2,3,4),true,(307573/1000000)⟩, ⟨areaIndex (1,5,7),true,(311331/1000000)⟩, ⟨areaIndex (1,3,8),true,(309039/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84137/250000)⟩, ⟨areaIndex (1,2,4),true,(147833/500000)⟩, ⟨areaIndex (1,2,3),true,(63571/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [115, 60] ⟨areaIndex (1,7,9),true,(163723/1000000)⟩, .regular ⟨.polynomial 48,[95],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 49,[7],⟨areaIndex (2,3,4),false,(10562/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[77, 112, 131, 22, 140, 73],⟨areaIndex (0,2,7),false,(76711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[78, 113, 132, 23, 76, 72],⟨areaIndex (0,5,7),false,(139509/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[79, 114, 133, 24, 80, 68],⟨areaIndex (1,2,7),false,(269741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[80, 115, 134, 25, 140, 65],⟨areaIndex (1,5,7),false,(35457/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[81, 116, 135, 26, 43, 16, 5],⟨areaIndex (2,5,7),false,(598527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[82, 117, 136, 27, 21, 120],⟨areaIndex (3,4,7),true,(3553/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[82, 117, 133, 32, 84, 71],⟨areaIndex (1,2,8),false,(529157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[83, 118, 134, 33, 144, 67],⟨areaIndex (1,5,8),false,(58023/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[84, 119, 135, 34, 82, 67],⟨areaIndex (1,8,9),false,(126933/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(126933/200000)⟩, ⟨areaIndex (1,5,8),false,(58023/200000)⟩, ⟨areaIndex (1,2,8),false,(529157/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3553/31250)⟩, ⟨areaIndex (2,5,7),false,(598527/1000000)⟩, ⟨areaIndex (1,5,7),false,(35457/50000)⟩,
   ⟨areaIndex (1,2,7),false,(269741/500000)⟩, ⟨areaIndex (0,5,7),false,(139509/200000)⟩, ⟨areaIndex (0,2,7),false,(76711/125000)⟩,
   ⟨areaIndex (2,3,4),false,(10562/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(163723/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[85, 120, 136, 35, 25, 124],⟨areaIndex (3,4,8),true,(3187/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[80, 103, 29, 141, 25, 106],⟨areaIndex (3,5,7),true,(144013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,4,5, false⟩,[81, 104, 30, 142, 140, 108, 16],⟨areaIndex (4,5,7),true,(120499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[10, 95, 135, 136, 148, 48, 122],⟨areaIndex (1,6,8),true,(1573/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,1,4, true⟩,[79, 48, 126, 132, 26, 128],⟨areaIndex (1,4,6),true,(13871/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,3,5, true⟩,[80, 49, 127, 133, 76, 15],⟨areaIndex (3,5,6),false,(419681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[81, 50, 128, 134, 126, 35, 5],⟨areaIndex (4,6,8),true,(10841/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[80, 121, 52, 135, 48, 123, 4],⟨areaIndex (4,6,7),true,(104981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[14, 118, 127, 136, 13, 12],⟨areaIndex (5,6,7),false,(22713/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,1,5, false⟩,[11, 118, 5, 137, 82, 10],⟨areaIndex (1,5,6),false,(531579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[81, 8, 29, 131, 33, 128],⟨areaIndex (2,3,7),true,(111771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[80, 110, 58, 131, 34, 29, 129],⟨areaIndex (2,3,8),true,(47789/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(47789/125000)⟩, ⟨areaIndex (2,3,7),true,(111771/1000000)⟩, ⟨areaIndex (1,5,6),false,(531579/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(22713/40000)⟩, ⟨areaIndex (4,6,7),true,(104981/1000000)⟩, ⟨areaIndex (4,6,8),true,(10841/100000)⟩,
   ⟨areaIndex (3,5,6),false,(419681/500000)⟩, ⟨areaIndex (1,4,6),true,(13871/125000)⟩, ⟨areaIndex (1,6,8),true,(1573/15625)⟩,
   ⟨areaIndex (4,5,7),true,(120499/1000000)⟩, ⟨areaIndex (3,5,7),true,(144013/1000000)⟩, ⟨areaIndex (3,4,8),true,(3187/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[81, 111, 59, 132, 139, 128, 28],⟨areaIndex (2,7,8),true,(85541/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[82, 112, 60, 133, 138, 128, 28],⟨areaIndex (2,8,9),true,(88903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[83, 113, 61, 134, 133, 6, 27],⟨areaIndex (6,7,8),true,(132307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[24, 18, 131, 4, 141, 35, 135],⟨areaIndex (1,7,8),true,(154007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[26, 14, 32, 5, 165, 43, 162],⟨areaIndex (0,1,7),true,(34419/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[27, 63, 129, 5, 38, 140],⟨areaIndex (1,5,8),true,(7183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[28, 64, 130, 6, 28],⟨areaIndex (2,3,8),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 120, 6, 8, 36, 125, 118],⟨areaIndex (4,5,7),true,(30967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[83, 110, 6, 132, 30, 137],⟨areaIndex (2,3,8),false,(675813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[84, 111, 7, 133, 86, 83],⟨areaIndex (3,8,9),false,(64997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[16, 35, 124, 20, 139, 37, 130],⟨areaIndex (2,7,9),true,(121759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[1, 111, 123, 124, 67, 132, 131],⟨areaIndex (2,6,7),true,(98559/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(98559/1000000)⟩, ⟨areaIndex (2,7,9),true,(121759/1000000)⟩, ⟨areaIndex (3,8,9),false,(64997/100000)⟩,
   ⟨areaIndex (2,3,8),false,(675813/1000000)⟩, ⟨areaIndex (4,5,7),true,(30967/250000)⟩, ⟨areaIndex (2,3,8),false,(696043/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(7183/62500)⟩, ⟨areaIndex (0,1,7),true,(34419/200000)⟩, ⟨areaIndex (1,7,8),true,(154007/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(132307/1000000)⟩, ⟨areaIndex (2,8,9),true,(88903/500000)⟩, ⟨areaIndex (2,7,8),true,(85541/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[85, 117, 17, 123, 50, 170, 169],⟨areaIndex (0,1,8),true,(5161/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,9, false⟩,[86, 118, 18, 124, 140, 40, 133],⟨areaIndex (2,8,9),true,(183437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,5, false⟩,[86, 117, 122, 6, 104, 102],⟨areaIndex (0,5,7),false,(339541/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[18, 12, 119, 120, 132, 25],⟨areaIndex (3,5,8),true,(34313/250000)⟩⟩,
   .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (20164/15625)⟩ [165, 113] ⟨areaIndex (1,4,7),true,(172277/1000000)⟩, .regular ⟨.polynomial 51,[12, 169, 150],⟨areaIndex (0,1,3),true,(71619/200000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 166, 150],⟨areaIndex (0,1,4),true,(12601/40000)⟩⟩, .regular ⟨.polynomial 53,[43, 167, 60],⟨areaIndex (0,2,4),true,(25787/62500)⟩⟩,
   .regular ⟨.polynomial 54,[171, 168, 31],⟨areaIndex (0,3,4),true,(6907/20000)⟩⟩, .regular ⟨.polynomial 55,[172, 166, 5],⟨areaIndex (0,3,5),true,(80813/250000)⟩⟩,
   .regular ⟨.polynomial 56,[162, 29, 68],⟨areaIndex (1,2,4),true,(74493/250000)⟩⟩, .regular ⟨.polynomial 57,[163, 154, 11],⟨areaIndex (1,2,7),true,(284559/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(284559/1000000)⟩, ⟨areaIndex (1,2,4),true,(74493/250000)⟩, ⟨areaIndex (0,3,5),true,(80813/250000)⟩,
   ⟨areaIndex (0,3,4),true,(6907/20000)⟩, ⟨areaIndex (0,2,4),true,(25787/62500)⟩, ⟨areaIndex (0,1,4),true,(12601/40000)⟩,
   ⟨areaIndex (0,1,3),true,(71619/200000)⟩, ⟨areaIndex (1,4,7),true,(172277/1000000)⟩, ⟨areaIndex (3,5,8),true,(34313/250000)⟩,
   ⟨areaIndex (0,5,7),false,(339541/500000)⟩, ⟨areaIndex (2,8,9),true,(183437/1000000)⟩, ⟨areaIndex (0,1,8),true,(5161/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[164, 32, 145],⟨areaIndex (1,2,8),true,(17917/62500)⟩⟩, .regular ⟨.polynomial 59,[158, 21, 138],⟨areaIndex (1,3,8),true,(340007/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 49, 134],⟨areaIndex (1,4,9),true,(429/1000)⟩⟩, .regular ⟨.polynomial 61,[21, 23, 131],⟨areaIndex (1,5,7),true,(72387/200000)⟩⟩,
   .regular ⟨.polynomial 62,[156, 17, 136],⟨areaIndex (2,4,9),true,(307759/1000000)⟩⟩, .regular ⟨.polynomial 63,[153, 28, 133],⟨areaIndex (2,5,7),true,(178541/500000)⟩⟩,
   .regular ⟨.polynomial 64,[154, 16, 132],⟨areaIndex (2,5,9),true,(369437/1000000)⟩⟩, .regular ⟨.polynomial 65,[41, 143, 134],⟨areaIndex (3,5,9),true,(330013/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[146, 145, 29],⟨areaIndex (3,6,8),true,(318307/1000000)⟩⟩, .regular ⟨.polynomial 67,[25, 141, 136],⟨areaIndex (4,5,9),true,(77467/250000)⟩⟩,
   .regular ⟨.polynomial 68,[139, 138, 31],⟨areaIndex (5,6,7),true,(318307/1000000)⟩⟩, .regular ⟨.polynomial 4,[196, 182, 16, 89, 128],⟨areaIndex (0,1,9),true,(14913/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(14913/125000)⟩, ⟨areaIndex (5,6,7),true,(318307/1000000)⟩, ⟨areaIndex (4,5,9),true,(77467/250000)⟩,
   ⟨areaIndex (3,6,8),true,(318307/1000000)⟩, ⟨areaIndex (3,5,9),true,(330013/1000000)⟩, ⟨areaIndex (2,5,9),true,(369437/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(178541/500000)⟩, ⟨areaIndex (2,4,9),true,(307759/1000000)⟩, ⟨areaIndex (1,5,7),true,(72387/200000)⟩,
   ⟨areaIndex (1,4,9),true,(429/1000)⟩, ⟨areaIndex (1,3,8),true,(340007/1000000)⟩, ⟨areaIndex (1,2,8),true,(17917/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[15, 169, 188, 172, 134],⟨areaIndex (3,4,7),true,(114489/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 151, 189, 154, 128],⟨areaIndex (3,5,7),true,(146797/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 0, 171, 168, 121],⟨areaIndex (2,3,7),true,(28167/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 171, 187, 175, 136],⟨areaIndex (3,4,8),true,(160461/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[198, 10, 186, 73, 57],⟨areaIndex (0,2,5),true,(89619/500000)⟩⟩, .regular ⟨.polynomial 12,[74, 25, 176, 165, 63],⟨areaIndex (1,5,8),true,(15261/125000)⟩⟩,
   .regular ⟨.polynomial 70,[159, 146, 4, 147, 45],⟨areaIndex (3,5,8),true,(34427/250000)⟩⟩, .regular ⟨.polynomial 14,[183, 160, 177, 169, 45],⟨areaIndex (2,3,6),true,(68843/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 15, 191, 181, 124],⟨areaIndex (0,2,9),true,(58907/500000)⟩⟩, .regular ⟨.polynomial 17,[22, 197, 173, 27, 21, 24, 139],⟨areaIndex (1,4,7),true,(185987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[170, 19, 148, 23, 15, 178, 127],⟨areaIndex (2,8,9),true,(206561/1000000)⟩⟩, .regular ⟨.polynomial 71,[27, 178, 175, 204, 196, 187, 67],⟨areaIndex (1,4,6),true,(118899/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(118899/1000000)⟩, ⟨areaIndex (2,8,9),true,(206561/1000000)⟩, ⟨areaIndex (1,4,7),true,(185987/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(58907/500000)⟩, ⟨areaIndex (2,3,6),true,(68843/500000)⟩, ⟨areaIndex (3,5,8),true,(34427/250000)⟩,
   ⟨areaIndex (1,5,8),true,(15261/125000)⟩, ⟨areaIndex (0,2,5),true,(89619/500000)⟩, ⟨areaIndex (3,4,8),true,(160461/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(28167/250000)⟩, ⟨areaIndex (3,5,7),true,(146797/1000000)⟩, ⟨areaIndex (3,4,7),true,(114489/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 72,[16, 24, 17, 181, 177, 20, 70],⟨areaIndex (1,7,9),true,(5579/31250)⟩⟩, .regular ⟨.polynomial 73,[31, 19, 182, 8, 201, 82, 71],⟨areaIndex (0,1,7),true,(193867/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[182, 170, 157, 190, 23, 171, 62],⟨areaIndex (2,4,6),true,(117373/1000000)⟩⟩, .regular ⟨.polynomial 25,[32, 40, 198, 27, 15, 179, 131],⟨areaIndex (0,2,7),true,(28731/100000)⟩⟩,
   .regular ⟨.polynomial 29,[29, 154, 184, 21, 27, 18, 131],⟨areaIndex (2,4,8),true,(160551/1000000)⟩⟩, .regular ⟨.polynomial 75,[35, 18, 31, 184, 211, 167, 136],⟨areaIndex (0,6,7),true,(38677/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 206, 187],⟨areaIndex (0,1,3),true,(379867/1000000)⟩⟩, .regular ⟨.polynomial 33,[206, 203, 15],⟨areaIndex (0,3,4),true,(346461/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[207, 201, 13],⟨areaIndex (0,3,5),true,(80927/250000)⟩⟩, .regular ⟨.polynomial 35,[197, 191, 13],⟨areaIndex (1,2,3),true,(161843/500000)⟩⟩,
   .regular ⟨.polynomial 36,[198, 10, 7],⟨areaIndex (1,2,4),true,(41159/125000)⟩⟩, .regular ⟨.polynomial 76,[73, 72, 183],⟨areaIndex (1,2,5),false,(11348/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(11348/15625)⟩, ⟨areaIndex (1,2,4),true,(41159/125000)⟩, ⟨areaIndex (1,2,3),true,(161843/500000)⟩,
   ⟨areaIndex (0,3,5),true,(80927/250000)⟩, ⟨areaIndex (0,3,4),true,(346461/1000000)⟩, ⟨areaIndex (0,1,3),true,(379867/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(38677/250000)⟩, ⟨areaIndex (2,4,8),true,(160551/1000000)⟩, ⟨areaIndex (0,2,7),true,(28731/100000)⟩,
   ⟨areaIndex (2,4,6),true,(117373/1000000)⟩, ⟨areaIndex (0,1,7),true,(193867/1000000)⟩, ⟨areaIndex (1,7,9),true,(5579/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 77,[14, 11, 168],⟨areaIndex (1,4,9),true,(91503/200000)⟩⟩, .regular ⟨.polynomial 39,[19, 57, 165],⟨areaIndex (1,5,7),true,(73819/200000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 190, 25],⟨areaIndex (2,3,4),true,(320157/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 187, 174],⟨areaIndex (2,4,5),true,(346551/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[188, 17, 166],⟨areaIndex (2,5,9),true,(392561/1000000)⟩⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [40, 164] ⟨areaIndex (0,2,8),true,(23319/125000)⟩,
   .regular ⟨.polynomial 49,[2],⟨areaIndex (2,3,4),false,(653449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[165, 200, 219, 17, 26, 100, 89],⟨areaIndex (2,5,7),false,(23753/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[166, 201, 220, 18, 12, 204],⟨areaIndex (3,4,7),true,(57319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[166, 201, 217, 56, 13, 205],⟨areaIndex (3,4,8),true,(16067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[161, 184, 16, 222, 13, 187],⟨areaIndex (3,5,7),true,(146863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[56, 175, 215, 216, 228, 128, 202],⟨areaIndex (1,6,8),true,(100881/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(100881/1000000)⟩, ⟨areaIndex (3,5,7),true,(146863/1000000)⟩, ⟨areaIndex (3,4,8),true,(16067/100000)⟩,
   ⟨areaIndex (3,4,7),true,(57319/500000)⟩, ⟨areaIndex (2,5,7),false,(23753/40000)⟩, ⟨areaIndex (2,3,4),false,(653449/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(23319/125000)⟩, ⟨areaIndex (2,5,9),true,(392561/1000000)⟩, ⟨areaIndex (2,4,5),true,(346551/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(320157/1000000)⟩, ⟨areaIndex (1,5,7),true,(73819/200000)⟩, ⟨areaIndex (1,4,9),true,(91503/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[159, 28, 206, 212, 204, 19, 2],⟨areaIndex (4,6,8),true,(111709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[159, 22, 25, 213, 156, 95, 191],⟨areaIndex (3,5,6),false,(6709/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[92, 62, 205, 214, 91, 6],⟨areaIndex (5,6,7),false,(113403/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,1,5, false⟩,[89, 196, 3, 215, 15, 88],⟨areaIndex (1,5,6),false,(260987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[90, 197, 4, 216, 30, 204, 185],⟨areaIndex (4,6,7),true,(54671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[160, 6, 15, 210, 19, 207],⟨areaIndex (2,3,7),true,(113557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[159, 189, 36, 210, 20, 15, 208],⟨areaIndex (2,3,8),true,(391253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[160, 190, 37, 211, 55, 207, 49],⟨areaIndex (2,7,8),true,(178841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[161, 191, 38, 212, 211, 3, 45],⟨areaIndex (6,7,8),true,(139489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[161, 189, 32, 35, 178, 176],⟨areaIndex (0,1,7),false,(92427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 13, 210, 4, 57, 56, 214],⟨areaIndex (1,7,8),true,(162131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[105, 12, 53, 5, 244, 28, 241],⟨areaIndex (0,1,7),true,(102969/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(102969/500000)⟩, ⟨areaIndex (1,7,8),true,(162131/1000000)⟩, ⟨areaIndex (0,1,7),false,(92427/200000)⟩,
   ⟨areaIndex (6,7,8),true,(139489/1000000)⟩, ⟨areaIndex (2,7,8),true,(178841/1000000)⟩, ⟨areaIndex (2,3,8),true,(391253/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(113557/1000000)⟩, ⟨areaIndex (4,6,7),true,(54671/500000)⟩, ⟨areaIndex (1,5,6),false,(260987/500000)⟩,
   ⟨areaIndex (5,6,7),false,(113403/200000)⟩, ⟨areaIndex (3,5,6),false,(6709/8000)⟩, ⟨areaIndex (4,6,8),true,(111709/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[106, 41, 208, 5, 117, 219],⟨areaIndex (1,5,8),true,(122257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[76, 198, 5, 7, 21, 203, 196],⟨areaIndex (4,5,7),true,(127891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[12, 51, 200, 15, 215, 21, 206],⟨areaIndex (2,7,9),true,(6311/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[13, 192, 54, 44, 216, 22, 207],⟨areaIndex (2,8,9),true,(2067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[78, 188, 200, 201, 44, 209, 208],⟨areaIndex (2,6,7),true,(99393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[162, 194, 16, 200, 70, 247, 246],⟨areaIndex (0,1,8),true,(67049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[15, 9, 194, 195, 207, 19],⟨areaIndex (3,5,8),true,(27583/200000)⟩⟩, .regular ⟨.polynomial 51,[7, 243, 224],⟨areaIndex (0,1,3),true,(195969/500000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 240, 224],⟨areaIndex (0,1,4),true,(160049/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 241, 40],⟨areaIndex (0,2,4),true,(440103/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[245, 242, 24],⟨areaIndex (0,3,4),true,(34667/100000)⟩⟩, .regular ⟨.polynomial 55,[246, 240, 4],⟨areaIndex (0,3,5),true,(64783/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(64783/200000)⟩, ⟨areaIndex (0,3,4),true,(34667/100000)⟩, ⟨areaIndex (0,2,4),true,(440103/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(160049/500000)⟩, ⟨areaIndex (0,1,3),true,(195969/500000)⟩, ⟨areaIndex (3,5,8),true,(27583/200000)⟩,
   ⟨areaIndex (0,1,8),true,(67049/500000)⟩, ⟨areaIndex (2,6,7),true,(99393/1000000)⟩, ⟨areaIndex (2,8,9),true,(2067/10000)⟩,
   ⟨areaIndex (2,7,9),true,(6311/50000)⟩, ⟨areaIndex (4,5,7),true,(127891/1000000)⟩, ⟨areaIndex (1,5,8),true,(122257/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 57,[236, 227, 7],⟨areaIndex (1,2,7),true,(285393/1000000)⟩⟩, .regular ⟨.polynomial 58,[237, 25, 218],⟨areaIndex (1,2,8),true,(286881/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[231, 15, 211],⟨areaIndex (1,3,8),true,(348131/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 16, 203],⟨areaIndex (1,5,7),true,(94347/250000)⟩⟩,
   .regular ⟨.polynomial 62,[228, 13, 208],⟨areaIndex (2,4,9),true,(15611/50000)⟩⟩, .regular ⟨.polynomial 63,[225, 21, 205],⟨areaIndex (2,5,7),true,(364841/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[226, 14, 204],⟨areaIndex (2,5,9),true,(3927/10000)⟩⟩, .regular ⟨.polynomial 65,[32, 215, 206],⟨areaIndex (3,5,9),true,(332863/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 212, 207],⟨areaIndex (4,5,9),true,(313891/1000000)⟩⟩, .regular ⟨.polynomial 68,[210, 209, 24],⟨areaIndex (5,6,7),true,(325489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[267, 253, 13, 61, 199],⟨areaIndex (0,1,9),true,(24567/200000)⟩⟩, .regular ⟨.polynomial 6,[12, 240, 259, 243, 205],⟨areaIndex (3,4,7),true,(57333/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(57333/500000)⟩, ⟨areaIndex (0,1,9),true,(24567/200000)⟩, ⟨areaIndex (5,6,7),true,(325489/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(313891/1000000)⟩, ⟨areaIndex (3,5,9),true,(332863/1000000)⟩, ⟨areaIndex (2,5,9),true,(3927/10000)⟩,
   ⟨areaIndex (2,5,7),true,(364841/1000000)⟩, ⟨areaIndex (2,4,9),true,(15611/50000)⟩, ⟨areaIndex (1,5,7),true,(94347/250000)⟩,
   ⟨areaIndex (1,3,8),true,(348131/1000000)⟩, ⟨areaIndex (1,2,8),true,(286881/1000000)⟩, ⟨areaIndex (1,2,7),true,(285393/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[12, 222, 260, 225, 199],⟨areaIndex (3,5,7),true,(146893/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 241, 257, 245, 206],⟨areaIndex (3,4,8),true,(160709/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[268, 8, 256, 143, 127],⟨areaIndex (0,2,5),true,(5633/31250)⟩⟩, .regular ⟨.polynomial 12,[144, 20, 246, 235, 133],⟨areaIndex (1,5,8),true,(61167/500000)⟩⟩,
   .regular ⟨.polynomial 70,[229, 216, 3, 217, 37],⟨areaIndex (3,5,8),true,(431/3125)⟩⟩, .regular ⟨.polynomial 14,[253, 230, 247, 239, 37],⟨areaIndex (2,3,6),true,(140219/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[62, 247, 266, 17, 32],⟨areaIndex (2,3,7),true,(461/4000)⟩⟩, .regular ⟨.polynomial 16,[8, 14, 262, 252, 195],⟨areaIndex (0,2,9),true,(29929/250000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 268, 244, 24, 19, 21, 210],⟨areaIndex (1,4,7),true,(193837/1000000)⟩⟩, .regular ⟨.polynomial 20,[241, 56, 219, 58, 14, 249, 198],⟨areaIndex (2,8,9),true,(55553/250000)⟩⟩,
   .regular ⟨.polynomial 71,[24, 249, 246, 275, 267, 258, 138],⟨areaIndex (1,4,6),true,(30767/250000)⟩⟩, .regular ⟨.polynomial 72,[15, 22, 16, 252, 248, 19, 141],⟨areaIndex (1,7,9),true,(91849/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(91849/500000)⟩, ⟨areaIndex (1,4,6),true,(30767/250000)⟩, ⟨areaIndex (2,8,9),true,(55553/250000)⟩,
   ⟨areaIndex (1,4,7),true,(193837/1000000)⟩, ⟨areaIndex (0,2,9),true,(29929/250000)⟩, ⟨areaIndex (2,3,7),true,(461/4000)⟩,
   ⟨areaIndex (2,3,6),true,(140219/1000000)⟩, ⟨areaIndex (3,5,8),true,(431/3125)⟩, ⟨areaIndex (1,5,8),true,(61167/500000)⟩,
   ⟨areaIndex (0,2,5),true,(5633/31250)⟩, ⟨areaIndex (3,4,8),true,(160709/1000000)⟩, ⟨areaIndex (3,5,7),true,(146893/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 73,[28, 18, 253, 9, 272, 153, 142],⟨areaIndex (0,1,7),true,(26331/125000)⟩⟩, .regular ⟨.polynomial 74,[253, 241, 228, 261, 60, 242, 133],⟨areaIndex (2,4,6),true,(7597/62500)⟩⟩,
   .regular ⟨.polynomial 25,[29, 35, 269, 25, 15, 250, 202],⟨areaIndex (0,2,7),true,(58149/200000)⟩⟩, .regular ⟨.polynomial 29,[64, 225, 255, 20, 25, 18, 202],⟨areaIndex (2,4,8),true,(83623/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 276, 257],⟨areaIndex (0,1,3),true,(49581/125000)⟩⟩, .regular ⟨.polynomial 33,[276, 273, 15],⟨areaIndex (0,3,4),true,(346709/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[266, 260, 12],⟨areaIndex (1,2,3),true,(326219/1000000)⟩⟩, .regular ⟨.polynomial 36,[267, 8, 5],⟨areaIndex (1,2,4),true,(16881/50000)⟩⟩,
   .regular ⟨.polynomial 77,[11, 8, 236],⟨areaIndex (1,4,9),true,(94107/200000)⟩⟩, .regular ⟨.polynomial 40,[14, 257, 21],⟨areaIndex (2,3,4),true,(80729/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 254, 241],⟨areaIndex (2,4,5),true,(176623/500000)⟩⟩, .regular ⟨.polynomial 43,[255, 13, 233],⟨areaIndex (2,5,9),true,(102053/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(102053/250000)⟩, ⟨areaIndex (2,4,5),true,(176623/500000)⟩, ⟨areaIndex (2,3,4),true,(80729/250000)⟩,
   ⟨areaIndex (1,4,9),true,(94107/200000)⟩, ⟨areaIndex (1,2,4),true,(16881/50000)⟩, ⟨areaIndex (1,2,3),true,(326219/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(346709/1000000)⟩, ⟨areaIndex (0,1,3),true,(49581/125000)⟩, ⟨areaIndex (2,4,8),true,(83623/500000)⟩,
   ⟨areaIndex (0,2,7),true,(58149/200000)⟩, ⟨areaIndex (2,4,6),true,(7597/62500)⟩, ⟨areaIndex (0,1,7),true,(26331/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 79,[23, 244, 235],⟨areaIndex (3,5,9),true,(332893/1000000)⟩⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (0,1,2), areaIndex (0,2,8), (1023/1000)⟩ [35, 232] ⟨areaIndex (0,2,8),true,(2917/15625)⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (2,3,4),false,(323377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[233, 268, 287, 14, 24, 168, 157],⟨areaIndex (2,5,7),false,(74211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[234, 269, 288, 15, 10, 272],⟨areaIndex (3,4,7),true,(7167/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[234, 269, 285, 47, 11, 273],⟨areaIndex (3,4,8),true,(160717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[225, 24, 272, 278, 270, 14, 0],⟨areaIndex (4,6,8),true,(112641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[225, 17, 20, 279, 222, 161, 257],⟨areaIndex (3,5,6),false,(33527/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[158, 51, 271, 280, 157, 4],⟨areaIndex (5,6,7),false,(566991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[155, 262, 69, 281, 24, 269, 250],⟨areaIndex (4,6,7),true,(55361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[223, 253, 30, 274, 15, 12, 272],⟨areaIndex (2,3,8),true,(393449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[224, 254, 31, 275, 46, 271, 41],⟨areaIndex (2,7,8),true,(9023/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(9023/50000)⟩, ⟨areaIndex (2,3,8),true,(393449/1000000)⟩, ⟨areaIndex (4,6,7),true,(55361/500000)⟩,
   ⟨areaIndex (5,6,7),false,(566991/1000000)⟩, ⟨areaIndex (3,5,6),false,(33527/40000)⟩, ⟨areaIndex (4,6,8),true,(112641/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(160717/1000000)⟩, ⟨areaIndex (3,4,7),true,(7167/62500)⟩, ⟨areaIndex (2,5,7),false,(74211/125000)⟩,
   ⟨areaIndex (2,3,4),false,(323377/500000)⟩, ⟨areaIndex (0,2,8),true,(2917/15625)⟩, ⟨areaIndex (3,5,9),true,(332893/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[225, 255, 32, 276, 275, 2, 38],⟨areaIndex (6,7,8),true,(17649/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[225, 253, 25, 28, 242, 240],⟨areaIndex (0,1,7),false,(461943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 9, 274, 31, 48, 47, 278],⟨areaIndex (1,7,8),true,(82031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[169, 38, 45, 32, 308, 22, 305],⟨areaIndex (0,1,7),true,(107571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[170, 35, 272, 5, 181, 283],⟨areaIndex (1,5,8),true,(24467/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[140, 262, 5, 34, 18, 267, 260],⟨areaIndex (4,5,7),true,(32203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[10, 44, 264, 41, 279, 18, 270],⟨areaIndex (2,7,9),true,(63987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[141, 251, 263, 264, 37, 272, 271],⟨areaIndex (2,6,7),true,(24939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[225, 257, 13, 263, 59, 310, 309],⟨areaIndex (0,1,8),true,(135037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[12, 8, 257, 258, 270, 44],⟨areaIndex (3,5,8),true,(68963/500000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 306, 287],⟨areaIndex (0,1,3),true,(200571/500000)⟩⟩, .regular ⟨.polynomial 52,[2, 303, 287],⟨areaIndex (0,1,4),true,(321037/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(321037/1000000)⟩, ⟨areaIndex (0,1,3),true,(200571/500000)⟩, ⟨areaIndex (3,5,8),true,(68963/500000)⟩,
   ⟨areaIndex (0,1,8),true,(135037/1000000)⟩, ⟨areaIndex (2,6,7),true,(24939/250000)⟩, ⟨areaIndex (2,7,9),true,(63987/500000)⟩,
   ⟨areaIndex (4,5,7),true,(32203/250000)⟩, ⟨areaIndex (1,5,8),true,(24467/200000)⟩, ⟨areaIndex (0,1,7),true,(107571/500000)⟩,
   ⟨areaIndex (1,7,8),true,(82031/500000)⟩, ⟨areaIndex (0,1,7),false,(461943/1000000)⟩, ⟨areaIndex (6,7,8),true,(17649/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[22, 304, 32],⟨areaIndex (0,2,4),true,(223467/500000)⟩⟩, .regular ⟨.polynomial 54,[308, 305, 19],⟨areaIndex (0,3,4),true,(346717/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[309, 303, 4],⟨areaIndex (0,3,5),true,(161963/500000)⟩⟩, .regular ⟨.polynomial 57,[299, 290, 7],⟨areaIndex (1,2,7),true,(71439/250000)⟩⟩,
   .regular ⟨.polynomial 59,[293, 13, 273],⟨areaIndex (1,3,8),true,(175031/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 14, 265],⟨areaIndex (1,5,7),true,(379397/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[290, 11, 270],⟨areaIndex (2,4,9),true,(156987/500000)⟩⟩, .regular ⟨.polynomial 63,[287, 19, 267],⟨areaIndex (2,5,7),true,(18323/50000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 272, 267],⟨areaIndex (4,5,9),true,(78703/250000)⟩⟩, .regular ⟨.polynomial 68,[270, 269, 20],⟨areaIndex (5,6,7),true,(40899/125000)⟩⟩,
   .regular ⟨.polynomial 4,[327, 313, 10, 50, 259],⟨areaIndex (0,1,9),true,(61851/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 300, 319, 303, 265],⟨areaIndex (3,4,7),true,(114673/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(114673/1000000)⟩, ⟨areaIndex (0,1,9),true,(61851/500000)⟩, ⟨areaIndex (5,6,7),true,(40899/125000)⟩,
   ⟨areaIndex (4,5,9),true,(78703/250000)⟩, ⟨areaIndex (2,5,7),true,(18323/50000)⟩, ⟨areaIndex (2,4,9),true,(156987/500000)⟩,
   ⟨areaIndex (1,5,7),true,(379397/1000000)⟩, ⟨areaIndex (1,3,8),true,(175031/500000)⟩, ⟨areaIndex (1,2,7),true,(71439/250000)⟩,
   ⟨areaIndex (0,3,5),true,(161963/500000)⟩, ⟨areaIndex (0,3,4),true,(346717/1000000)⟩, ⟨areaIndex (0,2,4),true,(223467/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[9, 282, 320, 285, 259],⟨areaIndex (3,5,7),true,(73447/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 301, 317, 305, 266],⟨areaIndex (3,4,8),true,(80359/500000)⟩⟩,
   .regular ⟨.polynomial 12,[203, 16, 305, 294, 192],⟨areaIndex (1,5,8),true,(61169/500000)⟩⟩, .regular ⟨.polynomial 78,[48, 304, 323, 11, 25],⟨areaIndex (2,3,7),true,(116063/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 9, 319, 309, 252],⟨areaIndex (0,2,9),true,(120283/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 325, 301, 18, 13, 15, 267],⟨areaIndex (1,4,7),true,(97953/500000)⟩⟩,
   .regular ⟨.polynomial 20,[298, 45, 276, 46, 42, 306, 255],⟨areaIndex (2,8,9),true,(229161/1000000)⟩⟩, .regular ⟨.polynomial 71,[18, 306, 303, 332, 324, 315, 195],⟨areaIndex (1,4,6),true,(124103/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[43, 16, 44, 309, 305, 14, 198],⟨areaIndex (1,7,9),true,(92819/500000)⟩⟩, .regular ⟨.polynomial 74,[309, 297, 284, 317, 48, 298, 189],⟨areaIndex (2,4,6),true,(6173/50000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 27, 325, 18, 11, 306, 258],⟨areaIndex (0,2,7),true,(11677/40000)⟩⟩, .regular ⟨.polynomial 29,[51, 281, 311, 47, 81, 14, 258],⟨areaIndex (2,4,8),true,(5309/31250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5309/31250)⟩, ⟨areaIndex (0,2,7),true,(11677/40000)⟩, ⟨areaIndex (2,4,6),true,(6173/50000)⟩,
   ⟨areaIndex (1,7,9),true,(92819/500000)⟩, ⟨areaIndex (1,4,6),true,(124103/1000000)⟩, ⟨areaIndex (2,8,9),true,(229161/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(97953/500000)⟩, ⟨areaIndex (0,2,9),true,(120283/1000000)⟩, ⟨areaIndex (2,3,7),true,(116063/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(61169/500000)⟩, ⟨areaIndex (3,4,8),true,(80359/500000)⟩, ⟨areaIndex (3,5,7),true,(73447/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 80,[46, 328, 0],⟨areaIndex (0,2,4),true,(56197/125000)⟩⟩, .regular ⟨.polynomial 33,[332, 329, 11],⟨areaIndex (0,3,4),true,(173359/500000)⟩⟩,
   .regular ⟨.polynomial 36,[322, 6, 4],⟨areaIndex (1,2,4),true,(340563/1000000)⟩⟩, .regular ⟨.polynomial 81,[315, 12, 294],⟨areaIndex (1,4,5),true,(154169/500000)⟩⟩,
   .regular ⟨.polynomial 77,[10, 7, 292],⟨areaIndex (1,4,9),true,(29659/62500)⟩⟩, .regular ⟨.polynomial 41,[5, 309, 296],⟨areaIndex (2,4,5),true,(22243/62500)⟩⟩,
   .regular ⟨.polynomial 43,[310, 11, 288],⟨areaIndex (2,5,9),true,(415161/1000000)⟩⟩, .regular ⟨.polynomial 79,[18, 299, 290],⟨areaIndex (3,5,9),true,(166447/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2],⟨areaIndex (2,3,4),false,(40257/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[276, 75, 323, 329, 321, 9, 19],⟨areaIndex (4,6,8),true,(113007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[276, 12, 14, 330, 273, 212, 308],⟨areaIndex (3,5,6),false,(838063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[205, 312, 119, 331, 17, 319, 300],⟨areaIndex (4,6,7),true,(22217/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(22217/200000)⟩, ⟨areaIndex (3,5,6),false,(838063/1000000)⟩, ⟨areaIndex (4,6,8),true,(113007/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(40257/62500)⟩, ⟨areaIndex (3,5,9),true,(166447/500000)⟩, ⟨areaIndex (2,5,9),true,(415161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(22243/62500)⟩, ⟨areaIndex (1,4,9),true,(29659/62500)⟩, ⟨areaIndex (1,4,5),true,(154169/500000)⟩,
   ⟨areaIndex (1,2,4),true,(340563/1000000)⟩, ⟨areaIndex (0,3,4),true,(173359/500000)⟩, ⟨areaIndex (0,2,4),true,(56197/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[273, 303, 21, 324, 32, 320, 28],⟨areaIndex (2,7,8),true,(90417/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[274, 304, 22, 325, 324, 1, 27],⟨areaIndex (6,7,8),true,(141603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[274, 302, 17, 20, 291, 289],⟨areaIndex (0,1,7),false,(46187/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 27, 323, 23, 97, 34, 327],⟨areaIndex (1,7,8),true,(164633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 27, 32, 24, 357, 41, 354],⟨areaIndex (0,1,7),true,(87/400)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[188, 310, 4, 25, 11, 315, 308],⟨areaIndex (4,5,7),true,(16147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[7, 32, 312, 29, 327, 11, 318],⟨areaIndex (2,7,9),true,(103/800)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[272, 304, 9, 310, 43, 357, 356],⟨areaIndex (0,1,8),true,(13521/100000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 352, 333],⟨areaIndex (0,1,3),true,(807/2000)⟩⟩, .regular ⟨.polynomial 52,[1, 349, 333],⟨areaIndex (0,1,4),true,(32121/100000)⟩⟩,
   .regular ⟨.polynomial 59,[335, 6, 315],⟨areaIndex (1,3,8),true,(350633/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 7, 307],⟨areaIndex (1,5,7),true,(379971/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(379971/1000000)⟩, ⟨areaIndex (1,3,8),true,(350633/1000000)⟩, ⟨areaIndex (0,1,4),true,(32121/100000)⟩,
   ⟨areaIndex (0,1,3),true,(807/2000)⟩, ⟨areaIndex (0,1,8),true,(13521/100000)⟩, ⟨areaIndex (2,7,9),true,(103/800)⟩,
   ⟨areaIndex (4,5,7),true,(16147/125000)⟩, ⟨areaIndex (0,1,7),true,(87/400)⟩, ⟨areaIndex (1,7,8),true,(164633/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(46187/100000)⟩, ⟨areaIndex (6,7,8),true,(141603/1000000)⟩, ⟨areaIndex (2,7,8),true,(90417/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 62,[332, 5, 312],⟨areaIndex (2,4,9),true,(1259/4000)⟩⟩, .regular ⟨.polynomial 63,[329, 12, 309],⟨areaIndex (2,5,7),true,(183417/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 314, 309],⟨areaIndex (4,5,9),true,(39397/125000)⟩⟩, .regular ⟨.polynomial 68,[312, 311, 13],⟨areaIndex (5,6,7),true,(327603/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[369, 355, 6, 35, 301],⟨areaIndex (0,1,9),true,(24789/200000)⟩⟩, .regular ⟨.polynomial 69,[367, 3, 355, 242, 226],⟨areaIndex (0,2,5),true,(180517/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[31, 343, 362, 50, 15],⟨areaIndex (2,3,7),true,(116319/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 6, 358, 348, 291],⟨areaIndex (0,2,9),true,(30121/250000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 364, 340, 11, 52, 30, 306],⟨areaIndex (1,4,7),true,(196481/1000000)⟩⟩, .regular ⟨.polynomial 20,[337, 28, 315, 30, 26, 345, 294],⟨areaIndex (2,8,9),true,(231779/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[33, 345, 342, 371, 363, 354, 234],⟨areaIndex (1,4,6),true,(124503/1000000)⟩⟩, .regular ⟨.polynomial 72,[27, 55, 28, 348, 344, 11, 237],⟨areaIndex (1,7,9),true,(186409/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(186409/1000000)⟩, ⟨areaIndex (1,4,6),true,(124503/1000000)⟩, ⟨areaIndex (2,8,9),true,(231779/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(196481/1000000)⟩, ⟨areaIndex (0,2,9),true,(30121/250000)⟩, ⟨areaIndex (2,3,7),true,(116319/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(180517/1000000)⟩, ⟨areaIndex (0,1,9),true,(24789/200000)⟩, ⟨areaIndex (5,6,7),true,(327603/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(39397/125000)⟩, ⟨areaIndex (2,5,7),true,(183417/500000)⟩, ⟨areaIndex (2,4,9),true,(1259/4000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 74,[348, 336, 323, 356, 31, 337, 228],⟨areaIndex (2,4,6),true,(124047/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 18, 364, 57, 8, 345, 297],⟨areaIndex (0,2,7),true,(292267/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 320, 350, 31, 120, 11, 297],⟨areaIndex (2,4,8),true,(85489/500000)⟩⟩, .regular ⟨.polynomial 80,[85, 367, 0],⟨areaIndex (0,2,4),true,(225333/500000)⟩⟩,
   .regular ⟨.polynomial 36,[360, 5, 3],⟨areaIndex (1,2,4),true,(6831/20000)⟩⟩, .regular ⟨.polynomial 77,[8, 5, 329],⟨areaIndex (1,4,9),true,(47589/100000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 346, 333],⟨areaIndex (2,4,5),true,(178489/500000)⟩⟩, .regular ⟨.polynomial 43,[347, 9, 325],⟨areaIndex (2,5,9),true,(417779/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1],⟨areaIndex (2,3,4),false,(321511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[323, 358, 377, 28, 15, 258, 247],⟨areaIndex (2,5,7),false,(593653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[313, 112, 360, 366, 358, 7, 56],⟨areaIndex (4,6,8),true,(56579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[313, 10, 12, 367, 310, 249, 345],⟨areaIndex (3,5,6),false,(41901/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(41901/50000)⟩, ⟨areaIndex (4,6,8),true,(56579/500000)⟩, ⟨areaIndex (2,5,7),false,(593653/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(321511/500000)⟩, ⟨areaIndex (2,5,9),true,(417779/1000000)⟩, ⟨areaIndex (2,4,5),true,(178489/500000)⟩,
   ⟨areaIndex (1,4,9),true,(47589/100000)⟩, ⟨areaIndex (1,2,4),true,(6831/20000)⟩, ⟨areaIndex (0,2,4),true,(225333/500000)⟩,
   ⟨areaIndex (2,4,8),true,(85489/500000)⟩, ⟨areaIndex (0,2,7),true,(292267/1000000)⟩, ⟨areaIndex (2,4,6),true,(124047/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[246, 76, 359, 368, 245, 2],⟨areaIndex (5,6,7),false,(113397/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[243, 350, 157, 369, 16, 357, 338],⟨areaIndex (4,6,7),true,(55593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[311, 341, 59, 362, 70, 358, 24],⟨areaIndex (2,7,8),true,(22613/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[312, 342, 60, 363, 362, 1, 23],⟨areaIndex (6,7,8),true,(28341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[312, 340, 16, 19, 329, 327],⟨areaIndex (0,1,7),false,(230921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 65, 361, 22, 135, 30, 365],⟨areaIndex (1,7,8),true,(164837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[256, 65, 28, 23, 395, 33, 392],⟨areaIndex (0,1,7),true,(10929/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[226, 348, 4, 24, 12, 353, 346],⟨areaIndex (4,5,7),true,(64663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[8, 28, 350, 67, 365, 12, 356],⟨areaIndex (2,7,9),true,(64521/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[310, 342, 10, 348, 35, 395, 394],⟨areaIndex (0,1,8),true,(135243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[9, 6, 342, 343, 355, 69],⟨areaIndex (3,5,8),true,(17241/125000)⟩⟩, .regular ⟨.polynomial 51,[4, 391, 372],⟨areaIndex (0,1,3),true,(20229/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(20229/50000)⟩, ⟨areaIndex (3,5,8),true,(17241/125000)⟩, ⟨areaIndex (0,1,8),true,(135243/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(64521/500000)⟩, ⟨areaIndex (4,5,7),true,(64663/500000)⟩, ⟨areaIndex (0,1,7),true,(10929/50000)⟩,
   ⟨areaIndex (1,7,8),true,(164837/1000000)⟩, ⟨areaIndex (0,1,7),false,(230921/500000)⟩, ⟨areaIndex (6,7,8),true,(28341/200000)⟩,
   ⟨areaIndex (2,7,8),true,(22613/125000)⟩, ⟨areaIndex (4,6,7),true,(55593/500000)⟩, ⟨areaIndex (5,6,7),false,(113397/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[2, 388, 372],⟨areaIndex (0,1,4),true,(321243/1000000)⟩⟩, .regular ⟨.polynomial 55,[392, 386, 2],⟨areaIndex (0,3,5),true,(40491/125000)⟩⟩,
   .regular ⟨.polynomial 59,[375, 8, 355],⟨areaIndex (1,3,8),true,(350837/1000000)⟩⟩, .regular ⟨.polynomial 61,[72, 9, 347],⟨areaIndex (1,5,7),true,(15207/40000)⟩⟩,
   .regular ⟨.polynomial 62,[372, 7, 352],⟨areaIndex (2,4,9),true,(157521/500000)⟩⟩, .regular ⟨.polynomial 63,[369, 14, 349],⟨areaIndex (2,5,7),true,(45863/125000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 354, 349],⟨areaIndex (4,5,9),true,(157663/500000)⟩⟩, .regular ⟨.polynomial 68,[352, 351, 15],⟨areaIndex (5,6,7),true,(65541/200000)⟩⟩,
   .regular ⟨.polynomial 4,[409, 395, 7, 36, 341],⟨areaIndex (0,1,9),true,(31007/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 363, 401, 366, 340],⟨areaIndex (3,5,7),true,(29379/200000)⟩⟩,
   .regular ⟨.polynomial 78,[32, 383, 402, 90, 17],⟨areaIndex (2,3,7),true,(23279/200000)⟩⟩, .regular ⟨.polynomial 16,[2, 6, 398, 388, 331],⟨areaIndex (0,2,9),true,(120557/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(120557/1000000)⟩, ⟨areaIndex (2,3,7),true,(23279/200000)⟩, ⟨areaIndex (3,5,7),true,(29379/200000)⟩,
   ⟨areaIndex (0,1,9),true,(31007/250000)⟩, ⟨areaIndex (5,6,7),true,(65541/200000)⟩, ⟨areaIndex (4,5,9),true,(157663/500000)⟩,
   ⟨areaIndex (2,5,7),true,(45863/125000)⟩, ⟨areaIndex (2,4,9),true,(157521/500000)⟩, ⟨areaIndex (1,5,7),true,(15207/40000)⟩,
   ⟨areaIndex (1,3,8),true,(350837/1000000)⟩, ⟨areaIndex (0,3,5),true,(40491/125000)⟩, ⟨areaIndex (0,1,4),true,(321243/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[31, 404, 380, 12, 92, 70, 346],⟨areaIndex (1,4,7),true,(98353/500000)⟩⟩, .regular ⟨.polynomial 20,[377, 31, 355, 32, 29, 385, 334],⟨areaIndex (2,8,9),true,(29089/125000)⟩⟩,
   .regular ⟨.polynomial 71,[34, 385, 382, 411, 403, 394, 274],⟨areaIndex (1,4,6),true,(124669/1000000)⟩⟩, .regular ⟨.polynomial 72,[67, 95, 31, 388, 384, 11, 277],⟨areaIndex (1,7,9),true,(186699/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[388, 376, 363, 396, 34, 377, 268],⟨areaIndex (2,4,6),true,(31061/250000)⟩⟩, .regular ⟨.polynomial 25,[16, 20, 404, 97, 8, 385, 337],⟨areaIndex (0,2,7),true,(29239/100000)⟩⟩,
   .regular ⟨.polynomial 29,[37, 360, 390, 34, 160, 11, 337],⟨areaIndex (2,4,8),true,(171381/1000000)⟩⟩, .regular ⟨.polynomial 80,[125, 407, 0],⟨areaIndex (0,2,4),true,(451069/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[400, 5, 3],⟨areaIndex (1,2,4),true,(341913/1000000)⟩⟩, .regular ⟨.polynomial 77,[8, 5, 369],⟨areaIndex (1,4,9),true,(95281/200000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 386, 373],⟨areaIndex (2,4,5),true,(357381/1000000)⟩⟩, .regular ⟨.polynomial 43,[387, 9, 365],⟨areaIndex (2,5,9),true,(52339/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(52339/125000)⟩, ⟨areaIndex (2,4,5),true,(357381/1000000)⟩, ⟨areaIndex (1,4,9),true,(95281/200000)⟩,
   ⟨areaIndex (1,2,4),true,(341913/1000000)⟩, ⟨areaIndex (0,2,4),true,(451069/1000000)⟩, ⟨areaIndex (2,4,8),true,(171381/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29239/100000)⟩, ⟨areaIndex (2,4,6),true,(31061/250000)⟩, ⟨areaIndex (1,7,9),true,(186699/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(124669/1000000)⟩, ⟨areaIndex (2,8,9),true,(29089/125000)⟩, ⟨areaIndex (1,4,7),true,(98353/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 79,[14, 376, 367],⟨areaIndex (3,5,9),true,(66579/200000)⟩⟩, .regular ⟨.polynomial 49,[2],⟨areaIndex (2,3,4),false,(642619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[353, 152, 400, 406, 398, 7, 96],⟨areaIndex (4,6,8),true,(56607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[353, 10, 12, 407, 350, 289, 385],⟨areaIndex (3,5,6),false,(419001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[282, 389, 196, 408, 15, 396, 377],⟨areaIndex (4,6,7),true,(55613/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[350, 380, 98, 401, 109, 397, 23],⟨areaIndex (2,7,8),true,(180917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[351, 381, 99, 402, 401, 1, 22],⟨areaIndex (6,7,8),true,(70867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[351, 379, 15, 18, 368, 366],⟨areaIndex (0,1,7),false,(461831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 104, 400, 21, 174, 29, 404],⟨areaIndex (1,7,8),true,(164911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[295, 23, 27, 22, 434, 33, 431],⟨areaIndex (0,1,7),true,(219041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[265, 387, 4, 23, 11, 392, 385],⟨areaIndex (4,5,7),true,(64691/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[7, 27, 389, 25, 404, 11, 395],⟨areaIndex (2,7,9),true,(64573/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(64573/500000)⟩, ⟨areaIndex (4,5,7),true,(64691/500000)⟩, ⟨areaIndex (0,1,7),true,(219041/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(164911/1000000)⟩, ⟨areaIndex (0,1,7),false,(461831/1000000)⟩, ⟨areaIndex (6,7,8),true,(70867/500000)⟩,
   ⟨areaIndex (2,7,8),true,(180917/1000000)⟩, ⟨areaIndex (4,6,7),true,(55613/500000)⟩, ⟨areaIndex (3,5,6),false,(419001/500000)⟩,
   ⟨areaIndex (4,6,8),true,(56607/500000)⟩, ⟨areaIndex (2,3,4),false,(642619/1000000)⟩, ⟨areaIndex (3,5,9),true,(66579/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[349, 381, 9, 387, 35, 434, 433],⟨areaIndex (0,1,8),true,(135249/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 429, 410],⟨areaIndex (0,1,3),true,(405041/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 426, 410],⟨areaIndex (0,1,4),true,(321249/1000000)⟩⟩, .regular ⟨.polynomial 59,[412, 6, 392],⟨areaIndex (1,3,8),true,(350911/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[109, 7, 384],⟨areaIndex (1,5,7),true,(380249/1000000)⟩⟩, .regular ⟨.polynomial 62,[409, 5, 389],⟨areaIndex (2,4,9),true,(157573/500000)⟩⟩,
   .regular ⟨.polynomial 63,[406, 12, 386],⟨areaIndex (2,5,7),true,(366917/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 391, 386],⟨areaIndex (4,5,9),true,(157691/500000)⟩⟩,
   .regular ⟨.polynomial 68,[389, 388, 13],⟨areaIndex (5,6,7),true,(163867/500000)⟩⟩, .regular ⟨.polynomial 4,[446, 432, 6, 33, 378],⟨areaIndex (0,1,9),true,(124057/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[28, 419, 438, 126, 14],⟨areaIndex (2,3,7),true,(58211/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 5, 434, 424, 367],⟨areaIndex (0,2,9),true,(60291/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(60291/500000)⟩, ⟨areaIndex (2,3,7),true,(58211/500000)⟩, ⟨areaIndex (0,1,9),true,(124057/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(163867/500000)⟩, ⟨areaIndex (4,5,9),true,(157691/500000)⟩, ⟨areaIndex (2,5,7),true,(366917/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(157573/500000)⟩, ⟨areaIndex (1,5,7),true,(380249/1000000)⟩, ⟨areaIndex (1,3,8),true,(350911/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(321249/1000000)⟩, ⟨areaIndex (0,1,3),true,(405041/1000000)⟩, ⟨areaIndex (0,1,8),true,(135249/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[27, 440, 416, 10, 128, 106, 382],⟨areaIndex (1,4,7),true,(39359/200000)⟩⟩, .regular ⟨.polynomial 20,[413, 27, 391, 28, 25, 421, 370],⟨areaIndex (2,8,9),true,(233053/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 421, 418, 447, 439, 430, 310],⟨areaIndex (1,4,6),true,(12473/100000)⟩⟩, .regular ⟨.polynomial 72,[26, 131, 27, 424, 420, 10, 313],⟨areaIndex (1,7,9),true,(93401/500000)⟩⟩,
   .regular ⟨.polynomial 74,[424, 412, 399, 432, 30, 413, 304],⟨areaIndex (2,4,6),true,(777/6250)⟩⟩, .regular ⟨.polynomial 25,[14, 17, 440, 133, 7, 421, 373],⟨areaIndex (0,2,7),true,(292433/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 396, 426, 30, 196, 10, 373],⟨areaIndex (2,4,8),true,(85763/500000)⟩⟩, .regular ⟨.polynomial 80,[161, 443, 0],⟨areaIndex (0,2,4),true,(225607/500000)⟩⟩,
   .regular ⟨.polynomial 36,[436, 5, 3],⟨areaIndex (1,2,4),true,(6841/20000)⟩⟩, .regular ⟨.polynomial 77,[8, 5, 405],⟨areaIndex (1,4,9),true,(476597/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 422, 409],⟨areaIndex (2,4,5),true,(178763/500000)⟩⟩, .regular ⟨.polynomial 43,[423, 9, 401],⟨areaIndex (2,5,9),true,(419053/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(419053/1000000)⟩, ⟨areaIndex (2,4,5),true,(178763/500000)⟩, ⟨areaIndex (1,4,9),true,(476597/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6841/20000)⟩, ⟨areaIndex (0,2,4),true,(225607/500000)⟩, ⟨areaIndex (2,4,8),true,(85763/500000)⟩,
   ⟨areaIndex (0,2,7),true,(292433/1000000)⟩, ⟨areaIndex (2,4,6),true,(777/6250)⟩, ⟨areaIndex (1,7,9),true,(93401/500000)⟩,
   ⟨areaIndex (1,4,6),true,(12473/100000)⟩, ⟨areaIndex (2,8,9),true,(233053/1000000)⟩, ⟨areaIndex (1,4,7),true,(39359/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 49,[1],⟨areaIndex (2,3,4),false,(321237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[388, 187, 435, 441, 433, 6, 131],⟨areaIndex (4,6,8),true,(56617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[388, 9, 11, 442, 385, 324, 420],⟨areaIndex (3,5,6),false,(209499/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[317, 424, 231, 443, 14, 431, 412],⟨areaIndex (4,6,7),true,(55621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[385, 415, 133, 436, 144, 432, 21],⟨areaIndex (2,7,8),true,(4523/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[386, 416, 134, 437, 436, 1, 20],⟨areaIndex (6,7,8),true,(8859/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[386, 414, 14, 17, 403, 401],⟨areaIndex (0,1,7),false,(461827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 139, 435, 20, 209, 27, 439],⟨areaIndex (1,7,8),true,(82469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[330, 58, 25, 21, 469, 30, 466],⟨areaIndex (0,1,7),true,(6851/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[300, 422, 4, 22, 10, 427, 420],⟨areaIndex (4,5,7),true,(129401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[7, 25, 424, 60, 439, 10, 430],⟨areaIndex (2,7,9),true,(25837/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[384, 416, 9, 422, 32, 469, 468],⟨areaIndex (0,1,8),true,(541/4000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(541/4000)⟩, ⟨areaIndex (2,7,9),true,(25837/200000)⟩, ⟨areaIndex (4,5,7),true,(129401/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6851/31250)⟩, ⟨areaIndex (1,7,8),true,(82469/500000)⟩, ⟨areaIndex (0,1,7),false,(461827/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(8859/62500)⟩, ⟨areaIndex (2,7,8),true,(4523/25000)⟩, ⟨areaIndex (4,6,7),true,(55621/500000)⟩,
   ⟨areaIndex (3,5,6),false,(209499/250000)⟩, ⟨areaIndex (4,6,8),true,(56617/500000)⟩, ⟨areaIndex (2,3,4),false,(321237/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[3, 464, 445],⟨areaIndex (0,1,3),true,(25327/62500)⟩⟩, .regular ⟨.polynomial 52,[1, 461, 445],⟨areaIndex (0,1,4),true,(257/800)⟩⟩,
   .regular ⟨.polynomial 59,[447, 6, 427],⟨areaIndex (1,3,8),true,(175469/500000)⟩⟩, .regular ⟨.polynomial 61,[144, 7, 419],⟨areaIndex (1,5,7),true,(95069/250000)⟩⟩,
   .regular ⟨.polynomial 62,[444, 5, 424],⟨areaIndex (2,4,9),true,(63037/200000)⟩⟩, .regular ⟨.polynomial 63,[441, 12, 421],⟨areaIndex (2,5,7),true,(9173/25000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 426, 421],⟨areaIndex (4,5,9),true,(315401/1000000)⟩⟩, .regular ⟨.polynomial 68,[424, 423, 13],⟨areaIndex (5,6,7),true,(5121/15625)⟩⟩,
   .regular ⟨.polynomial 4,[481, 467, 6, 32, 413],⟨areaIndex (0,1,9),true,(62033/500000)⟩⟩, .regular ⟨.polynomial 69,[479, 3, 467, 354, 338],⟨areaIndex (0,2,5),true,(180529/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[28, 455, 474, 162, 15],⟨areaIndex (2,3,7),true,(7277/62500)⟩⟩, .regular ⟨.polynomial 16,[2, 6, 470, 460, 403],⟨areaIndex (0,2,9),true,(120591/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(120591/1000000)⟩, ⟨areaIndex (2,3,7),true,(7277/62500)⟩, ⟨areaIndex (0,2,5),true,(180529/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(62033/500000)⟩, ⟨areaIndex (5,6,7),true,(5121/15625)⟩, ⟨areaIndex (4,5,9),true,(315401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9173/25000)⟩, ⟨areaIndex (2,4,9),true,(63037/200000)⟩, ⟨areaIndex (1,5,7),true,(95069/250000)⟩,
   ⟨areaIndex (1,3,8),true,(175469/500000)⟩, ⟨areaIndex (0,1,4),true,(257/800)⟩, ⟨areaIndex (0,1,3),true,(25327/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 17,[27, 476, 452, 11, 164, 142, 418],⟨areaIndex (1,4,7),true,(196831/1000000)⟩⟩, .regular ⟨.polynomial 20,[449, 27, 427, 28, 25, 457, 406],⟨areaIndex (2,8,9),true,(11659/50000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 457, 454, 483, 475, 466, 346],⟨areaIndex (1,4,6),true,(7797/62500)⟩⟩, .regular ⟨.polynomial 72,[62, 167, 27, 460, 456, 11, 349],⟨areaIndex (1,7,9),true,(4671/25000)⟩⟩,
   .regular ⟨.polynomial 74,[460, 448, 435, 468, 30, 449, 340],⟨areaIndex (2,4,6),true,(31087/250000)⟩⟩, .regular ⟨.polynomial 25,[15, 18, 476, 169, 8, 457, 409],⟨areaIndex (0,2,7),true,(292449/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 432, 462, 30, 232, 11, 409],⟨areaIndex (2,4,8),true,(171579/1000000)⟩⟩, .regular ⟨.polynomial 36,[471, 4, 2],⟨areaIndex (1,2,4),true,(3421/10000)⟩⟩,
   .regular ⟨.polynomial 77,[7, 4, 440],⟨areaIndex (1,4,9),true,(476671/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 457, 444],⟨areaIndex (2,4,5),true,(357579/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[458, 8, 436],⟨areaIndex (2,5,9),true,(20959/50000)⟩⟩, .regular ⟨.polynomial 49,[1],⟨areaIndex (2,3,4),false,(642421/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(642421/1000000)⟩, ⟨areaIndex (2,5,9),true,(20959/50000)⟩, ⟨areaIndex (2,4,5),true,(357579/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(476671/1000000)⟩, ⟨areaIndex (1,2,4),true,(3421/10000)⟩, ⟨areaIndex (2,4,8),true,(171579/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(292449/1000000)⟩, ⟨areaIndex (2,4,6),true,(31087/250000)⟩, ⟨areaIndex (1,7,9),true,(4671/25000)⟩,
   ⟨areaIndex (1,4,6),true,(7797/62500)⟩, ⟨areaIndex (2,8,9),true,(11659/50000)⟩, ⟨areaIndex (1,4,7),true,(196831/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[422, 7, 9, 476, 419, 358, 454],⟨areaIndex (3,5,6),false,(837993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[355, 185, 468, 477, 495, 15, 483],⟨areaIndex (0,5,6),true,(140153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[352, 459, 266, 478, 13, 466, 447],⟨areaIndex (4,6,7),true,(6953/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[420, 450, 168, 471, 470, 0, 19],⟨areaIndex (6,7,8),true,(141747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[420, 448, 12, 15, 437, 435],⟨areaIndex (0,1,7),false,(230913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 173, 469, 18, 243, 26, 473],⟨areaIndex (1,7,8),true,(41237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[364, 92, 24, 19, 503, 29, 500],⟨areaIndex (0,1,7),true,(219311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[334, 456, 38, 20, 9, 461, 454],⟨areaIndex (4,5,7),true,(129409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[7, 24, 458, 94, 473, 9, 464],⟨areaIndex (2,7,9),true,(129199/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 497, 478],⟨areaIndex (0,1,3),true,(405311/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[479, 4, 459],⟨areaIndex (1,3,8),true,(87737/250000)⟩⟩, .regular ⟨.polynomial 61,[176, 5, 451],⟨areaIndex (1,5,7),true,(190143/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(190143/500000)⟩, ⟨areaIndex (1,3,8),true,(87737/250000)⟩, ⟨areaIndex (0,1,3),true,(405311/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129199/1000000)⟩, ⟨areaIndex (4,5,7),true,(129409/1000000)⟩, ⟨areaIndex (0,1,7),true,(219311/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(41237/250000)⟩, ⟨areaIndex (0,1,7),false,(230913/500000)⟩, ⟨areaIndex (6,7,8),true,(141747/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(6953/62500)⟩, ⟨areaIndex (0,5,6),true,(140153/1000000)⟩, ⟨areaIndex (3,5,6),false,(837993/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 62,[476, 3, 456],⟨areaIndex (2,4,9),true,(315199/1000000)⟩⟩, .regular ⟨.polynomial 67,[5, 457, 452],⟨areaIndex (4,5,9),true,(315409/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[455, 454, 10],⟨areaIndex (5,6,7),true,(327747/1000000)⟩⟩, .regular ⟨.polynomial 4,[512, 498, 37, 27, 444],⟨areaIndex (0,1,9),true,(12407/100000)⟩⟩,
   .regular ⟨.polynomial 78,[22, 485, 504, 192, 11],⟨areaIndex (2,3,7),true,(23287/200000)⟩⟩, .regular ⟨.polynomial 16,[1, 4, 500, 490, 433],⟨areaIndex (0,2,9),true,(24119/200000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 506, 482, 8, 194, 172, 448],⟨areaIndex (1,4,7),true,(39369/200000)⟩⟩, .regular ⟨.polynomial 20,[479, 22, 457, 23, 20, 487, 436],⟨areaIndex (2,8,9),true,(233227/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[91, 196, 21, 489, 485, 8, 378],⟨areaIndex (1,7,9),true,(93427/500000)⟩⟩, .regular ⟨.polynomial 25,[43, 12, 504, 197, 5, 485, 437],⟨areaIndex (0,2,7),true,(58491/200000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 460, 490, 23, 260, 8, 437],⟨areaIndex (2,4,8),true,(171599/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 483, 470],⟨areaIndex (2,4,5),true,(357599/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357599/1000000)⟩, ⟨areaIndex (2,4,8),true,(171599/1000000)⟩, ⟨areaIndex (0,2,7),true,(58491/200000)⟩,
   ⟨areaIndex (1,7,9),true,(93427/500000)⟩, ⟨areaIndex (2,8,9),true,(233227/1000000)⟩, ⟨areaIndex (1,4,7),true,(39369/200000)⟩,
   ⟨areaIndex (0,2,9),true,(24119/200000)⟩, ⟨areaIndex (2,3,7),true,(23287/200000)⟩, ⟨areaIndex (0,1,9),true,(12407/100000)⟩,
   ⟨areaIndex (5,6,7),true,(327747/1000000)⟩, ⟨areaIndex (4,5,9),true,(315409/1000000)⟩, ⟨areaIndex (2,4,9),true,(315199/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[484, 4, 462],⟨areaIndex (2,5,9),true,(419227/1000000)⟩⟩, .regular ⟨.polynomial 49,[1],⟨areaIndex (2,3,4),false,(642401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[449, 248, 496, 502, 494, 3, 192],⟨areaIndex (4,6,8),true,(28311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,4,7, true⟩,[377, 484, 291, 503, 8, 491, 472],⟨areaIndex (4,6,7),true,(89/800)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[445, 475, 193, 496, 495, 0, 13],⟨areaIndex (6,7,8),true,(35437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[445, 473, 8, 10, 462, 460],⟨areaIndex (0,1,7),false,(18473/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[4, 198, 494, 13, 268, 19, 498],⟨areaIndex (1,7,8),true,(20619/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[389, 117, 49, 14, 528, 21, 525],⟨areaIndex (0,1,7),true,(219343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[31, 17, 482, 118, 497, 7, 488],⟨areaIndex (2,7,9),true,(32301/250000)⟩⟩, .regular ⟨.polynomial 51,[1, 521, 502],⟨areaIndex (0,1,3),true,(405343/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[199, 3, 474],⟨areaIndex (1,5,7),true,(38029/100000)⟩⟩, .regular ⟨.polynomial 82,[203, 485, 7],⟨areaIndex (3,4,6),true,(318923/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(318923/1000000)⟩, ⟨areaIndex (1,5,7),true,(38029/100000)⟩, ⟨areaIndex (0,1,3),true,(405343/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32301/250000)⟩, ⟨areaIndex (0,1,7),true,(219343/1000000)⟩, ⟨areaIndex (1,7,8),true,(20619/125000)⟩,
   ⟨areaIndex (0,1,7),false,(18473/40000)⟩, ⟨areaIndex (6,7,8),true,(35437/250000)⟩, ⟨areaIndex (4,6,7),true,(89/800)⟩,
   ⟨areaIndex (4,6,8),true,(28311/250000)⟩, ⟨areaIndex (2,3,4),false,(642401/1000000)⟩, ⟨areaIndex (2,5,9),true,(419227/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 83,[483, 9, 477],⟨areaIndex (4,5,6),true,(74811/250000)⟩⟩, .regular ⟨.polynomial 68,[478, 477, 8],⟨areaIndex (5,6,7),true,(81937/250000)⟩⟩,
   .regular ⟨.polynomial 4,[535, 521, 60, 20, 467],⟨areaIndex (0,1,9),true,(124071/1000000)⟩⟩, .regular ⟨.polynomial 78,[17, 508, 527, 215, 9],⟨areaIndex (2,3,7),true,(116437/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[38, 509, 2, 6, 522, 510, 459],⟨areaIndex (0,6,7),true,(174097/1000000)⟩⟩, .regular ⟨.polynomial 25,[63, 8, 524, 217, 2, 505, 457],⟨areaIndex (0,2,7),true,(292457/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 530, 2],⟨areaIndex (0,2,3),true,(250947/500000)⟩⟩, .regular ⟨.polynomial 86,[531, 2, 493],⟨areaIndex (0,3,6),true,(360097/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(360097/1000000)⟩, ⟨areaIndex (0,2,3),true,(250947/500000)⟩, ⟨areaIndex (0,2,7),true,(292457/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(174097/1000000)⟩, ⟨areaIndex (2,3,7),true,(116437/1000000)⟩, ⟨areaIndex (0,1,9),true,(124071/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(81937/250000)⟩, ⟨areaIndex (4,5,6),true,(74811/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(257/800)⟩, ⟨areaIndex (0,2,3),true,(250947/500000)⟩,
   ⟨areaIndex (0,3,6),true,(360097/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(140153/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(71439/250000)⟩, ⟨areaIndex (1,2,8),true,(286881/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(154169/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(38029/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(9173/25000)⟩, ⟨areaIndex (3,4,6),true,(318923/1000000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(17241/125000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(74811/250000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(81937/250000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmStage0
