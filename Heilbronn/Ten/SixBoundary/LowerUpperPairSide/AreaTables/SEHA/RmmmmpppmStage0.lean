module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((204951/1000000),(312649/500000)), ((116973/1000000),(74353/200000)), ((69199/125000),(12631/15625)), ((413743/500000),(907/1000)), ((398133/1000000),(35031/50000)), ((413743/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290113/500000),(25591/31250)), ((328663/1000000),(53033/100000)), ((211939/1000000),(500529/1000000)), ((98909/250000),(674349/1000000)), ((809617/1000000),(1)), ((134507/1000000),(213/1000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(32901447349/50000000000)⟩, ⟨areaIndex (3,5,9),false,(790198619/1000000000)⟩, ⟨areaIndex (2,5,9),false,(70540387/125000000)⟩,
   ⟨areaIndex (2,4,5),false,(89901349837/125000000000)⟩, ⟨areaIndex (2,3,9),false,(43105881893/125000000000)⟩, ⟨areaIndex (2,3,5),false,(118564493/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(907942249/1000000000)⟩, ⟨areaIndex (1,4,9),false,(21130225297/25000000000)⟩, ⟨areaIndex (1,4,5),false,(35031/50000)⟩,
   ⟨areaIndex (1,3,9),false,(682132176311/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989121511/1000000000)⟩, ⟨areaIndex (0,4,9),false,(10555043441/12500000000)⟩,
   ⟨areaIndex (0,3,9),false,(772493/1000000)⟩, ⟨areaIndex (0,3,7),false,(1029929977/1953125000)⟩, ⟨areaIndex (0,2,9),false,(24815820349/62500000000)⟩,
   ⟨areaIndex (0,2,4),false,(196574415109/250000000000)⟩, ⟨areaIndex (0,2,3),false,(3332114803/3906250000)⟩, ⟨areaIndex (0,1,4),false,(57739737379/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(73002494403/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(18699112611/100000000000)⟩, ⟨areaIndex (3,5,9),true,(307243/500000)⟩,
   ⟨areaIndex (3,4,9),true,(4599120467/25000000000)⟩, ⟨areaIndex (3,4,8),true,(5805092969/50000000000)⟩, ⟨areaIndex (3,4,7),true,(7512673657/62500000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(398133/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(413743/500000)⟩,
   ⟨areaIndex (1,5,9),true,(412321394927/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(413743/500000)⟩, ⟨areaIndex (1,3,4),true,(65992703/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(75229648461/500000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(50547/250000)⟩, ⟨areaIndex (0,3,4),true,(4433398619/25000000000)⟩, ⟨areaIndex (0,2,7),true,(30754792377/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(139743200107/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (32901447349/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (790198619/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (70540387/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (89901349837/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (43105881893/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118564493/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (907942249/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (21130225297/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (35031/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (682132176311/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989121511/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10555043441/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (772493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (1029929977/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (24815820349/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (196574415109/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3332114803/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (57739737379/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (73002494403/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (18699112611/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (307243/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (4599120467/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (5805092969/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (7512673657/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (398133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (413743/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (412321394927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (413743/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (65992703/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (75229648461/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (50547/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4433398619/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (30754792377/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (139743200107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 4 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((865493/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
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

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,3,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,8,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 3 0 7 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 1 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 8 0 2 3 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,3,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,5,8,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,1,3) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,5,9) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,5,9) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 9 0 2 3 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,5,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (2,4,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,4,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,2,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,2,3) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 3 4 5 7 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 8 9 0 2 3 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,4,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,5,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (2,4,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,4,5,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 36, 29],⟨areaIndex (2,3,4),true,(153101/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 41, 35],⟨areaIndex (3,5,7),false,(144129/250000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 26, 23],⟨areaIndex (4,5,9),true,(372991/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 63, 69, 66, 21],⟨areaIndex (0,2,5),true,(114167/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 56, 66, 62, 17],⟨areaIndex (0,2,8),true,(144091/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 55, 63, 60, 17],⟨areaIndex (0,4,8),true,(104899/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 57, 63, 58, 19],⟨areaIndex (0,8,9),true,(34699/250000)⟩⟩, .regular ⟨.polynomial 7,[70, 41, 3, 47, 12],⟨areaIndex (0,2,7),true,(215329/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 47, 66, 49, 24],⟨areaIndex (3,5,8),true,(78173/500000)⟩⟩, .regular ⟨.polynomial 9,[57, 0, 54, 42, 14],⟨areaIndex (1,5,8),true,(105933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 30, 43, 36, 12],⟨areaIndex (3,5,8),true,(47527/200000)⟩⟩, .regular ⟨.polynomial 11,[75, 46, 66, 58, 18],⟨areaIndex (0,2,9),true,(12249/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(12249/100000)⟩, ⟨areaIndex (3,5,8),true,(47527/200000)⟩, ⟨areaIndex (1,5,8),true,(105933/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(78173/500000)⟩, ⟨areaIndex (0,2,7),true,(215329/1000000)⟩, ⟨areaIndex (0,8,9),true,(34699/250000)⟩,
   ⟨areaIndex (0,4,8),true,(104899/1000000)⟩, ⟨areaIndex (0,2,8),true,(144091/1000000)⟩, ⟨areaIndex (0,2,5),true,(114167/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(372991/1000000)⟩, ⟨areaIndex (3,5,7),false,(144129/250000)⟩, ⟨areaIndex (2,3,4),true,(153101/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 33, 65, 36, 12],⟨areaIndex (0,7,9),true,(27503/200000)⟩⟩, .regular ⟨.polynomial 13,[40, 34, 39, 37, 13],⟨areaIndex (3,7,9),true,(22569/200000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 9, 42, 81, 57, 77, 29],⟨areaIndex (1,3,8),true,(78141/500000)⟩⟩, .regular ⟨.polynomial 15,[56, 67, 49, 73, 55, 69, 13],⟨areaIndex (0,2,8),true,(193493/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 3, 45, 80, 60, 71, 28],⟨areaIndex (1,4,7),true,(164033/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 63, 41, 62, 14, 61, 26],⟨areaIndex (4,5,7),true,(41731/200000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 64, 41, 62, 42, 3, 27],⟨areaIndex (4,7,8),true,(104331/1000000)⟩⟩, .regular ⟨.polynomial 19,[78, 62, 71, 65, 77, 2, 36],⟨areaIndex (3,7,8),true,(15563/125000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 53, 48, 68, 63, 61, 23],⟨areaIndex (1,3,8),true,(43489/250000)⟩⟩, .regular ⟨.polynomial 21,[70, 42, 61, 63, 65, 53, 22],⟨areaIndex (1,2,7),true,(57099/500000)⟩⟩,
   .regular ⟨.polynomial 22,[85, 41, 60, 74, 10, 2, 34],⟨areaIndex (2,7,8),true,(14311/125000)⟩⟩, .regular ⟨.polynomial 23,[72, 44, 68, 54, 71, 9, 28],⟨areaIndex (1,7,9),true,(31597/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(31597/250000)⟩, ⟨areaIndex (2,7,8),true,(14311/125000)⟩, ⟨areaIndex (1,2,7),true,(57099/500000)⟩,
   ⟨areaIndex (1,3,8),true,(43489/250000)⟩, ⟨areaIndex (3,7,8),true,(15563/125000)⟩, ⟨areaIndex (4,7,8),true,(104331/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(41731/200000)⟩, ⟨areaIndex (1,4,7),true,(164033/1000000)⟩, ⟨areaIndex (0,2,8),true,(193493/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(78141/500000)⟩, ⟨areaIndex (3,7,9),true,(22569/200000)⟩, ⟨areaIndex (0,7,9),true,(27503/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[89, 82, 3],⟨areaIndex (0,1,3),true,(89989/250000)⟩⟩, .regular ⟨.polynomial 25,[41, 9, 83],⟨areaIndex (2,3,8),false,(566529/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[84, 78, 6],⟨areaIndex (0,3,7),true,(38813/125000)⟩⟩, .regular ⟨.polynomial 27,[39, 14, 13],⟨areaIndex (0,3,7),false,(522133/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 21, 48],⟨areaIndex (0,5,9),true,(81199/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 73, 69],⟨areaIndex (1,2,3),true,(150099/500000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 7, 52],⟨areaIndex (2,5,7),true,(37561/125000)⟩⟩, .regular ⟨.polynomial 31,[11, 17, 50],⟨areaIndex (3,8,9),true,(330349/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 56, 53],⟨areaIndex (4,5,9),true,(78931/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 57, 52],⟨areaIndex (4,8,9),true,(290331/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[64],⟨areaIndex (3,5,9),false,(772493/1000000)⟩⟩, .support 35 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 37] ⟨areaIndex (0,2,5),true,(145627/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(145627/1000000)⟩, ⟨areaIndex (3,5,9),false,(772493/1000000)⟩, ⟨areaIndex (4,8,9),true,(290331/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(78931/200000)⟩, ⟨areaIndex (3,8,9),true,(330349/1000000)⟩, ⟨areaIndex (2,5,7),true,(37561/125000)⟩,
   ⟨areaIndex (1,2,3),true,(150099/500000)⟩, ⟨areaIndex (0,5,9),true,(81199/250000)⟩, ⟨areaIndex (0,3,7),false,(522133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(38813/125000)⟩, ⟨areaIndex (2,3,8),false,(566529/1000000)⟩, ⟨areaIndex (0,1,3),true,(89989/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[6],⟨areaIndex (1,2,5),true,(150099/500000)⟩⟩, .regular ⟨.polynomial 37,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[37],⟨areaIndex (2,4,5),false,(346899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[56, 82, 33, 104, 12, 83, 68],⟨areaIndex (3,7,8),true,(66207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[56, 80, 13, 32, 56],⟨areaIndex (0,2,7),false,(224759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[57, 81, 14, 33, 5, 3],⟨areaIndex (2,5,7),false,(231043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[58, 82, 15, 34, 103, 41],⟨areaIndex (3,4,7),true,(16349/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[59, 83, 16, 35, 103, 84],⟨areaIndex (3,5,7),true,(80813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[16, 4, 96, 102, 101, 31],⟨areaIndex (0,8,9),true,(29621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[57, 31, 32, 18, 112, 15, 92],⟨areaIndex (1,2,7),true,(32471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[58, 32, 33, 19, 102, 76, 13],⟨areaIndex (4,5,7),true,(857/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[59, 15, 2, 105, 108, 102],⟨areaIndex (0,4,8),true,(117549/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(117549/1000000)⟩, ⟨areaIndex (4,5,7),true,(857/4000)⟩, ⟨areaIndex (1,2,7),true,(32471/250000)⟩,
   ⟨areaIndex (0,8,9),true,(29621/200000)⟩, ⟨areaIndex (3,5,7),true,(80813/250000)⟩, ⟨areaIndex (3,4,7),true,(16349/125000)⟩,
   ⟨areaIndex (2,5,7),false,(231043/500000)⟩, ⟨areaIndex (0,2,7),false,(224759/500000)⟩, ⟨areaIndex (3,7,8),true,(66207/500000)⟩,
   ⟨areaIndex (2,4,5),false,(346899/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(150099/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[60, 16, 3, 106, 60],⟨areaIndex (3,8,9),false,(132847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[61, 17, 4, 107, 105, 79, 16],⟨areaIndex (4,5,8),true,(32329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[59, 36, 26, 94, 93, 78, 16],⟨areaIndex (4,7,8),true,(124183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[59, 1, 41, 94, 21, 50, 92],⟨areaIndex (2,3,8),true,(371097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[60, 2, 42, 95, 6, 88, 21],⟨areaIndex (2,7,8),true,(127349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[15, 9, 22, 93, 69, 113],⟨areaIndex (0,3,7),false,(23111/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[16, 10, 23, 94, 16],⟨areaIndex (3,5,7),false,(64189/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 44, 88, 3, 122, 30, 121],⟨areaIndex (0,1,8),true,(30093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[18, 45, 89, 4, 19, 101],⟨areaIndex (1,5,8),true,(163499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[19, 46, 90, 5, 19],⟨areaIndex (3,5,8),false,(442903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 80, 5, 91, 57, 88, 15],⟨areaIndex (3,4,8),true,(28703/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[24, 80, 45, 15, 29, 22, 106],⟨areaIndex (1,2,7),true,(148211/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(148211/1000000)⟩, ⟨areaIndex (3,4,8),true,(28703/200000)⟩, ⟨areaIndex (3,5,8),false,(442903/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(163499/1000000)⟩, ⟨areaIndex (0,1,8),true,(30093/250000)⟩, ⟨areaIndex (3,5,7),false,(64189/125000)⟩,
   ⟨areaIndex (0,3,7),false,(23111/50000)⟩, ⟨areaIndex (2,7,8),true,(127349/1000000)⟩, ⟨areaIndex (2,3,8),true,(371097/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(124183/1000000)⟩, ⟨areaIndex (4,5,8),true,(32329/250000)⟩, ⟨areaIndex (3,8,9),false,(132847/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[11, 79, 46, 20, 117, 15],⟨areaIndex (0,7,9),true,(15291/100000)⟩⟩, .regular ⟨.polynomial 39,[113, 8],⟨areaIndex (0,2,3),true,(727199/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[120, 114, 22],⟨areaIndex (0,3,7),true,(159207/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 121, 115],⟨areaIndex (3,7,8),false,(13811/50000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 108, 104],⟨areaIndex (1,2,3),true,(334211/1000000)⟩⟩, .regular ⟨.polynomial 0,[105, 101, 22],⟨areaIndex (2,3,4),true,(39599/125000)⟩⟩,
   .regular ⟨.polynomial 42,[99, 13, 88],⟨areaIndex (2,5,7),true,(313349/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 53, 86],⟨areaIndex (3,8,9),true,(338259/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 92, 89],⟨areaIndex (4,5,9),true,(1601/4000)⟩⟩, .regular ⟨.polynomial 44,[18, 93, 88],⟨areaIndex (4,8,9),true,(310183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[128, 9, 127, 122, 16],⟨areaIndex (0,8,9),true,(213/1250)⟩⟩, .regular ⟨.polynomial 7,[9, 4, 35, 111, 33],⟨areaIndex (0,2,7),true,(266163/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(266163/1000000)⟩, ⟨areaIndex (0,8,9),true,(213/1250)⟩, ⟨areaIndex (4,8,9),true,(310183/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(1601/4000)⟩, ⟨areaIndex (3,8,9),true,(338259/1000000)⟩, ⟨areaIndex (2,5,7),true,(313349/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(39599/125000)⟩, ⟨areaIndex (1,2,3),true,(334211/1000000)⟩, ⟨areaIndex (3,7,8),false,(13811/50000)⟩,
   ⟨areaIndex (0,3,7),true,(159207/500000)⟩, ⟨areaIndex (0,2,3),true,(727199/1000000)⟩, ⟨areaIndex (0,7,9),true,(15291/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[133, 112, 9, 6, 88],⟨areaIndex (3,4,7),true,(27517/200000)⟩⟩, .regular ⟨.polynomial 46,[110, 93, 106, 4, 75],⟨areaIndex (4,5,8),true,(32893/250000)⟩⟩,
   .regular ⟨.polynomial 47,[132, 96, 126, 63, 10],⟨areaIndex (0,5,8),true,(2783/25000)⟩⟩, .regular ⟨.polynomial 48,[23, 95, 108, 7, 17],⟨areaIndex (2,8,9),true,(148949/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[133, 95, 5, 62, 27],⟨areaIndex (0,7,9),true,(31529/200000)⟩⟩, .regular ⟨.polynomial 15,[118, 129, 10, 135, 117, 2, 22],⟨areaIndex (0,2,8),true,(56693/250000)⟩⟩,
   .regular ⟨.polynomial 16,[124, 1, 5, 142, 122, 133, 90],⟨areaIndex (1,4,7),true,(7031/40000)⟩⟩, .regular ⟨.polynomial 19,[16, 122, 131, 125, 137, 0, 96],⟨areaIndex (3,7,8),true,(16593/125000)⟩⟩,
   .regular ⟨.polynomial 50,[132, 118, 99, 18, 9, 120, 54],⟨areaIndex (0,7,9),true,(81307/500000)⟩⟩, .regular ⟨.polynomial 20,[127, 114, 22, 44, 124, 122, 42],⟨areaIndex (1,3,8),true,(217247/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 35, 127, 118, 45, 9, 44],⟨areaIndex (1,4,7),true,(209331/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 9, 124, 126, 46, 24, 93],⟨areaIndex (2,4,8),true,(33163/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(33163/200000)⟩, ⟨areaIndex (1,4,7),true,(209331/1000000)⟩, ⟨areaIndex (1,3,8),true,(217247/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(81307/500000)⟩, ⟨areaIndex (3,7,8),true,(16593/125000)⟩, ⟨areaIndex (1,4,7),true,(7031/40000)⟩,
   ⟨areaIndex (0,2,8),true,(56693/250000)⟩, ⟨areaIndex (0,7,9),true,(31529/200000)⟩, ⟨areaIndex (2,8,9),true,(148949/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2783/25000)⟩, ⟨areaIndex (4,5,8),true,(32893/250000)⟩, ⟨areaIndex (3,4,7),true,(27517/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[22, 106, 124, 9, 21, 117, 43],⟨areaIndex (3,5,8),true,(47871/200000)⟩⟩, .regular ⟨.polynomial 23,[20, 106, 130, 116, 48, 71, 47],⟨areaIndex (1,7,9),true,(9779/62500)⟩⟩,
   .regular ⟨.polynomial 24,[30, 144, 4],⟨areaIndex (0,1,3),true,(430619/1000000)⟩⟩, .regular ⟨.polynomial 25,[103, 9, 145],⟨areaIndex (2,3,8),false,(2133/4000)⟩⟩,
   .regular ⟨.polynomial 26,[146, 140, 8],⟨areaIndex (0,3,7),true,(39843/125000)⟩⟩, .regular ⟨.polynomial 28,[14, 18, 109],⟨areaIndex (0,5,9),true,(1171/3125)⟩⟩,
   .regular ⟨.polynomial 54,[130, 126, 17],⟨areaIndex (2,3,4),true,(64717/200000)⟩⟩, .regular ⟨.polynomial 55,[53, 131, 24],⟨areaIndex (3,5,7),false,(500651/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[125, 16, 112],⟨areaIndex (2,5,9),true,(334949/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 79, 112],⟨areaIndex (3,8,9),true,(338589/1000000)⟩⟩,
   .support 35 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [4, 96] ⟨areaIndex (0,2,5),true,(168011/1000000)⟩, .regular ⟨.polynomial 36,[30],⟨areaIndex (1,2,5),true,(334211/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(334211/1000000)⟩, ⟨areaIndex (0,2,5),true,(168011/1000000)⟩, ⟨areaIndex (3,8,9),true,(338589/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(334949/1000000)⟩, ⟨areaIndex (3,5,7),false,(500651/1000000)⟩, ⟨areaIndex (2,3,4),true,(64717/200000)⟩,
   ⟨areaIndex (0,5,9),true,(1171/3125)⟩, ⟨areaIndex (0,3,7),true,(39843/125000)⟩, ⟨areaIndex (2,3,8),false,(2133/4000)⟩,
   ⟨areaIndex (0,1,3),true,(430619/1000000)⟩, ⟨areaIndex (1,7,9),true,(9779/62500)⟩, ⟨areaIndex (3,5,8),true,(47871/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(135283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[114, 140, 49, 41, 8, 141, 24],⟨areaIndex (3,7,8),true,(69327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[114, 138, 9, 26, 114],⟨areaIndex (0,2,7),false,(220639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[115, 139, 10, 27, 4, 61],⟨areaIndex (2,5,7),false,(112721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[116, 140, 11, 28, 161, 9],⟨areaIndex (3,4,7),true,(70123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[117, 141, 12, 29, 161, 142],⟨areaIndex (3,5,7),true,(66249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[48, 4, 154, 160, 159, 21],⟨areaIndex (0,8,9),true,(172353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[49, 5, 155, 161, 4, 143],⟨areaIndex (2,7,8),false,(122497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[116, 90, 23, 15, 160, 134, 35],⟨areaIndex (4,5,7),true,(3434/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[117, 11, 2, 163, 166, 160],⟨areaIndex (0,4,8),true,(30779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[118, 12, 3, 164, 120, 110],⟨areaIndex (2,8,9),false,(67521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[119, 13, 4, 165, 119],⟨areaIndex (3,8,9),false,(25357/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(25357/50000)⟩, ⟨areaIndex (2,8,9),false,(67521/200000)⟩, ⟨areaIndex (0,4,8),true,(30779/250000)⟩,
   ⟨areaIndex (4,5,7),true,(3434/15625)⟩, ⟨areaIndex (2,7,8),false,(122497/500000)⟩, ⟨areaIndex (0,8,9),true,(172353/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(66249/200000)⟩, ⟨areaIndex (3,4,7),true,(70123/500000)⟩, ⟨areaIndex (2,5,7),false,(112721/250000)⟩,
   ⟨areaIndex (0,2,7),false,(220639/500000)⟩, ⟨areaIndex (3,7,8),true,(69327/500000)⟩, ⟨areaIndex (2,4,5),false,(135283/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[117, 94, 22, 152, 151, 49, 38],⟨areaIndex (4,7,8),true,(33549/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[117, 35, 52, 152, 44, 18, 150],⟨areaIndex (2,3,8),true,(98117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[118, 36, 53, 153, 50, 146, 43],⟨areaIndex (2,7,8),true,(132617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[119, 37, 54, 154, 158, 146, 18],⟨areaIndex (2,8,9),true,(168521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 10, 45, 152, 179, 25, 178],⟨areaIndex (0,1,7),true,(5241/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[75, 11, 46, 153, 129, 173],⟨areaIndex (0,3,7),false,(3601/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[76, 29, 147, 4, 181, 27, 180],⟨areaIndex (0,1,8),true,(63809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[77, 30, 148, 5, 19, 160],⟨areaIndex (1,5,8),true,(43261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 138, 5, 149, 25, 146, 15],⟨areaIndex (3,4,8),true,(30061/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[82, 138, 103, 15, 52, 21, 164],⟨areaIndex (1,2,7),true,(6291/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[10, 137, 104, 20, 175, 15],⟨areaIndex (0,7,9),true,(165617/1000000)⟩⟩, .regular ⟨.polynomial 39,[171, 8],⟨areaIndex (0,2,3),true,(732467/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(732467/1000000)⟩, ⟨areaIndex (0,7,9),true,(165617/1000000)⟩, ⟨areaIndex (1,2,7),true,(6291/40000)⟩,
   ⟨areaIndex (3,4,8),true,(30061/200000)⟩, ⟨areaIndex (1,5,8),true,(43261/250000)⟩, ⟨areaIndex (0,1,8),true,(63809/500000)⟩,
   ⟨areaIndex (0,3,7),false,(3601/8000)⟩, ⟨areaIndex (0,1,7),true,(5241/25000)⟩, ⟨areaIndex (2,8,9),true,(168521/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(132617/1000000)⟩, ⟨areaIndex (2,3,8),true,(98117/250000)⟩, ⟨areaIndex (4,7,8),true,(33549/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 57,[5, 178, 38],⟨areaIndex (0,1,3),true,(87573/200000)⟩⟩, .regular ⟨.polynomial 40,[179, 173, 23],⟨areaIndex (0,3,7),true,(162327/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 174, 13],⟨areaIndex (0,4,7),true,(43789/125000)⟩⟩, .regular ⟨.polynomial 59,[48, 20, 143],⟨areaIndex (0,5,9),true,(376673/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 168, 164],⟨areaIndex (1,2,3),true,(13731/40000)⟩⟩, .regular ⟨.polynomial 0,[165, 161, 24],⟨areaIndex (2,3,4),true,(163123/500000)⟩⟩,
   .regular ⟨.polynomial 42,[159, 15, 148],⟨areaIndex (2,5,7),true,(318617/1000000)⟩⟩, .regular ⟨.polynomial 60,[160, 15, 147],⟨areaIndex (2,5,9),true,(354521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 152, 149],⟨areaIndex (4,5,9),true,(25361/62500)⟩⟩, .regular ⟨.polynomial 44,[20, 153, 148],⟨areaIndex (4,8,9),true,(80049/250000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 182, 17, 188, 16],⟨areaIndex (0,1,8),true,(6689/50000)⟩⟩, .regular ⟨.polynomial 6,[189, 12, 188, 183, 17],⟨areaIndex (0,8,9),true,(44401/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(44401/250000)⟩, ⟨areaIndex (0,1,8),true,(6689/50000)⟩, ⟨areaIndex (4,8,9),true,(80049/250000)⟩,
   ⟨areaIndex (4,5,9),true,(25361/62500)⟩, ⟨areaIndex (2,5,9),true,(354521/1000000)⟩, ⟨areaIndex (2,5,7),true,(318617/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(163123/500000)⟩, ⟨areaIndex (1,2,3),true,(13731/40000)⟩, ⟨areaIndex (0,5,9),true,(376673/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43789/125000)⟩, ⟨areaIndex (0,3,7),true,(162327/500000)⟩, ⟨areaIndex (0,1,3),true,(87573/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[193, 172, 10, 6, 148],⟨areaIndex (3,4,7),true,(287/2000)⟩⟩, .regular ⟨.polynomial 62,[8, 163, 178, 7, 95],⟨areaIndex (1,3,4),true,(166421/500000)⟩⟩,
   .regular ⟨.polynomial 63,[56, 156, 186, 167, 30],⟨areaIndex (0,5,8),true,(24277/200000)⟩⟩, .regular ⟨.polynomial 64,[51, 155, 168, 5, 28],⟨areaIndex (4,5,8),true,(133881/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[177, 188, 9, 194, 176, 1, 44],⟨areaIndex (0,2,8),true,(117723/500000)⟩⟩, .regular ⟨.polynomial 19,[15, 180, 189, 3, 195, 54, 154],⟨areaIndex (3,7,8),true,(139617/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[190, 176, 157, 18, 6, 178, 50],⟨areaIndex (0,7,9),true,(174937/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 172, 22, 43, 182, 180, 42],⟨areaIndex (1,3,8),true,(233797/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 35, 185, 176, 44, 7, 102],⟨areaIndex (1,4,7),true,(220903/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 5, 182, 184, 45, 24, 151],⟨areaIndex (2,4,8),true,(43763/250000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 164, 182, 7, 20, 175, 43],⟨areaIndex (3,5,8),true,(248371/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 164, 183, 19, 21, 15, 108],⟨areaIndex (0,2,7),true,(141261/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(141261/500000)⟩, ⟨areaIndex (3,5,8),true,(248371/1000000)⟩, ⟨areaIndex (2,4,8),true,(43763/250000)⟩,
   ⟨areaIndex (1,4,7),true,(220903/1000000)⟩, ⟨areaIndex (1,3,8),true,(233797/1000000)⟩, ⟨areaIndex (0,7,9),true,(174937/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(139617/1000000)⟩, ⟨areaIndex (0,2,8),true,(117723/500000)⟩, ⟨areaIndex (4,5,8),true,(133881/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24277/200000)⟩, ⟨areaIndex (1,3,4),true,(166421/500000)⟩, ⟨areaIndex (3,4,7),true,(287/2000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[19, 165, 189, 175, 48, 130, 106],⟨areaIndex (1,7,9),true,(80813/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 203, 5],⟨areaIndex (0,1,3),true,(460577/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[162, 9, 204],⟨areaIndex (2,3,8),false,(16393/31250)⟩⟩, .regular ⟨.polynomial 66,[159, 23, 173],⟨areaIndex (0,3,5),true,(109333/500000)⟩⟩,
   .regular ⟨.polynomial 26,[206, 200, 10],⟨areaIndex (0,3,7),true,(325617/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 17, 169],⟨areaIndex (0,5,9),true,(391989/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[190, 186, 17],⟨areaIndex (2,3,4),true,(659/2000)⟩⟩, .regular ⟨.polynomial 55,[113, 191, 24],⟨areaIndex (3,5,7),false,(495383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 138, 171],⟨areaIndex (3,8,9),true,(172731/500000)⟩⟩, .regular ⟨.polynomial 67,[25],⟨areaIndex (4,5,9),false,(645479/1000000)⟩⟩,
   .support 35 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [4, 156] ⟨areaIndex (0,2,5),true,(175753/1000000)⟩, .regular ⟨.polynomial 36,[30],⟨areaIndex (1,2,5),true,(13731/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(13731/40000)⟩, ⟨areaIndex (0,2,5),true,(175753/1000000)⟩, ⟨areaIndex (4,5,9),false,(645479/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(172731/500000)⟩, ⟨areaIndex (3,5,7),false,(495383/1000000)⟩, ⟨areaIndex (2,3,4),true,(659/2000)⟩,
   ⟨areaIndex (0,5,9),true,(391989/1000000)⟩, ⟨areaIndex (0,3,7),true,(325617/1000000)⟩, ⟨areaIndex (0,3,5),true,(109333/500000)⟩,
   ⟨areaIndex (2,3,8),false,(16393/31250)⟩, ⟨areaIndex (0,1,3),true,(460577/1000000)⟩, ⟨areaIndex (1,7,9),true,(80813/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(1341/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[174, 200, 51, 26, 13, 39, 193],⟨areaIndex (2,7,8),true,(13723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[175, 201, 52, 27, 9, 202, 25],⟨areaIndex (3,7,8),true,(142167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[175, 199, 10, 15, 175],⟨areaIndex (0,2,7),false,(86881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[176, 200, 11, 16, 5, 122],⟨areaIndex (2,5,7),false,(110683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[177, 201, 12, 17, 222, 10],⟨areaIndex (3,4,7),true,(145111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[178, 202, 13, 18, 14, 203],⟨areaIndex (3,5,7),true,(339709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[49, 4, 215, 221, 17, 50],⟨areaIndex (0,1,8),true,(138473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[50, 5, 216, 222, 221, 25],⟨areaIndex (0,8,9),true,(17953/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[51, 6, 217, 223, 5, 205],⟨areaIndex (2,7,8),false,(235687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[178, 152, 27, 17, 222, 196, 37],⟨areaIndex (4,5,7),true,(224839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[179, 14, 2, 225, 228, 222],⟨areaIndex (0,4,8),true,(124763/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(124763/1000000)⟩, ⟨areaIndex (4,5,7),true,(224839/1000000)⟩, ⟨areaIndex (2,7,8),false,(235687/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(17953/100000)⟩, ⟨areaIndex (0,1,8),true,(138473/1000000)⟩, ⟨areaIndex (3,5,7),true,(339709/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145111/1000000)⟩, ⟨areaIndex (2,5,7),false,(110683/250000)⟩, ⟨areaIndex (0,2,7),false,(86881/200000)⟩,
   ⟨areaIndex (3,7,8),true,(142167/1000000)⟩, ⟨areaIndex (2,7,8),true,(13723/100000)⟩, ⟨areaIndex (2,4,5),false,(1341/2000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[180, 15, 3, 226, 182, 172],⟨areaIndex (2,8,9),false,(2107/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[181, 16, 4, 227, 181],⟨areaIndex (3,8,9),false,(499963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[181, 194, 31, 47, 227, 197],⟨areaIndex (3,7,9),true,(114547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[180, 0, 26, 215, 214, 54, 41],⟨areaIndex (4,7,8),true,(137553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[180, 36, 56, 215, 47, 21, 213],⟨areaIndex (2,3,8),true,(199117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[181, 37, 57, 216, 220, 208, 45],⟨areaIndex (2,8,9),true,(173653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 11, 47, 214, 241, 28, 240],⟨areaIndex (0,1,7),true,(55531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[137, 12, 48, 215, 191, 27],⟨areaIndex (0,3,7),false,(11087/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[138, 33, 209, 3, 51, 20],⟨areaIndex (1,2,8),true,(92959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[139, 34, 210, 4, 21, 222],⟨areaIndex (1,5,8),true,(5589/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 200, 20, 211, 27, 208, 16],⟨areaIndex (3,4,8),true,(1229/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 198, 8, 20, 54, 2, 226],⟨areaIndex (1,2,7),true,(160843/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(160843/1000000)⟩, ⟨areaIndex (3,4,8),true,(1229/8000)⟩, ⟨areaIndex (1,5,8),true,(5589/31250)⟩,
   ⟨areaIndex (1,2,8),true,(92959/500000)⟩, ⟨areaIndex (0,3,7),false,(11087/25000)⟩, ⟨areaIndex (0,1,7),true,(55531/250000)⟩,
   ⟨areaIndex (2,8,9),true,(173653/1000000)⟩, ⟨areaIndex (2,3,8),true,(199117/500000)⟩, ⟨areaIndex (4,7,8),true,(137553/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114547/1000000)⟩, ⟨areaIndex (3,8,9),false,(499963/1000000)⟩, ⟨areaIndex (2,8,9),false,(2107/6250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[26, 201, 204, 13, 207, 206],⟨areaIndex (3,7,9),true,(719/6250)⟩⟩, .regular ⟨.polynomial 39,[233, 23],⟨areaIndex (0,2,3),true,(18427/25000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 240, 42],⟨areaIndex (0,1,3),true,(46527/100000)⟩⟩, .regular ⟨.polynomial 40,[241, 235, 24],⟨areaIndex (0,3,7),true,(328167/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 236, 12],⟨areaIndex (0,4,7),true,(88829/250000)⟩⟩, .regular ⟨.polynomial 59,[50, 20, 205],⟨areaIndex (0,5,9),true,(78783/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 230, 226],⟨areaIndex (1,2,3),true,(346843/1000000)⟩⟩, .regular ⟨.polynomial 0,[227, 223, 25],⟨areaIndex (2,3,4),true,(331111/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[221, 30, 210],⟨areaIndex (2,5,7),true,(32323/100000)⟩⟩, .regular ⟨.polynomial 60,[222, 15, 209],⟨areaIndex (2,5,9),true,(359653/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 214, 211],⟨areaIndex (4,5,9),true,(410839/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 215, 210],⟨areaIndex (4,8,9),true,(323553/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(323553/1000000)⟩, ⟨areaIndex (4,5,9),true,(410839/1000000)⟩, ⟨areaIndex (2,5,9),true,(359653/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(32323/100000)⟩, ⟨areaIndex (2,3,4),true,(331111/1000000)⟩, ⟨areaIndex (1,2,3),true,(346843/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(78783/200000)⟩, ⟨areaIndex (0,4,7),true,(88829/250000)⟩, ⟨areaIndex (0,3,7),true,(328167/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(46527/100000)⟩, ⟨areaIndex (0,2,3),true,(18427/25000)⟩, ⟨areaIndex (3,7,9),true,(719/6250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 61,[9, 244, 17, 250, 16],⟨areaIndex (0,1,8),true,(2883/20000)⟩⟩, .regular ⟨.polynomial 6,[251, 54, 250, 245, 17],⟨areaIndex (0,8,9),true,(9111/50000)⟩⟩,
   .regular ⟨.polynomial 45,[255, 234, 10, 6, 210],⟨areaIndex (3,4,7),true,(36679/250000)⟩⟩, .regular ⟨.polynomial 62,[8, 225, 240, 7, 157],⟨areaIndex (1,3,4),true,(337647/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[262, 6, 10, 40, 202],⟨areaIndex (0,2,5),true,(18577/100000)⟩⟩, .regular ⟨.polynomial 63,[60, 219, 249, 230, 31],⟨areaIndex (0,5,8),true,(129601/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[56, 218, 231, 6, 29],⟨areaIndex (4,5,8),true,(34387/250000)⟩⟩, .regular ⟨.polynomial 15,[240, 251, 10, 257, 239, 1, 47],⟨areaIndex (0,2,8),true,(120179/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 243, 252, 4, 258, 59, 217],⟨areaIndex (3,7,8),true,(142821/1000000)⟩⟩, .regular ⟨.polynomial 50,[253, 239, 220, 19, 7, 241, 54],⟨areaIndex (0,7,9),true,(89733/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 235, 23, 46, 245, 243, 45],⟨areaIndex (1,3,8),true,(120129/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 36, 248, 239, 47, 8, 165],⟨areaIndex (1,4,7),true,(113177/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(113177/500000)⟩, ⟨areaIndex (1,3,8),true,(120129/500000)⟩, ⟨areaIndex (0,7,9),true,(89733/500000)⟩,
   ⟨areaIndex (3,7,8),true,(142821/1000000)⟩, ⟨areaIndex (0,2,8),true,(120179/500000)⟩, ⟨areaIndex (4,5,8),true,(34387/250000)⟩,
   ⟨areaIndex (0,5,8),true,(129601/1000000)⟩, ⟨areaIndex (0,2,5),true,(18577/100000)⟩, ⟨areaIndex (1,3,4),true,(337647/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36679/250000)⟩, ⟨areaIndex (0,8,9),true,(9111/50000)⟩, ⟨areaIndex (0,1,8),true,(2883/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[17, 5, 245, 247, 48, 25, 214],⟨areaIndex (2,4,8),true,(3587/20000)⟩⟩, .regular ⟨.polynomial 53,[23, 227, 245, 7, 21, 238, 45],⟨areaIndex (3,5,8),true,(1279/5000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 227, 246, 20, 22, 16, 171],⟨areaIndex (0,2,7),true,(144473/500000)⟩⟩, .regular ⟨.polynomial 23,[20, 228, 252, 238, 51, 26, 169],⟨areaIndex (1,7,9),true,(3279/20000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 266, 5],⟨areaIndex (0,1,3),true,(14919/31250)⟩⟩, .regular ⟨.polynomial 25,[225, 9, 267],⟨areaIndex (2,3,8),false,(32479/62500)⟩⟩,
   .regular ⟨.polynomial 66,[222, 24, 236],⟨areaIndex (0,3,5),true,(58977/250000)⟩⟩, .regular ⟨.polynomial 26,[269, 263, 10],⟨areaIndex (0,3,7),true,(328821/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 248, 17],⟨areaIndex (2,3,4),true,(83179/250000)⟩⟩, .regular ⟨.polynomial 55,[175, 253, 24],⟨areaIndex (3,5,7),false,(49077/100000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 33, 233],⟨areaIndex (3,8,9),true,(350861/1000000)⟩⟩, .regular ⟨.polynomial 67,[25],⟨areaIndex (4,5,9),false,(640347/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(640347/1000000)⟩, ⟨areaIndex (3,8,9),true,(350861/1000000)⟩, ⟨areaIndex (3,5,7),false,(49077/100000)⟩,
   ⟨areaIndex (2,3,4),true,(83179/250000)⟩, ⟨areaIndex (0,3,7),true,(328821/1000000)⟩, ⟨areaIndex (0,3,5),true,(58977/250000)⟩,
   ⟨areaIndex (2,3,8),false,(32479/62500)⟩, ⟨areaIndex (0,1,3),true,(14919/31250)⟩, ⟨areaIndex (1,7,9),true,(3279/20000)⟩,
   ⟨areaIndex (0,2,7),true,(144473/500000)⟩, ⟨areaIndex (3,5,8),true,(1279/5000)⟩, ⟨areaIndex (2,4,8),true,(3587/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[29],⟨areaIndex (1,2,5),true,(346843/1000000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(166821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[235, 261, 50, 25, 11, 38, 254],⟨areaIndex (2,7,8),true,(139219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[236, 262, 51, 26, 7, 263, 24],⟨areaIndex (3,7,8),true,(144393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[236, 260, 8, 13, 236],⟨areaIndex (0,2,7),false,(431201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[237, 261, 9, 14, 24, 183],⟨areaIndex (2,5,7),false,(219117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[238, 262, 10, 15, 283, 9],⟨areaIndex (3,4,7),true,(36897/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[239, 263, 11, 16, 12, 264],⟨areaIndex (3,5,7),true,(344697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[48, 4, 276, 282, 15, 49],⟨areaIndex (0,1,8),true,(29339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[49, 5, 277, 283, 282, 23],⟨areaIndex (0,8,9),true,(18317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[50, 6, 278, 284, 5, 266],⟨areaIndex (2,7,8),false,(230849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[239, 46, 25, 15, 283, 257, 36],⟨areaIndex (4,5,7),true,(57073/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57073/250000)⟩, ⟨areaIndex (2,7,8),false,(230849/1000000)⟩, ⟨areaIndex (0,8,9),true,(18317/100000)⟩,
   ⟨areaIndex (0,1,8),true,(29339/200000)⟩, ⟨areaIndex (3,5,7),true,(344697/1000000)⟩, ⟨areaIndex (3,4,7),true,(36897/250000)⟩,
   ⟨areaIndex (2,5,7),false,(219117/500000)⟩, ⟨areaIndex (0,2,7),false,(431201/1000000)⟩, ⟨areaIndex (3,7,8),true,(144393/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(139219/1000000)⟩, ⟨areaIndex (2,4,5),false,(166821/250000)⟩, ⟨areaIndex (1,2,5),true,(346843/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[240, 13, 2, 286, 289, 283],⟨areaIndex (0,4,8),true,(125599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[241, 14, 3, 287, 243, 233],⟨areaIndex (2,8,9),false,(168437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[242, 15, 4, 288, 242],⟨areaIndex (3,8,9),false,(496323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[242, 255, 29, 46, 288, 258],⟨areaIndex (3,7,9),true,(57767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[241, 0, 24, 276, 275, 53, 40],⟨areaIndex (4,7,8),true,(34751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[241, 34, 55, 276, 46, 20, 274],⟨areaIndex (2,3,8),true,(80233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[242, 35, 56, 277, 281, 269, 44],⟨areaIndex (2,8,9),true,(1407/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[197, 11, 46, 275, 302, 26, 301],⟨areaIndex (0,1,7),true,(28749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[198, 12, 47, 276, 252, 25],⟨areaIndex (0,3,7),false,(218687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[199, 31, 270, 3, 50, 20],⟨areaIndex (1,2,8),true,(47243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[200, 32, 271, 4, 21, 283],⟨areaIndex (1,5,8),true,(91333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 261, 20, 272, 26, 269, 16],⟨areaIndex (3,4,8),true,(31091/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31091/200000)⟩, ⟨areaIndex (1,5,8),true,(91333/500000)⟩, ⟨areaIndex (1,2,8),true,(47243/250000)⟩,
   ⟨areaIndex (0,3,7),false,(218687/500000)⟩, ⟨areaIndex (0,1,7),true,(28749/125000)⟩, ⟨areaIndex (2,8,9),true,(1407/8000)⟩,
   ⟨areaIndex (2,3,8),true,(80233/200000)⟩, ⟨areaIndex (4,7,8),true,(34751/250000)⟩, ⟨areaIndex (3,7,9),true,(57767/500000)⟩,
   ⟨areaIndex (3,8,9),false,(496323/1000000)⟩, ⟨areaIndex (2,8,9),false,(168437/500000)⟩, ⟨areaIndex (0,4,8),true,(125599/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 259, 8, 20, 53, 2, 287],⟨areaIndex (1,2,7),true,(20363/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[25, 262, 265, 13, 268, 267],⟨areaIndex (3,7,9),true,(57981/500000)⟩⟩,
   .regular ⟨.polynomial 39,[294, 23],⟨areaIndex (0,2,3),true,(739069/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 301, 40],⟨areaIndex (0,1,3),true,(479953/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[302, 296, 24],⟨areaIndex (0,3,7),true,(330393/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 297, 12],⟨areaIndex (0,4,7),true,(357603/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[48, 20, 266],⟨areaIndex (0,5,9),true,(405771/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 291, 287],⟨areaIndex (1,2,3),true,(43613/125000)⟩⟩,
   .regular ⟨.polynomial 0,[288, 284, 25],⟨areaIndex (2,3,4),true,(83397/250000)⟩⟩, .regular ⟨.polynomial 42,[282, 30, 271],⟨areaIndex (2,5,7),true,(325219/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[283, 15, 270],⟨areaIndex (2,5,9),true,(579/1600)⟩⟩, .regular ⟨.polynomial 2,[23, 275, 272],⟨areaIndex (4,5,9),true,(103573/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(103573/250000)⟩, ⟨areaIndex (2,5,9),true,(579/1600)⟩, ⟨areaIndex (2,5,7),true,(325219/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(83397/250000)⟩, ⟨areaIndex (1,2,3),true,(43613/125000)⟩, ⟨areaIndex (0,5,9),true,(405771/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(357603/1000000)⟩, ⟨areaIndex (0,3,7),true,(330393/1000000)⟩, ⟨areaIndex (0,1,3),true,(479953/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(739069/1000000)⟩, ⟨areaIndex (3,7,9),true,(57981/500000)⟩, ⟨areaIndex (1,2,7),true,(20363/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[19, 276, 271],⟨areaIndex (4,8,9),true,(81251/250000)⟩⟩, .regular ⟨.polynomial 61,[9, 305, 17, 311, 16],⟨areaIndex (0,1,8),true,(150957/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[312, 52, 311, 306, 17],⟨areaIndex (0,8,9),true,(185727/1000000)⟩⟩, .regular ⟨.polynomial 45,[316, 295, 10, 6, 271],⟨areaIndex (3,4,7),true,(148539/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 286, 301, 7, 218],⟨areaIndex (1,3,4),true,(170059/500000)⟩⟩, .regular ⟨.polynomial 68,[323, 6, 10, 40, 263],⟨areaIndex (0,2,5),true,(7683/40000)⟩⟩,
   .regular ⟨.polynomial 63,[58, 280, 310, 291, 31],⟨areaIndex (0,5,8),true,(16787/125000)⟩⟩, .regular ⟨.polynomial 64,[54, 279, 292, 6, 29],⟨areaIndex (4,5,8),true,(27847/200000)⟩⟩,
   .regular ⟨.polynomial 69,[295, 281, 9, 284, 44],⟨areaIndex (2,7,9),true,(23269/250000)⟩⟩, .regular ⟨.polynomial 15,[302, 313, 11, 319, 301, 2, 47],⟨areaIndex (0,2,8),true,(60971/250000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 305, 314, 5, 320, 58, 279],⟨areaIndex (3,7,8),true,(28891/200000)⟩⟩, .regular ⟨.polynomial 50,[315, 301, 282, 20, 8, 303, 53],⟨areaIndex (0,7,9),true,(91073/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(91073/500000)⟩, ⟨areaIndex (3,7,8),true,(28891/200000)⟩, ⟨areaIndex (0,2,8),true,(60971/250000)⟩,
   ⟨areaIndex (2,7,9),true,(23269/250000)⟩, ⟨areaIndex (4,5,8),true,(27847/200000)⟩, ⟨areaIndex (0,5,8),true,(16787/125000)⟩,
   ⟨areaIndex (0,2,5),true,(7683/40000)⟩, ⟨areaIndex (1,3,4),true,(170059/500000)⟩, ⟨areaIndex (3,4,7),true,(148539/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(185727/1000000)⟩, ⟨areaIndex (0,1,8),true,(150957/1000000)⟩, ⟨areaIndex (4,8,9),true,(81251/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[7, 297, 24, 47, 307, 305, 46],⟨areaIndex (1,3,8),true,(60883/250000)⟩⟩, .regular ⟨.polynomial 52,[17, 5, 306, 308, 48, 25, 275],⟨areaIndex (2,4,8),true,(181427/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 288, 306, 7, 21, 299, 45],⟨areaIndex (3,5,8),true,(129811/500000)⟩⟩, .regular ⟨.polynomial 65,[24, 288, 307, 20, 22, 16, 232],⟨areaIndex (0,2,7),true,(292599/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 289, 313, 7, 51, 26, 230],⟨areaIndex (1,7,9),true,(41259/250000)⟩⟩, .regular ⟨.polynomial 24,[15, 327, 4],⟨areaIndex (0,1,3),true,(487489/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 8, 328],⟨areaIndex (2,3,8),false,(258069/500000)⟩⟩, .regular ⟨.polynomial 66,[283, 24, 297],⟨areaIndex (0,3,5),true,(61941/250000)⟩⟩,
   .regular ⟨.polynomial 26,[330, 324, 9],⟨areaIndex (0,3,7),true,(66091/200000)⟩⟩, .regular ⟨.polynomial 54,[313, 309, 17],⟨areaIndex (2,3,4),true,(334539/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[236, 314, 24],⟨areaIndex (3,5,7),false,(488781/1000000)⟩⟩, .regular ⟨.polynomial 70,[311, 14, 299],⟨areaIndex (2,4,9),true,(69769/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(69769/250000)⟩, ⟨areaIndex (3,5,7),false,(488781/1000000)⟩, ⟨areaIndex (2,3,4),true,(334539/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66091/200000)⟩, ⟨areaIndex (0,3,5),true,(61941/250000)⟩, ⟨areaIndex (2,3,8),false,(258069/500000)⟩,
   ⟨areaIndex (0,1,3),true,(487489/1000000)⟩, ⟨areaIndex (1,7,9),true,(41259/250000)⟩, ⟨areaIndex (0,2,7),true,(292599/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(129811/500000)⟩, ⟨areaIndex (2,4,8),true,(181427/1000000)⟩, ⟨areaIndex (1,3,8),true,(60883/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[13, 34, 295],⟨areaIndex (3,8,9),true,(353417/1000000)⟩⟩, .regular ⟨.polynomial 67,[26],⟨areaIndex (4,5,9),false,(1021/1600)⟩⟩,
   .regular ⟨.polynomial 36,[30],⟨areaIndex (1,2,5),true,(43613/125000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(665461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[297, 323, 51, 26, 12, 39, 316],⟨areaIndex (2,7,8),true,(70177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[298, 324, 52, 27, 8, 325, 25],⟨areaIndex (3,7,8),true,(72883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[298, 322, 9, 14, 298],⟨areaIndex (0,2,7),false,(429567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[299, 323, 10, 15, 25, 245],⟨areaIndex (2,5,7),false,(435809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[300, 324, 11, 16, 345, 10],⟨areaIndex (3,4,7),true,(37233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[301, 325, 12, 17, 13, 326],⟨areaIndex (3,5,7),true,(13903/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[49, 4, 338, 344, 16, 50],⟨areaIndex (0,1,8),true,(152559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[50, 5, 339, 345, 344, 23],⟨areaIndex (0,8,9),true,(186297/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(186297/1000000)⟩, ⟨areaIndex (0,1,8),true,(152559/1000000)⟩, ⟨areaIndex (3,5,7),true,(13903/40000)⟩,
   ⟨areaIndex (3,4,7),true,(37233/250000)⟩, ⟨areaIndex (2,5,7),false,(435809/1000000)⟩, ⟨areaIndex (0,2,7),false,(429567/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(72883/500000)⟩, ⟨areaIndex (2,7,8),true,(70177/500000)⟩, ⟨areaIndex (2,4,5),false,(665461/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(43613/125000)⟩, ⟨areaIndex (4,5,9),false,(1021/1600)⟩, ⟨areaIndex (3,8,9),true,(353417/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[51, 6, 340, 346, 5, 328],⟨areaIndex (2,7,8),false,(227113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[301, 47, 25, 16, 345, 319, 37],⟨areaIndex (4,5,7),true,(230441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[302, 13, 2, 348, 351, 345],⟨areaIndex (0,4,8),true,(126317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[303, 14, 3, 349, 305, 295],⟨areaIndex (2,8,9),false,(168331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[304, 15, 4, 350, 304],⟨areaIndex (3,8,9),false,(123299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[304, 317, 29, 47, 350, 320],⟨areaIndex (3,7,9),true,(58059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[303, 0, 25, 338, 337, 54, 41],⟨areaIndex (4,7,8),true,(139741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[303, 35, 56, 338, 47, 21, 336],⟨areaIndex (2,3,8),true,(402827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[304, 36, 57, 339, 343, 20, 45],⟨areaIndex (2,8,9),true,(44301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[259, 11, 47, 337, 364, 27, 363],⟨areaIndex (0,1,7),true,(4689/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[260, 12, 48, 338, 314, 26],⟨areaIndex (0,3,7),false,(27143/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[261, 32, 332, 3, 51, 20],⟨areaIndex (1,2,8),true,(95367/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(95367/500000)⟩, ⟨areaIndex (0,3,7),false,(27143/62500)⟩, ⟨areaIndex (0,1,7),true,(4689/20000)⟩,
   ⟨areaIndex (2,8,9),true,(44301/250000)⟩, ⟨areaIndex (2,3,8),true,(402827/1000000)⟩, ⟨areaIndex (4,7,8),true,(139741/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(58059/500000)⟩, ⟨areaIndex (3,8,9),false,(123299/250000)⟩, ⟨areaIndex (2,8,9),false,(168331/500000)⟩,
   ⟨areaIndex (0,4,8),true,(126317/1000000)⟩, ⟨areaIndex (4,5,7),true,(230441/1000000)⟩, ⟨areaIndex (2,7,8),false,(227113/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[262, 33, 333, 4, 21, 345],⟨areaIndex (1,5,8),true,(92359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 323, 20, 334, 27, 331, 16],⟨areaIndex (3,4,8),true,(156479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 321, 8, 20, 54, 2, 349],⟨areaIndex (1,2,7),true,(32853/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[25, 324, 327, 13, 27, 52],⟨areaIndex (2,7,9),true,(93411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[26, 325, 328, 14, 331, 330],⟨areaIndex (3,7,9),true,(23273/200000)⟩⟩, .regular ⟨.polynomial 39,[357, 24],⟨areaIndex (0,2,3),true,(185051/250000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 364, 41],⟨areaIndex (0,1,3),true,(489091/1000000)⟩⟩, .regular ⟨.polynomial 40,[365, 359, 25],⟨areaIndex (0,3,7),true,(165883/500000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 360, 13],⟨areaIndex (0,4,7),true,(179529/500000)⟩⟩, .regular ⟨.polynomial 59,[50, 21, 329],⟨areaIndex (0,5,9),true,(413593/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 354, 350],⟨areaIndex (1,2,3),true,(70053/200000)⟩⟩, .regular ⟨.polynomial 0,[351, 347, 26],⟨areaIndex (2,3,4),true,(83733/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83733/250000)⟩, ⟨areaIndex (1,2,3),true,(70053/200000)⟩, ⟨areaIndex (0,5,9),true,(413593/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(179529/500000)⟩, ⟨areaIndex (0,3,7),true,(165883/500000)⟩, ⟨areaIndex (0,1,3),true,(489091/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(185051/250000)⟩, ⟨areaIndex (3,7,9),true,(23273/200000)⟩, ⟨areaIndex (2,7,9),true,(93411/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(32853/200000)⟩, ⟨areaIndex (3,4,8),true,(156479/1000000)⟩, ⟨areaIndex (1,5,8),true,(92359/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 71,[348, 8, 336],⟨areaIndex (2,4,9),true,(279411/1000000)⟩⟩, .regular ⟨.polynomial 42,[346, 32, 335],⟨areaIndex (2,5,7),true,(163177/500000)⟩⟩,
   .regular ⟨.polynomial 60,[347, 17, 334],⟨areaIndex (2,5,9),true,(90801/250000)⟩⟩, .regular ⟨.polynomial 43,[33, 10, 334],⟨areaIndex (3,8,9),true,(355131/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 340, 337],⟨areaIndex (4,5,9),true,(416441/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 341, 336],⟨areaIndex (4,8,9),true,(325741/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 370, 20, 376, 19],⟨areaIndex (0,1,8),true,(154941/1000000)⟩⟩, .regular ⟨.polynomial 6,[377, 55, 376, 371, 20],⟨areaIndex (0,8,9),true,(187621/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[381, 360, 12, 8, 336],⟨areaIndex (3,4,7),true,(149599/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 351, 366, 9, 283],⟨areaIndex (1,3,4),true,(85371/250000)⟩⟩,
   .regular ⟨.polynomial 68,[388, 7, 12, 43, 328],⟨areaIndex (0,2,5),true,(98069/500000)⟩⟩, .regular ⟨.polynomial 63,[61, 345, 375, 356, 34],⟨areaIndex (0,5,8),true,(137949/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(137949/1000000)⟩, ⟨areaIndex (0,2,5),true,(98069/500000)⟩, ⟨areaIndex (1,3,4),true,(85371/250000)⟩,
   ⟨areaIndex (3,4,7),true,(149599/1000000)⟩, ⟨areaIndex (0,8,9),true,(187621/1000000)⟩, ⟨areaIndex (0,1,8),true,(154941/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(325741/1000000)⟩, ⟨areaIndex (4,5,9),true,(416441/1000000)⟩, ⟨areaIndex (3,8,9),true,(355131/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(90801/250000)⟩, ⟨areaIndex (2,5,7),true,(163177/500000)⟩, ⟨areaIndex (2,4,9),true,(279411/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[58, 344, 357, 6, 32],⟨areaIndex (4,5,8),true,(1401/10000)⟩⟩, .regular ⟨.polynomial 69,[12, 346, 10, 349, 47],⟨areaIndex (2,7,9),true,(46827/500000)⟩⟩,
   .regular ⟨.polynomial 15,[367, 378, 12, 384, 366, 2, 51],⟨areaIndex (0,2,8),true,(245787/1000000)⟩⟩, .regular ⟨.polynomial 50,[379, 365, 346, 21, 7, 367, 56],⟨areaIndex (0,7,9),true,(2874/15625)⟩⟩,
   .regular ⟨.polynomial 20,[6, 361, 26, 49, 371, 369, 48],⟨areaIndex (1,3,8),true,(245409/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 4, 370, 372, 50, 27, 339],⟨areaIndex (2,4,8),true,(182611/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 352, 370, 6, 22, 363, 47],⟨areaIndex (3,5,8),true,(261943/1000000)⟩⟩, .regular ⟨.polynomial 65,[25, 352, 371, 21, 23, 16, 296],⟨areaIndex (0,2,7),true,(294891/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 353, 377, 6, 53, 27, 294],⟨areaIndex (1,7,9),true,(166121/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 391, 4],⟨areaIndex (0,1,3),true,(9867/20000)⟩⟩,
   .regular ⟨.polynomial 72,[350, 26, 374],⟨areaIndex (0,2,7),false,(13383/31250)⟩⟩, .regular ⟨.polynomial 25,[8, 393, 39],⟨areaIndex (0,2,3),true,(370807/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(370807/500000)⟩, ⟨areaIndex (0,2,7),false,(13383/31250)⟩, ⟨areaIndex (0,1,3),true,(9867/20000)⟩,
   ⟨areaIndex (1,7,9),true,(166121/1000000)⟩, ⟨areaIndex (0,2,7),true,(294891/1000000)⟩, ⟨areaIndex (3,5,8),true,(261943/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(182611/1000000)⟩, ⟨areaIndex (1,3,8),true,(245409/1000000)⟩, ⟨areaIndex (0,7,9),true,(2874/15625)⟩,
   ⟨areaIndex (0,2,8),true,(245787/1000000)⟩, ⟨areaIndex (2,7,9),true,(46827/500000)⟩, ⟨areaIndex (4,5,8),true,(1401/10000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[352, 9, 394],⟨areaIndex (2,3,8),false,(102847/200000)⟩⟩, .regular ⟨.polynomial 66,[349, 27, 363],⟨areaIndex (0,3,5),true,(127793/500000)⟩⟩,
   .regular ⟨.polynomial 54,[378, 374, 17],⟨areaIndex (2,3,4),true,(335599/1000000)⟩⟩, .regular ⟨.polynomial 55,[301, 379, 25],⟨areaIndex (3,5,7),false,(243823/500000)⟩⟩,
   .regular ⟨.polynomial 70,[376, 14, 364],⟨areaIndex (2,4,9),true,(139827/500000)⟩⟩, .regular ⟨.polynomial 67,[26],⟨areaIndex (4,5,9),false,(159199/250000)⟩⟩,
   .regular ⟨.polynomial 36,[31],⟨areaIndex (1,2,5),true,(70053/200000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(664401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[361, 387, 53, 25, 8, 33, 5],⟨areaIndex (2,3,8),true,(404203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[362, 388, 54, 26, 13, 42, 381],⟨areaIndex (2,7,8),true,(35277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[363, 389, 55, 27, 38, 390, 25],⟨areaIndex (3,7,8),true,(29329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[363, 387, 39, 15, 24, 309],⟨areaIndex (2,5,7),false,(108493/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(108493/250000)⟩, ⟨areaIndex (3,7,8),true,(29329/200000)⟩, ⟨areaIndex (2,7,8),true,(35277/250000)⟩,
   ⟨areaIndex (2,3,8),true,(404203/1000000)⟩, ⟨areaIndex (2,4,5),false,(664401/1000000)⟩, ⟨areaIndex (1,2,5),true,(70053/200000)⟩,
   ⟨areaIndex (4,5,9),false,(159199/250000)⟩, ⟨areaIndex (2,4,9),true,(139827/500000)⟩, ⟨areaIndex (3,5,7),false,(243823/500000)⟩,
   ⟨areaIndex (2,3,4),true,(335599/1000000)⟩, ⟨areaIndex (0,3,5),true,(127793/500000)⟩, ⟨areaIndex (2,3,8),false,(102847/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[364, 388, 40, 16, 409, 9],⟨areaIndex (3,4,7),true,(74929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[365, 389, 41, 17, 11, 390],⟨areaIndex (3,5,7),true,(349699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[51, 3, 402, 408, 16, 52],⟨areaIndex (0,1,8),true,(155853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[52, 4, 403, 409, 408, 23],⟨areaIndex (0,8,9),true,(47001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[53, 5, 404, 410, 17, 392],⟨areaIndex (2,7,8),false,(8997/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[365, 48, 25, 45, 409, 383, 36],⟨areaIndex (4,5,7),true,(231909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[366, 38, 2, 412, 415, 409],⟨areaIndex (0,4,8),true,(126709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[367, 39, 3, 413, 369, 359],⟨areaIndex (2,8,9),false,(336547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[368, 40, 4, 414, 368],⟨areaIndex (3,8,9),false,(491489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[368, 381, 29, 48, 414, 384],⟨areaIndex (3,7,9),true,(116507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[367, 0, 25, 402, 401, 56, 40],⟨areaIndex (4,7,8),true,(14019/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[367, 34, 58, 402, 406, 18, 44],⟨areaIndex (2,8,9),true,(178077/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(178077/1000000)⟩, ⟨areaIndex (4,7,8),true,(14019/100000)⟩, ⟨areaIndex (3,7,9),true,(116507/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(491489/1000000)⟩, ⟨areaIndex (2,8,9),false,(336547/1000000)⟩, ⟨areaIndex (0,4,8),true,(126709/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(231909/1000000)⟩, ⟨areaIndex (2,7,8),false,(8997/40000)⟩, ⟨areaIndex (0,8,9),true,(47001/250000)⟩,
   ⟨areaIndex (0,1,8),true,(155853/1000000)⟩, ⟨areaIndex (3,5,7),true,(349699/1000000)⟩, ⟨areaIndex (3,4,7),true,(74929/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[322, 10, 46, 400, 427, 26, 426],⟨areaIndex (0,1,7),true,(59263/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[323, 11, 47, 401, 377, 23],⟨areaIndex (0,3,7),false,(216209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[324, 31, 395, 17, 51, 19],⟨areaIndex (1,2,8),true,(192009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[325, 32, 396, 18, 20, 408],⟨areaIndex (1,5,8),true,(46501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 386, 18, 397, 25, 394, 15],⟨areaIndex (3,4,8),true,(157173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 384, 7, 18, 54, 2, 412],⟨areaIndex (1,2,7),true,(165149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[24, 387, 390, 12, 25, 51],⟨areaIndex (2,7,9),true,(18777/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[25, 388, 391, 13, 394, 393],⟨areaIndex (3,7,9),true,(1822/15625)⟩⟩,
   .regular ⟨.polynomial 57,[17, 426, 39],⟨areaIndex (0,1,3),true,(247131/500000)⟩⟩, .regular ⟨.polynomial 73,[42, 427, 24],⟨areaIndex (0,2,3),true,(74299/100000)⟩⟩,
   .regular ⟨.polynomial 40,[428, 422, 23],⟨areaIndex (0,3,7),true,(66529/200000)⟩⟩, .regular ⟨.polynomial 58,[16, 423, 12],⟨areaIndex (0,4,7),true,(359899/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(359899/1000000)⟩, ⟨areaIndex (0,3,7),true,(66529/200000)⟩, ⟨areaIndex (0,2,3),true,(74299/100000)⟩,
   ⟨areaIndex (0,1,3),true,(247131/500000)⟩, ⟨areaIndex (3,7,9),true,(1822/15625)⟩, ⟨areaIndex (2,7,9),true,(18777/200000)⟩,
   ⟨areaIndex (1,2,7),true,(165149/1000000)⟩, ⟨areaIndex (3,4,8),true,(157173/1000000)⟩, ⟨areaIndex (1,5,8),true,(46501/250000)⟩,
   ⟨areaIndex (1,2,8),true,(192009/1000000)⟩, ⟨areaIndex (0,3,7),false,(216209/500000)⟩, ⟨areaIndex (0,1,7),true,(59263/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 59,[48, 20, 392],⟨areaIndex (0,5,9),true,(418953/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 417, 413],⟨areaIndex (1,2,3),true,(351149/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[414, 410, 25],⟨areaIndex (2,3,4),true,(167929/500000)⟩⟩, .regular ⟨.polynomial 71,[411, 8, 399],⟨areaIndex (2,4,9),true,(55977/200000)⟩⟩,
   .regular ⟨.polynomial 42,[409, 30, 398],⟨areaIndex (2,5,7),true,(81777/250000)⟩⟩, .regular ⟨.polynomial 60,[410, 17, 397],⟨areaIndex (2,5,9),true,(364077/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 10, 397],⟨areaIndex (3,8,9),true,(356253/1000000)⟩⟩, .regular ⟨.polynomial 2,[25, 403, 400],⟨areaIndex (4,5,9),true,(417909/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 404, 399],⟨areaIndex (4,8,9),true,(32619/100000)⟩⟩, .regular ⟨.polynomial 61,[12, 433, 20, 439, 19],⟨areaIndex (0,1,8),true,(157283/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[440, 54, 439, 434, 20],⟨areaIndex (0,8,9),true,(188817/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 413, 428, 8, 345],⟨areaIndex (1,3,4),true,(342419/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(342419/1000000)⟩, ⟨areaIndex (0,8,9),true,(188817/1000000)⟩, ⟨areaIndex (0,1,8),true,(157283/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(32619/100000)⟩, ⟨areaIndex (4,5,9),true,(417909/1000000)⟩, ⟨areaIndex (3,8,9),true,(356253/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(364077/1000000)⟩, ⟨areaIndex (2,5,7),true,(81777/250000)⟩, ⟨areaIndex (2,4,9),true,(55977/200000)⟩,
   ⟨areaIndex (2,3,4),true,(167929/500000)⟩, ⟨areaIndex (1,2,3),true,(351149/1000000)⟩, ⟨areaIndex (0,5,9),true,(418953/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 68,[450, 6, 11, 41, 390],⟨areaIndex (0,2,5),true,(39783/200000)⟩⟩, .regular ⟨.polynomial 74,[14, 421, 13, 425, 50],⟨areaIndex (3,4,7),true,(18799/125000)⟩⟩,
   .regular ⟨.polynomial 63,[59, 408, 438, 419, 33],⟨areaIndex (0,5,8),true,(70039/500000)⟩⟩, .regular ⟨.polynomial 64,[57, 407, 420, 6, 31],⟨areaIndex (4,5,8),true,(140599/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 409, 10, 412, 46],⟨areaIndex (2,7,9),true,(47023/500000)⟩⟩, .regular ⟨.polynomial 75,[410, 450, 413, 51, 9, 18, 401],⟨areaIndex (4,5,7),true,(9283/40000)⟩⟩,
   .regular ⟨.polynomial 15,[431, 442, 13, 448, 430, 3, 50],⟨areaIndex (0,2,8),true,(246909/1000000)⟩⟩, .regular ⟨.polynomial 50,[443, 429, 410, 21, 8, 431, 54],⟨areaIndex (0,7,9),true,(185337/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 425, 27, 49, 435, 433, 48],⟨areaIndex (1,3,8),true,(123309/500000)⟩⟩, .regular ⟨.polynomial 52,[19, 5, 434, 436, 50, 28, 403],⟨areaIndex (2,4,8),true,(91687/500000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 416, 434, 7, 23, 427, 59],⟨areaIndex (3,5,8),true,(66001/250000)⟩⟩, .regular ⟨.polynomial 23,[21, 416, 440, 6, 52, 27, 357],⟨areaIndex (1,7,9),true,(83419/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(83419/500000)⟩, ⟨areaIndex (3,5,8),true,(66001/250000)⟩, ⟨areaIndex (2,4,8),true,(91687/500000)⟩,
   ⟨areaIndex (1,3,8),true,(123309/500000)⟩, ⟨areaIndex (0,7,9),true,(185337/1000000)⟩, ⟨areaIndex (0,2,8),true,(246909/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9283/40000)⟩, ⟨areaIndex (2,7,9),true,(47023/500000)⟩, ⟨areaIndex (4,5,8),true,(140599/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(70039/500000)⟩, ⟨areaIndex (3,4,7),true,(18799/125000)⟩, ⟨areaIndex (0,2,5),true,(39783/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 76,[26, 415, 436, 13, 25, 36, 39],⟨areaIndex (0,2,7),true,(296841/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 455, 4],⟨areaIndex (0,1,3),true,(496901/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[414, 27, 438],⟨areaIndex (0,2,7),false,(427377/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 457, 54],⟨areaIndex (0,2,3),true,(46507/62500)⟩⟩,
   .regular ⟨.polynomial 25,[416, 9, 458],⟨areaIndex (2,3,8),false,(513113/1000000)⟩⟩, .regular ⟨.polynomial 66,[413, 28, 427],⟨areaIndex (0,3,5),true,(130473/500000)⟩⟩,
   .regular ⟨.polynomial 54,[442, 438, 16],⟨areaIndex (2,3,4),true,(42049/125000)⟩⟩, .regular ⟨.polynomial 55,[365, 443, 26],⟨areaIndex (3,5,7),false,(121723/250000)⟩⟩,
   .regular ⟨.polynomial 70,[440, 15, 428],⟨areaIndex (2,4,9),true,(140023/500000)⟩⟩, .regular ⟨.polynomial 32,[15, 429, 426],⟨areaIndex (4,5,9),true,(16723/40000)⟩⟩,
   .regular ⟨.polynomial 67,[28],⟨areaIndex (4,5,9),false,(635923/1000000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (1,2,5),true,(351149/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(351149/1000000)⟩, ⟨areaIndex (4,5,9),false,(635923/1000000)⟩, ⟨areaIndex (4,5,9),true,(16723/40000)⟩,
   ⟨areaIndex (2,4,9),true,(140023/500000)⟩, ⟨areaIndex (3,5,7),false,(121723/250000)⟩, ⟨areaIndex (2,3,4),true,(42049/125000)⟩,
   ⟨areaIndex (0,3,5),true,(130473/500000)⟩, ⟨areaIndex (2,3,8),false,(513113/1000000)⟩, ⟨areaIndex (0,2,3),true,(46507/62500)⟩,
   ⟨areaIndex (0,2,7),false,(427377/1000000)⟩, ⟨areaIndex (0,1,3),true,(496901/1000000)⟩, ⟨areaIndex (0,2,7),true,(296841/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(82951/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[426, 452, 54, 27, 9, 35, 6],⟨areaIndex (2,3,8),true,(4053/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[427, 453, 55, 28, 13, 44, 446],⟨areaIndex (2,7,8),true,(28333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[428, 454, 56, 29, 40, 455, 25],⟨areaIndex (3,7,8),true,(4601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[428, 452, 41, 15, 27, 374],⟨areaIndex (2,5,7),false,(216367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[429, 453, 42, 16, 474, 10],⟨areaIndex (3,4,7),true,(150513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[430, 454, 43, 17, 12, 455],⟨areaIndex (3,5,7),true,(10973/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[53, 3, 467, 473, 17, 54],⟨areaIndex (0,1,8),true,(157851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[54, 4, 468, 474, 473, 24],⟨areaIndex (0,8,9),true,(94559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[55, 5, 469, 475, 18, 457],⟨areaIndex (2,7,8),false,(27943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[430, 50, 26, 47, 474, 448, 12],⟨areaIndex (4,5,7),true,(232981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[431, 40, 2, 477, 480, 474],⟨areaIndex (0,4,8),true,(31741/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(31741/250000)⟩, ⟨areaIndex (4,5,7),true,(232981/1000000)⟩, ⟨areaIndex (2,7,8),false,(27943/125000)⟩,
   ⟨areaIndex (0,8,9),true,(94559/500000)⟩, ⟨areaIndex (0,1,8),true,(157851/1000000)⟩, ⟨areaIndex (3,5,7),true,(10973/31250)⟩,
   ⟨areaIndex (3,4,7),true,(150513/1000000)⟩, ⟨areaIndex (2,5,7),false,(216367/500000)⟩, ⟨areaIndex (3,7,8),true,(4601/31250)⟩,
   ⟨areaIndex (2,7,8),true,(28333/200000)⟩, ⟨areaIndex (2,3,8),true,(4053/10000)⟩, ⟨areaIndex (2,4,5),false,(82951/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[432, 41, 3, 478, 434, 424],⟨areaIndex (2,8,9),false,(42059/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[433, 42, 4, 479, 433],⟨areaIndex (3,8,9),false,(3923/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[433, 446, 30, 50, 479, 449],⟨areaIndex (3,7,9),true,(116813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[432, 0, 27, 467, 466, 58, 42],⟨areaIndex (4,7,8),true,(17561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[432, 36, 60, 467, 471, 19, 46],⟨areaIndex (2,8,9),true,(2233/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[387, 10, 48, 465, 492, 27, 491],⟨areaIndex (0,1,7),true,(119333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[388, 11, 49, 466, 442, 24],⟨areaIndex (0,3,7),false,(10779/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[389, 32, 460, 17, 53, 19],⟨areaIndex (1,2,8),true,(192919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[390, 33, 461, 18, 20, 473],⟨areaIndex (1,5,8),true,(187057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 451, 18, 462, 26, 459, 15],⟨areaIndex (3,4,8),true,(39417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 449, 7, 18, 56, 2, 477],⟨areaIndex (1,2,7),true,(518/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[24, 452, 455, 12, 26, 53],⟨areaIndex (2,7,9),true,(94199/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94199/1000000)⟩, ⟨areaIndex (1,2,7),true,(518/3125)⟩, ⟨areaIndex (3,4,8),true,(39417/250000)⟩,
   ⟨areaIndex (1,5,8),true,(187057/1000000)⟩, ⟨areaIndex (1,2,8),true,(192919/1000000)⟩, ⟨areaIndex (0,3,7),false,(10779/25000)⟩,
   ⟨areaIndex (0,1,7),true,(119333/500000)⟩, ⟨areaIndex (2,8,9),true,(2233/12500)⟩, ⟨areaIndex (4,7,8),true,(17561/125000)⟩,
   ⟨areaIndex (3,7,9),true,(116813/1000000)⟩, ⟨areaIndex (3,8,9),false,(3923/8000)⟩, ⟨areaIndex (2,8,9),false,(42059/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[16, 490, 39],⟨areaIndex (0,1,3),true,(497469/1000000)⟩⟩, .regular ⟨.polynomial 73,[42, 491, 23],⟨areaIndex (0,2,3),true,(745209/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[492, 486, 22],⟨areaIndex (0,3,7),true,(20827/62500)⟩⟩, .regular ⟨.polynomial 58,[15, 487, 11],⟨areaIndex (0,4,7),true,(90113/250000)⟩⟩,
   .regular ⟨.polynomial 59,[49, 19, 456],⟨areaIndex (0,5,9),true,(105549/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 481, 477],⟨areaIndex (1,2,3),true,(4397/12500)⟩⟩,
   .regular ⟨.polynomial 0,[478, 474, 24],⟨areaIndex (2,3,4),true,(336513/1000000)⟩⟩, .regular ⟨.polynomial 71,[475, 7, 463],⟨areaIndex (2,4,9),true,(280199/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[473, 29, 462],⟨areaIndex (2,5,7),true,(65533/200000)⟩⟩, .regular ⟨.polynomial 60,[474, 16, 461],⟨areaIndex (2,5,9),true,(2279/6250)⟩⟩,
   .regular ⟨.polynomial 43,[30, 19, 461],⟨areaIndex (3,8,9),true,(71409/200000)⟩⟩, .regular ⟨.polynomial 2,[24, 467, 464],⟨areaIndex (4,5,9),true,(418981/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(418981/1000000)⟩, ⟨areaIndex (3,8,9),true,(71409/200000)⟩, ⟨areaIndex (2,5,9),true,(2279/6250)⟩,
   ⟨areaIndex (2,5,7),true,(65533/200000)⟩, ⟨areaIndex (2,4,9),true,(280199/1000000)⟩, ⟨areaIndex (2,3,4),true,(336513/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4397/12500)⟩, ⟨areaIndex (0,5,9),true,(105549/250000)⟩, ⟨areaIndex (0,4,7),true,(90113/250000)⟩,
   ⟨areaIndex (0,3,7),true,(20827/62500)⟩, ⟨areaIndex (0,2,3),true,(745209/1000000)⟩, ⟨areaIndex (0,1,3),true,(497469/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[20, 468, 463],⟨areaIndex (4,8,9),true,(40811/125000)⟩⟩, .regular ⟨.polynomial 61,[12, 497, 19, 503, 18],⟨areaIndex (0,1,8),true,(79391/500000)⟩⟩,
   .regular ⟨.polynomial 6,[504, 54, 503, 498, 19],⟨areaIndex (0,8,9),true,(18967/100000)⟩⟩, .regular ⟨.polynomial 62,[9, 477, 492, 8, 409],⟨areaIndex (1,3,4),true,(343079/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[514, 6, 11, 40, 454],⟨areaIndex (0,2,5),true,(40127/200000)⟩⟩, .regular ⟨.polynomial 74,[14, 485, 13, 489, 50],⟨areaIndex (3,4,7),true,(3019/20000)⟩⟩,
   .regular ⟨.polynomial 63,[59, 472, 502, 483, 32],⟨areaIndex (0,5,8),true,(14141/100000)⟩⟩, .regular ⟨.polynomial 64,[57, 471, 484, 6, 30],⟨areaIndex (4,5,8),true,(35231/250000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 473, 10, 476, 45],⟨areaIndex (2,7,9),true,(94303/1000000)⟩⟩, .regular ⟨.polynomial 75,[474, 514, 477, 51, 9, 18, 465],⟨areaIndex (4,5,7),true,(233501/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[495, 506, 13, 512, 494, 3, 50],⟨areaIndex (0,2,8),true,(61913/250000)⟩⟩, .regular ⟨.polynomial 50,[507, 493, 474, 21, 8, 495, 54],⟨areaIndex (0,7,9),true,(186299/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(186299/1000000)⟩, ⟨areaIndex (0,2,8),true,(61913/250000)⟩, ⟨areaIndex (4,5,7),true,(233501/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(94303/1000000)⟩, ⟨areaIndex (4,5,8),true,(35231/250000)⟩, ⟨areaIndex (0,5,8),true,(14141/100000)⟩,
   ⟨areaIndex (3,4,7),true,(3019/20000)⟩, ⟨areaIndex (0,2,5),true,(40127/200000)⟩, ⟨areaIndex (1,3,4),true,(343079/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(18967/100000)⟩, ⟨areaIndex (0,1,8),true,(79391/500000)⟩, ⟨areaIndex (4,8,9),true,(40811/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 20,[8, 489, 26, 48, 499, 497, 47],⟨areaIndex (1,3,8),true,(61869/250000)⟩⟩, .regular ⟨.polynomial 52,[19, 5, 498, 500, 49, 27, 467],⟨areaIndex (2,4,8),true,(183893/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 480, 498, 7, 23, 491, 59],⟨areaIndex (3,5,8),true,(265447/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 480, 504, 6, 51, 36, 421],⟨areaIndex (1,7,9),true,(5229/31250)⟩⟩,
   .regular ⟨.polynomial 76,[26, 479, 500, 13, 25, 35, 38],⟨areaIndex (0,2,7),true,(149347/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 519, 4],⟨areaIndex (0,1,3),true,(249629/500000)⟩⟩,
   .regular ⟨.polynomial 72,[478, 27, 502],⟨areaIndex (0,2,7),false,(42679/100000)⟩⟩, .regular ⟨.polynomial 25,[8, 521, 53],⟨areaIndex (0,2,3),true,(23311/31250)⟩⟩,
   .regular ⟨.polynomial 25,[480, 9, 522],⟨areaIndex (2,3,8),false,(51237/100000)⟩⟩, .regular ⟨.polynomial 66,[477, 28, 491],⟨areaIndex (0,3,5),true,(264189/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[506, 502, 16],⟨areaIndex (2,3,4),true,(6739/20000)⟩⟩, .regular ⟨.polynomial 55,[429, 507, 26],⟨areaIndex (3,5,7),false,(97267/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(97267/200000)⟩, ⟨areaIndex (2,3,4),true,(6739/20000)⟩, ⟨areaIndex (0,3,5),true,(264189/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(51237/100000)⟩, ⟨areaIndex (0,2,3),true,(23311/31250)⟩, ⟨areaIndex (0,2,7),false,(42679/100000)⟩,
   ⟨areaIndex (0,1,3),true,(249629/500000)⟩, ⟨areaIndex (0,2,7),true,(149347/500000)⟩, ⟨areaIndex (1,7,9),true,(5229/31250)⟩,
   ⟨areaIndex (3,5,8),true,(265447/1000000)⟩, ⟨areaIndex (2,4,8),true,(183893/1000000)⟩, ⟨areaIndex (1,3,8),true,(61869/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 70,[504, 15, 492],⟨areaIndex (2,4,9),true,(280303/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 493, 490],⟨areaIndex (4,5,9),true,(419501/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[28],⟨areaIndex (4,5,9),false,(3971/6250)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (1,2,5),true,(4397/12500)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(13261/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[490, 516, 53, 27, 9, 35, 6],⟨areaIndex (2,3,8),true,(406083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[491, 517, 54, 28, 13, 43, 510],⟨areaIndex (2,7,8),true,(142129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[492, 518, 55, 29, 40, 519, 25],⟨areaIndex (3,7,8),true,(147629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[492, 516, 41, 15, 27, 438],⟨areaIndex (2,5,7),false,(431923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[493, 517, 42, 16, 538, 10],⟨areaIndex (3,4,7),true,(150963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[494, 518, 43, 17, 12, 519],⟨areaIndex (3,5,7),true,(352059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[52, 3, 531, 537, 17, 53],⟨areaIndex (0,1,8),true,(2487/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2487/15625)⟩, ⟨areaIndex (3,5,7),true,(352059/1000000)⟩, ⟨areaIndex (3,4,7),true,(150963/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(431923/1000000)⟩, ⟨areaIndex (3,7,8),true,(147629/1000000)⟩, ⟨areaIndex (2,7,8),true,(142129/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(406083/1000000)⟩, ⟨areaIndex (2,4,5),false,(13261/20000)⟩, ⟨areaIndex (1,2,5),true,(4397/12500)⟩,
   ⟨areaIndex (4,5,9),false,(3971/6250)⟩, ⟨areaIndex (4,5,9),true,(419501/1000000)⟩, ⟨areaIndex (2,4,9),true,(280303/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[53, 4, 532, 538, 537, 24],⟨areaIndex (0,8,9),true,(94939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[54, 5, 533, 539, 18, 521],⟨areaIndex (2,7,8),false,(27827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[494, 59, 26, 47, 496, 486],⟨areaIndex (2,7,9),false,(106593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[495, 60, 27, 48, 539, 513, 13],⟨areaIndex (4,5,7),true,(233843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[496, 41, 3, 542, 545, 539],⟨areaIndex (0,4,8),true,(127139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[497, 42, 4, 543, 499, 489],⟨areaIndex (2,8,9),false,(16821/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[498, 43, 5, 544, 498],⟨areaIndex (3,8,9),false,(97923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[498, 511, 31, 51, 544, 514],⟨areaIndex (3,7,9),true,(58511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[497, 0, 28, 532, 531, 58, 43],⟨areaIndex (4,7,8),true,(17587/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[497, 37, 60, 532, 536, 20, 47],⟨areaIndex (2,8,9),true,(22383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[452, 11, 49, 530, 557, 28, 556],⟨areaIndex (0,1,7),true,(47953/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[453, 12, 50, 531, 507, 25],⟨areaIndex (0,3,7),false,(430303/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(430303/1000000)⟩, ⟨areaIndex (0,1,7),true,(47953/200000)⟩, ⟨areaIndex (2,8,9),true,(22383/125000)⟩,
   ⟨areaIndex (4,7,8),true,(17587/125000)⟩, ⟨areaIndex (3,7,9),true,(58511/500000)⟩, ⟨areaIndex (3,8,9),false,(97923/200000)⟩,
   ⟨areaIndex (2,8,9),false,(16821/50000)⟩, ⟨areaIndex (0,4,8),true,(127139/1000000)⟩, ⟨areaIndex (4,5,7),true,(233843/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(106593/500000)⟩, ⟨areaIndex (2,7,8),false,(27827/125000)⟩, ⟨areaIndex (0,8,9),true,(94939/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[454, 33, 525, 18, 54, 20],⟨areaIndex (1,2,8),true,(96779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[455, 34, 526, 19, 21, 538],⟨areaIndex (1,5,8),true,(93897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 516, 19, 527, 27, 524, 16],⟨areaIndex (3,4,8),true,(79003/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 514, 7, 19, 57, 2, 542],⟨areaIndex (1,2,7),true,(20773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[25, 517, 520, 12, 27, 54],⟨areaIndex (2,7,9),true,(47201/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 555, 40],⟨areaIndex (0,1,3),true,(124911/250000)⟩⟩,
   .regular ⟨.polynomial 73,[43, 556, 24],⟨areaIndex (0,2,3),true,(149347/200000)⟩⟩, .regular ⟨.polynomial 40,[557, 551, 23],⟨areaIndex (0,3,7),true,(333629/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 552, 11],⟨areaIndex (0,4,7),true,(72167/200000)⟩⟩, .regular ⟨.polynomial 59,[50, 20, 521],⟨areaIndex (0,5,9),true,(13259/31250)⟩⟩,
   .regular ⟨.polynomial 41,[6, 546, 542],⟨areaIndex (1,2,3),true,(44023/125000)⟩⟩, .regular ⟨.polynomial 0,[543, 539, 25],⟨areaIndex (2,3,4),true,(336963/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(336963/1000000)⟩, ⟨areaIndex (1,2,3),true,(44023/125000)⟩, ⟨areaIndex (0,5,9),true,(13259/31250)⟩,
   ⟨areaIndex (0,4,7),true,(72167/200000)⟩, ⟨areaIndex (0,3,7),true,(333629/1000000)⟩, ⟨areaIndex (0,2,3),true,(149347/200000)⟩,
   ⟨areaIndex (0,1,3),true,(124911/250000)⟩, ⟨areaIndex (2,7,9),true,(47201/500000)⟩, ⟨areaIndex (1,2,7),true,(20773/125000)⟩,
   ⟨areaIndex (3,4,8),true,(79003/500000)⟩, ⟨areaIndex (1,5,8),true,(93897/500000)⟩, ⟨areaIndex (1,2,8),true,(96779/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 71,[540, 7, 528],⟨areaIndex (2,4,9),true,(140201/500000)⟩⟩, .regular ⟨.polynomial 42,[538, 30, 527],⟨areaIndex (2,5,7),true,(328129/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[539, 16, 526],⟨areaIndex (2,5,9),true,(45633/125000)⟩⟩, .regular ⟨.polynomial 43,[31, 19, 526],⟨areaIndex (3,8,9),true,(357651/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 532, 529],⟨areaIndex (4,5,9),true,(419843/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 533, 528],⟨areaIndex (4,8,9),true,(40837/125000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 562, 19, 568, 18],⟨areaIndex (0,1,8),true,(79903/500000)⟩⟩, .regular ⟨.polynomial 6,[569, 55, 568, 563, 19],⟨areaIndex (0,8,9),true,(11891/62500)⟩⟩,
   .regular ⟨.polynomial 62,[9, 542, 557, 8, 474],⟨areaIndex (1,3,4),true,(343533/1000000)⟩⟩, .regular ⟨.polynomial 68,[579, 6, 11, 41, 519],⟨areaIndex (0,2,5),true,(201773/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 550, 13, 554, 51],⟨areaIndex (3,4,7),true,(151327/1000000)⟩⟩, .regular ⟨.polynomial 63,[60, 537, 567, 548, 33],⟨areaIndex (0,5,8),true,(14231/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14231/100000)⟩, ⟨areaIndex (3,4,7),true,(151327/1000000)⟩, ⟨areaIndex (0,2,5),true,(201773/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(343533/1000000)⟩, ⟨areaIndex (0,8,9),true,(11891/62500)⟩, ⟨areaIndex (0,1,8),true,(79903/500000)⟩,
   ⟨areaIndex (4,8,9),true,(40837/125000)⟩, ⟨areaIndex (4,5,9),true,(419843/1000000)⟩, ⟨areaIndex (3,8,9),true,(357651/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(45633/125000)⟩, ⟨areaIndex (2,5,7),true,(328129/1000000)⟩, ⟨areaIndex (2,4,9),true,(140201/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 64,[58, 536, 549, 6, 30],⟨areaIndex (4,5,8),true,(141147/1000000)⟩⟩, .regular ⟨.polynomial 69,[12, 538, 10, 541, 46],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[539, 579, 542, 52, 9, 18, 530],⟨areaIndex (4,5,7),true,(234479/1000000)⟩⟩, .regular ⟨.polynomial 15,[560, 571, 13, 577, 559, 3, 51],⟨areaIndex (0,2,8),true,(248197/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[572, 558, 539, 21, 8, 560, 55],⟨areaIndex (0,7,9),true,(186953/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 554, 26, 49, 564, 562, 48],⟨areaIndex (1,3,8),true,(248073/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 5, 563, 565, 50, 27, 532],⟨areaIndex (2,4,8),true,(737/4000)⟩⟩, .regular ⟨.polynomial 53,[24, 545, 563, 7, 23, 556, 60],⟨areaIndex (3,5,8),true,(266427/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 545, 569, 6, 52, 36, 486],⟨areaIndex (1,7,9),true,(41923/250000)⟩⟩, .regular ⟨.polynomial 76,[26, 544, 565, 13, 25, 35, 38],⟨areaIndex (0,2,7),true,(299993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 584, 4],⟨areaIndex (0,1,3),true,(500879/1000000)⟩⟩, .regular ⟨.polynomial 72,[543, 27, 567],⟨areaIndex (0,2,7),false,(426393/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(426393/1000000)⟩, ⟨areaIndex (0,1,3),true,(500879/1000000)⟩, ⟨areaIndex (0,2,7),true,(299993/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(41923/250000)⟩, ⟨areaIndex (3,5,8),true,(266427/1000000)⟩, ⟨areaIndex (2,4,8),true,(737/4000)⟩,
   ⟨areaIndex (1,3,8),true,(248073/1000000)⟩, ⟨areaIndex (0,7,9),true,(186953/1000000)⟩, ⟨areaIndex (0,2,8),true,(248197/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(234479/1000000)⟩, ⟨areaIndex (2,7,9),true,(94479/1000000)⟩, ⟨areaIndex (4,5,8),true,(141147/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 25,[8, 586, 54],⟨areaIndex (0,2,3),true,(9341/12500)⟩⟩, .regular ⟨.polynomial 25,[545, 9, 587],⟨areaIndex (2,3,8),false,(20473/40000)⟩⟩,
   .regular ⟨.polynomial 66,[542, 28, 556],⟨areaIndex (0,3,5),true,(266281/1000000)⟩⟩, .regular ⟨.polynomial 54,[571, 567, 16],⟨areaIndex (2,3,4),true,(337327/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[494, 572, 26],⟨areaIndex (3,5,7),false,(485871/1000000)⟩⟩, .regular ⟨.polynomial 77,[10, 566, 16],⟨areaIndex (2,4,5),true,(418397/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[570, 16, 558],⟨areaIndex (2,4,9),true,(280479/1000000)⟩⟩, .regular ⟨.polynomial 78,[58, 52, 556],⟨areaIndex (2,5,9),false,(552109/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 560, 557],⟨areaIndex (4,5,9),true,(420479/1000000)⟩⟩, .regular ⟨.polynomial 67,[30],⟨areaIndex (4,5,9),false,(79367/125000)⟩⟩,
   .regular ⟨.polynomial 36,[35],⟨areaIndex (1,2,5),true,(44023/125000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (2,4,5),false,(662673/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(662673/1000000)⟩, ⟨areaIndex (1,2,5),true,(44023/125000)⟩, ⟨areaIndex (4,5,9),false,(79367/125000)⟩,
   ⟨areaIndex (4,5,9),true,(420479/1000000)⟩, ⟨areaIndex (2,5,9),false,(552109/1000000)⟩, ⟨areaIndex (2,4,9),true,(280479/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(418397/1000000)⟩, ⟨areaIndex (3,5,7),false,(485871/1000000)⟩, ⟨areaIndex (2,3,4),true,(337327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(266281/1000000)⟩, ⟨areaIndex (2,3,8),false,(20473/40000)⟩, ⟨areaIndex (0,2,3),true,(9341/12500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[557, 583, 55, 29, 11, 37, 8],⟨areaIndex (2,3,8),true,(101657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[558, 584, 56, 30, 15, 45, 577],⟨areaIndex (2,7,8),true,(71227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[559, 585, 57, 31, 42, 586, 27],⟨areaIndex (3,7,8),true,(1479/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[559, 583, 43, 17, 29, 505],⟨areaIndex (2,5,7),false,(431377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[560, 584, 44, 18, 13, 585],⟨areaIndex (3,5,7),true,(11021/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[53, 2, 597, 603, 18, 54],⟨areaIndex (0,1,8),true,(20009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[54, 3, 598, 604, 603, 25],⟨areaIndex (0,8,9),true,(190397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[55, 4, 599, 605, 19, 587],⟨areaIndex (2,7,8),false,(6937/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[560, 40, 1, 606, 609, 603],⟨areaIndex (0,4,8),true,(63629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[561, 41, 2, 607, 561],⟨areaIndex (3,8,9),false,(61137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[561, 574, 29, 49, 607, 577],⟨areaIndex (3,7,9),true,(23433/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[560, 0, 26, 595, 594, 56, 41],⟨areaIndex (4,7,8),true,(70421/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(70421/500000)⟩, ⟨areaIndex (3,7,9),true,(23433/200000)⟩, ⟨areaIndex (3,8,9),false,(61137/125000)⟩,
   ⟨areaIndex (0,4,8),true,(63629/500000)⟩, ⟨areaIndex (2,7,8),false,(6937/31250)⟩, ⟨areaIndex (0,8,9),true,(190397/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(20009/125000)⟩, ⟨areaIndex (3,5,7),true,(11021/31250)⟩, ⟨areaIndex (2,5,7),false,(431377/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1479/10000)⟩, ⟨areaIndex (2,7,8),true,(71227/500000)⟩, ⟨areaIndex (2,3,8),true,(101657/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[560, 35, 58, 595, 599, 17, 45],⟨areaIndex (2,8,9),true,(35873/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[515, 8, 47, 593, 620, 26, 619],⟨areaIndex (0,1,7),true,(3007/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[516, 9, 48, 594, 570, 23],⟨areaIndex (0,3,7),false,(107413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[517, 31, 588, 14, 52, 16],⟨areaIndex (1,2,8),true,(194003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[518, 32, 589, 15, 17, 601],⟨areaIndex (1,5,8),true,(188299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 579, 15, 590, 25, 587, 42],⟨areaIndex (3,4,8),true,(19781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[22, 578, 5, 591, 24, 21],⟨areaIndex (4,5,8),true,(17663/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 578, 8, 16, 56, 3, 606],⟨areaIndex (1,2,7),true,(83239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[22, 581, 584, 41, 25, 53],⟨areaIndex (2,7,9),true,(94553/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 619, 39],⟨areaIndex (0,1,3),true,(100229/200000)⟩⟩,
   .regular ⟨.polynomial 73,[42, 620, 21],⟨areaIndex (0,2,3),true,(29913/40000)⟩⟩, .regular ⟨.polynomial 40,[621, 615, 20],⟨areaIndex (0,3,7),true,(3339/10000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(3339/10000)⟩, ⟨areaIndex (0,2,3),true,(29913/40000)⟩, ⟨areaIndex (0,1,3),true,(100229/200000)⟩,
   ⟨areaIndex (2,7,9),true,(94553/1000000)⟩, ⟨areaIndex (1,2,7),true,(83239/500000)⟩, ⟨areaIndex (4,5,8),true,(17663/125000)⟩,
   ⟨areaIndex (3,4,8),true,(19781/125000)⟩, ⟨areaIndex (1,5,8),true,(188299/1000000)⟩, ⟨areaIndex (1,2,8),true,(194003/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(107413/250000)⟩, ⟨areaIndex (0,1,7),true,(3007/12500)⟩, ⟨areaIndex (2,8,9),true,(35873/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 58,[15, 616, 12],⟨areaIndex (0,4,7),true,(3611/10000)⟩⟩, .regular ⟨.polynomial 59,[49, 18, 585],⟨areaIndex (0,5,9),true,(425707/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 610, 606],⟨areaIndex (1,2,3),true,(176239/500000)⟩⟩, .regular ⟨.polynomial 79,[44, 600, 8],⟨areaIndex (2,4,5),true,(209277/500000)⟩⟩,
   .regular ⟨.polynomial 71,[604, 7, 592],⟨areaIndex (2,4,9),true,(280553/1000000)⟩⟩, .regular ⟨.polynomial 42,[602, 27, 591],⟨areaIndex (2,5,7),true,(164227/500000)⟩⟩,
   .regular ⟨.polynomial 60,[603, 17, 590],⟨areaIndex (2,5,9),true,(73073/200000)⟩⟩, .regular ⟨.polynomial 61,[9, 623, 17, 629, 16],⟨areaIndex (0,1,8),true,(32109/200000)⟩⟩,
   .regular ⟨.polynomial 6,[630, 51, 629, 624, 17],⟨areaIndex (0,8,9),true,(95343/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 603, 618, 41, 535],⟨areaIndex (1,3,4),true,(42987/125000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 594, 607, 37, 38],⟨areaIndex (4,5,8),true,(14133/100000)⟩⟩, .regular ⟨.polynomial 74,[11, 611, 10, 615, 47],⟨areaIndex (3,4,7),true,(30317/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30317/200000)⟩, ⟨areaIndex (4,5,8),true,(14133/100000)⟩, ⟨areaIndex (1,3,4),true,(42987/125000)⟩,
   ⟨areaIndex (0,8,9),true,(95343/500000)⟩, ⟨areaIndex (0,1,8),true,(32109/200000)⟩, ⟨areaIndex (2,5,9),true,(73073/200000)⟩,
   ⟨areaIndex (2,5,7),true,(164227/500000)⟩, ⟨areaIndex (2,4,9),true,(280553/1000000)⟩, ⟨areaIndex (2,4,5),true,(209277/500000)⟩,
   ⟨areaIndex (1,2,3),true,(176239/500000)⟩, ⟨areaIndex (0,5,9),true,(425707/1000000)⟩, ⟨areaIndex (0,4,7),true,(3611/10000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 63,[56, 598, 628, 609, 28],⟨areaIndex (0,5,8),true,(4467/31250)⟩⟩, .regular ⟨.polynomial 69,[8, 598, 6, 601, 39],⟨areaIndex (2,7,9),true,(5913/62500)⟩⟩,
   .regular ⟨.polynomial 15,[619, 630, 8, 636, 618, 1, 45],⟨areaIndex (0,2,8),true,(248617/1000000)⟩⟩, .regular ⟨.polynomial 50,[631, 617, 598, 16, 6, 619, 49],⟨areaIndex (0,7,9),true,(46857/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 613, 22, 41, 623, 621, 40],⟨areaIndex (1,3,8),true,(49699/200000)⟩⟩, .regular ⟨.polynomial 53,[18, 603, 621, 4, 17, 614, 53],⟨areaIndex (3,5,8),true,(26711/100000)⟩⟩,
   .regular ⟨.polynomial 76,[19, 601, 622, 9, 18, 29, 32],⟨areaIndex (0,2,7),true,(60181/200000)⟩⟩, .regular ⟨.polynomial 24,[11, 641, 2],⟨areaIndex (0,1,3),true,(12551/25000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 642, 43],⟨areaIndex (0,2,3),true,(149649/200000)⟩⟩, .regular ⟨.polynomial 66,[597, 19, 611],⟨areaIndex (0,3,5),true,(2677/10000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 13, 606],⟨areaIndex (0,5,9),true,(42663/100000)⟩⟩, .regular ⟨.polynomial 80,[630, 30, 12],⟨areaIndex (1,4,5),true,(422629/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(422629/1000000)⟩, ⟨areaIndex (0,5,9),true,(42663/100000)⟩, ⟨areaIndex (0,3,5),true,(2677/10000)⟩,
   ⟨areaIndex (0,2,3),true,(149649/200000)⟩, ⟨areaIndex (0,1,3),true,(12551/25000)⟩, ⟨areaIndex (0,2,7),true,(60181/200000)⟩,
   ⟨areaIndex (3,5,8),true,(26711/100000)⟩, ⟨areaIndex (1,3,8),true,(49699/200000)⟩, ⟨areaIndex (0,7,9),true,(46857/250000)⟩,
   ⟨areaIndex (0,2,8),true,(248617/1000000)⟩, ⟨areaIndex (2,7,9),true,(5913/62500)⟩, ⟨areaIndex (0,5,8),true,(4467/31250)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 54,[628, 624, 12],⟨areaIndex (2,3,4),true,(67517/200000)⟩⟩, .regular ⟨.polynomial 55,[551, 629, 19],⟨areaIndex (3,5,7),false,(242773/500000)⟩⟩,
   .regular ⟨.polynomial 70,[626, 12, 614],⟨areaIndex (2,4,9),true,(8769/31250)⟩⟩, .regular ⟨.polynomial 36,[24],⟨areaIndex (1,2,5),true,(176239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[609, 635, 43, 20, 7, 25, 3],⟨areaIndex (2,3,8),true,(407011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[609, 633, 29, 10, 7, 634],⟨areaIndex (3,5,7),true,(35309/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[556, 0, 24, 634, 661, 10, 660],⟨areaIndex (0,1,7),true,(120563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[557, 13, 628, 2, 3, 640],⟨areaIndex (1,5,8),true,(188651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[558, 14, 629, 3, 558],⟨areaIndex (3,5,8),false,(406989/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(406989/1000000)⟩, ⟨areaIndex (1,5,8),true,(188651/1000000)⟩, ⟨areaIndex (0,1,7),true,(120563/500000)⟩,
   ⟨areaIndex (3,5,7),true,(35309/100000)⟩, ⟨areaIndex (2,3,8),true,(407011/1000000)⟩, ⟨areaIndex (1,2,5),true,(176239/500000)⟩,
   ⟨areaIndex (2,4,9),true,(8769/31250)⟩, ⟨areaIndex (3,5,7),false,(242773/500000)⟩, ⟨areaIndex (2,3,4),true,(67517/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(12551/25000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(120563/500000)⟩,
   ⟨areaIndex (0,3,7),true,(3339/10000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(42663/100000)⟩, ⟨areaIndex (0,7,9),true,(46857/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(422629/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(188651/1000000)⟩, ⟨areaIndex (2,3,4),true,(67517/200000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(407011/1000000)⟩, ⟨areaIndex (2,4,9),true,(8769/31250)⟩,
   ⟨areaIndex (2,5,7),true,(164227/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(242773/500000)⟩,
   ⟨areaIndex (3,5,8),false,(406989/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppmStage0
