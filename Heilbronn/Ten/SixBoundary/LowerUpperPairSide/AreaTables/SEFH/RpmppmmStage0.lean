module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((122747/1000000),(303213/500000)), ((26503/250000),(26267/50000)), ((281153/500000),(107817/125000)), ((26007/62500),(797567/1000000)), ((281153/500000),(107817/125000)), ((516321/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((50813/200000),(192547/250000)), ((161071/500000),(331131/500000)), ((129649/1000000),(277817/500000)), ((552929/1000000),(446151/500000)), ((186129/250000),(1)), ((122771/1000000),(272759/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2057825107/2500000000)⟩, ⟨areaIndex (4,5,7),false,(36542307993/62500000000)⟩, ⟨areaIndex (3,5,9),false,(181628598143/250000000000)⟩,
   ⟨areaIndex (3,4,5),false,(71264108753/125000000000)⟩, ⟨areaIndex (2,4,9),false,(218847/500000)⟩, ⟨areaIndex (2,4,5),false,(107817/125000)⟩,
   ⟨areaIndex (2,3,9),false,(36919270053/125000000000)⟩, ⟨areaIndex (1,4,5),false,(107817/125000)⟩, ⟨areaIndex (1,3,5),false,(244634918201/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(22003705971/31250000000)⟩, ⟨areaIndex (1,2,4),false,(189131/250000)⟩, ⟨areaIndex (0,7,9),false,(13487722561/25000000000)⟩,
   ⟨areaIndex (0,4,9),false,(54827469041/62500000000)⟩, ⟨areaIndex (0,4,5),false,(94582786701/125000000000)⟩, ⟨areaIndex (0,3,5),false,(877253/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(71229210031/100000000000)⟩, ⟨areaIndex (0,2,5),false,(94582786701/125000000000)⟩, ⟨areaIndex (0,2,4),false,(107817/125000)⟩,
   ⟨areaIndex (0,1,4),false,(91228052687/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(53735891247/125000000000)⟩, ⟨areaIndex (2,3,4),true,(17183/125000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(23183860197/50000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(281153/500000)⟩, ⟨areaIndex (0,2,3),true,(28770789969/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(7692360519/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (2057825107/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (36542307993/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (181628598143/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (71264108753/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (218847/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (36919270053/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (244634918201/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (22003705971/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (189131/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (13487722561/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54827469041/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (94582786701/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (877253/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (71229210031/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (94582786701/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (107817/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (91228052687/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (53735891247/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (17183/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (23183860197/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (281153/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28770789969/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7692360519/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 4 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 2 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 2 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 4 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,8,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 3 4 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 2 4 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,5,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 5 2 4 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 8 0 2 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,3,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 5 1 2 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 7 0 1 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 0 2 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 21],⟨areaIndex (2,7,8),false,(131343/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 20],⟨areaIndex (5,7,8),false,(223281/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 39, 27],⟨areaIndex (2,4,8),false,(84567/125000)⟩⟩, .regular ⟨.polynomial 3,[3, 28, 23],⟨areaIndex (4,8,9),false,(637131/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 29, 26],⟨areaIndex (5,8,9),false,(451131/1000000)⟩⟩, .regular ⟨.polynomial 4,[64, 57, 62, 60, 23],⟨areaIndex (0,2,5),true,(21441/200000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 46, 0, 54, 23],⟨areaIndex (1,2,5),true,(21901/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 45, 54, 47, 17],⟨areaIndex (2,5,9),true,(3951/40000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 32, 46, 34, 13],⟨areaIndex (4,7,9),true,(10491/100000)⟩⟩, .regular ⟨.polynomial 8,[66, 49, 61, 2, 16],⟨areaIndex (0,2,5),true,(110249/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 35, 50, 41, 13],⟨areaIndex (2,5,8),true,(91667/500000)⟩⟩, .regular ⟨.polynomial 10,[42, 35, 41, 36, 14],⟨areaIndex (5,8,9),true,(158721/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(158721/1000000)⟩, ⟨areaIndex (2,5,8),true,(91667/500000)⟩, ⟨areaIndex (0,2,5),true,(110249/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(10491/100000)⟩, ⟨areaIndex (2,5,9),true,(3951/40000)⟩, ⟨areaIndex (1,2,5),true,(21901/200000)⟩,
   ⟨areaIndex (0,2,5),true,(21441/200000)⟩, ⟨areaIndex (5,8,9),false,(451131/1000000)⟩, ⟨areaIndex (4,8,9),false,(637131/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(84567/125000)⟩, ⟨areaIndex (5,7,8),false,(223281/1000000)⟩, ⟨areaIndex (2,7,8),false,(131343/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[43, 34, 39, 37, 7],⟨areaIndex (3,4,8),true,(11503/100000)⟩⟩, .regular ⟨.polynomial 12,[54, 37, 5, 46, 15],⟨areaIndex (2,4,9),true,(101481/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 33, 5, 2, 10],⟨areaIndex (5,7,9),true,(25487/200000)⟩⟩, .regular ⟨.polynomial 14,[41, 69, 0, 70, 6, 5, 15],⟨areaIndex (0,2,7),true,(33157/250000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 69, 55, 74, 60, 72, 31],⟨areaIndex (1,2,7),true,(47039/500000)⟩⟩, .regular ⟨.polynomial 16,[38, 3, 36, 57, 5, 56, 14],⟨areaIndex (5,7,9),true,(131169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 37, 10, 41, 4, 39, 18],⟨areaIndex (2,7,8),true,(25259/250000)⟩⟩, .regular ⟨.polynomial 18,[74, 1, 71, 55, 9, 10, 24],⟨areaIndex (0,7,9),true,(129003/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 39, 46, 55, 59, 8, 16],⟨areaIndex (2,5,7),true,(165193/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 65, 60],⟨areaIndex (1,2,4),true,(140039/500000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 11, 47],⟨areaIndex (2,4,8),false,(293101/500000)⟩⟩, .regular ⟨.polynomial 22,[62, 4, 46],⟨areaIndex (2,4,8),true,(71759/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(71759/250000)⟩, ⟨areaIndex (2,4,8),false,(293101/500000)⟩, ⟨areaIndex (1,2,4),true,(140039/500000)⟩,
   ⟨areaIndex (2,5,7),true,(165193/1000000)⟩, ⟨areaIndex (0,7,9),true,(129003/1000000)⟩, ⟨areaIndex (2,7,8),true,(25259/250000)⟩,
   ⟨areaIndex (5,7,9),true,(131169/1000000)⟩, ⟨areaIndex (1,2,7),true,(47039/500000)⟩, ⟨areaIndex (0,2,7),true,(33157/250000)⟩,
   ⟨areaIndex (5,7,9),true,(25487/200000)⟩, ⟨areaIndex (2,4,9),true,(101481/1000000)⟩, ⟨areaIndex (3,4,8),true,(11503/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[11, 55, 49],⟨areaIndex (3,4,5),true,(30103/100000)⟩⟩, .regular ⟨.polynomial 24,[57, 53, 7],⟨areaIndex (3,5,9),true,(317169/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[49, 17, 45],⟨areaIndex (4,8,9),true,(29091/100000)⟩⟩, .regular ⟨.polynomial 26,[79],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(69897/100000)⟩⟩, .regular ⟨.polynomial 28,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[47, 69, 81, 14, 46, 43],⟨areaIndex (0,5,7),false,(337539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[43, 22, 11, 82, 90, 9, 78],⟨areaIndex (1,2,7),true,(12051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[41, 66, 76, 77, 79, 73, 18],⟨areaIndex (2,7,9),true,(2353/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[38, 59, 12, 72, 19, 57],⟨areaIndex (4,7,9),true,(107653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[11, 57, 15, 73, 6, 86, 83],⟨areaIndex (0,5,7),true,(77283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 58, 16, 74, 76, 68, 62],⟨areaIndex (3,7,9),true,(30627/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30627/250000)⟩, ⟨areaIndex (0,5,7),true,(77283/500000)⟩, ⟨areaIndex (4,7,9),true,(107653/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2353/25000)⟩, ⟨areaIndex (1,2,7),true,(12051/100000)⟩, ⟨areaIndex (0,5,7),false,(337539/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(69897/100000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(29091/100000)⟩, ⟨areaIndex (3,5,9),true,(317169/1000000)⟩, ⟨areaIndex (3,4,5),true,(30103/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[39, 61, 67, 23, 6, 7],⟨areaIndex (2,3,8),false,(520847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[40, 62, 68, 24, 80, 42],⟨areaIndex (2,4,8),false,(558709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[41, 63, 69, 25, 71, 38],⟨areaIndex (4,8,9),false,(539413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[42, 64, 70, 26, 13, 63],⟨areaIndex (5,8,9),true,(164947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[41, 61, 63, 65, 18, 33, 8],⟨areaIndex (1,2,8),true,(138387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[41, 1, 14, 66, 16, 74],⟨areaIndex (3,4,8),true,(116897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[42, 2, 15, 67, 42],⟨areaIndex (5,8,9),false,(439221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 62, 9, 66, 21, 2, 90],⟨areaIndex (1,2,7),true,(16789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 63, 10, 67, 84, 33, 36],⟨areaIndex (2,5,7),true,(218273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 64, 11, 68, 69, 5],⟨areaIndex (5,7,9),true,(152571/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 67],⟨areaIndex (2,4,5),true,(350443/500000)⟩⟩, .regular ⟨.polynomial 29,[100, 12, 79],⟨areaIndex (0,3,5),true,(170283/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(170283/500000)⟩, ⟨areaIndex (2,4,5),true,(350443/500000)⟩, ⟨areaIndex (5,7,9),true,(152571/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(218273/1000000)⟩, ⟨areaIndex (1,2,7),true,(16789/125000)⟩, ⟨areaIndex (5,8,9),false,(439221/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(116897/1000000)⟩, ⟨areaIndex (1,2,8),true,(138387/1000000)⟩, ⟨areaIndex (5,8,9),true,(164947/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(539413/1000000)⟩, ⟨areaIndex (2,4,8),false,(558709/1000000)⟩, ⟨areaIndex (2,3,8),false,(520847/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[4, 92, 87],⟨areaIndex (1,2,4),true,(40039/125000)⟩⟩, .regular ⟨.polynomial 31,[7, 80, 74],⟨areaIndex (3,4,5),true,(302897/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[82, 14, 4],⟨areaIndex (3,5,9),true,(368079/1000000)⟩⟩, .regular ⟨.polynomial 33,[80, 15, 70],⟨areaIndex (3,8,9),true,(77127/250000)⟩⟩,
   .regular ⟨.polynomial 34,[75, 18, 71],⟨areaIndex (4,8,9),true,(293653/1000000)⟩⟩, .regular ⟨.polynomial 5,[112, 6, 25, 4, 70],⟨areaIndex (1,2,5),true,(8959/50000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 40, 101, 7, 64],⟨areaIndex (2,5,9),true,(22039/200000)⟩⟩, .regular ⟨.polynomial 35,[98, 0, 96, 8, 26],⟨areaIndex (2,4,9),true,(57463/500000)⟩⟩,
   .regular ⟨.polynomial 7,[95, 80, 0, 82, 61],⟨areaIndex (4,7,9),true,(56001/500000)⟩⟩, .regular ⟨.polynomial 36,[29, 83, 109, 12, 62],⟨areaIndex (0,5,7),true,(3217/20000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 83, 110, 89, 61],⟨areaIndex (0,5,8),true,(101067/1000000)⟩⟩, .regular ⟨.polynomial 9,[101, 84, 12, 90, 62],⟨areaIndex (2,5,8),true,(92229/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(92229/500000)⟩, ⟨areaIndex (0,5,8),true,(101067/1000000)⟩, ⟨areaIndex (0,5,7),true,(3217/20000)⟩,
   ⟨areaIndex (4,7,9),true,(56001/500000)⟩, ⟨areaIndex (2,4,9),true,(57463/500000)⟩, ⟨areaIndex (2,5,9),true,(22039/200000)⟩,
   ⟨areaIndex (1,2,5),true,(8959/50000)⟩, ⟨areaIndex (4,8,9),true,(293653/1000000)⟩, ⟨areaIndex (3,8,9),true,(77127/250000)⟩,
   ⟨areaIndex (3,5,9),true,(368079/1000000)⟩, ⟨areaIndex (3,4,5),true,(302897/1000000)⟩, ⟨areaIndex (1,2,4),true,(40039/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[91, 84, 9, 85, 63],⟨areaIndex (5,8,9),true,(43313/250000)⟩⟩, .regular ⟨.polynomial 11,[92, 8, 9, 86, 18],⟨areaIndex (3,4,8),true,(51/400)⟩⟩,
   .regular ⟨.polynomial 16,[83, 6, 81, 15, 1, 101, 24],⟨areaIndex (5,7,9),true,(82317/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 30, 12, 102, 96, 18, 63],⟨areaIndex (2,3,7),true,(50441/500000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 95, 45, 14, 40, 96, 35],⟨areaIndex (4,7,8),true,(23587/250000)⟩⟩, .regular ⟨.polynomial 17,[18, 84, 10, 0, 9, 86, 65],⟨areaIndex (2,7,8),true,(104803/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[119, 8, 98],⟨areaIndex (0,3,5),true,(6937/20000)⟩⟩, .regular ⟨.polynomial 41,[117, 8, 92],⟨areaIndex (0,4,5),true,(287067/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[107, 2, 3],⟨areaIndex (2,4,8),true,(292151/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 100, 94],⟨areaIndex (3,4,5),true,(627/2000)⟩⟩,
   .regular ⟨.polynomial 24,[102, 34, 7],⟨areaIndex (3,5,9),true,(190071/500000)⟩⟩, .regular ⟨.polynomial 42,[96, 6, 92],⟨areaIndex (4,5,7),true,(70087/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(70087/250000)⟩, ⟨areaIndex (3,5,9),true,(190071/500000)⟩, ⟨areaIndex (3,4,5),true,(627/2000)⟩,
   ⟨areaIndex (2,4,8),true,(292151/1000000)⟩, ⟨areaIndex (0,4,5),true,(287067/1000000)⟩, ⟨areaIndex (0,3,5),true,(6937/20000)⟩,
   ⟨areaIndex (2,7,8),true,(104803/1000000)⟩, ⟨areaIndex (4,7,8),true,(23587/250000)⟩, ⟨areaIndex (2,3,7),true,(50441/500000)⟩,
   ⟨areaIndex (5,7,9),true,(82317/500000)⟩, ⟨areaIndex (3,4,8),true,(51/400)⟩, ⟨areaIndex (5,8,9),true,(43313/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[7, 15, 91],⟨areaIndex (4,8,9),true,(5987/20000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(287067/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,5),false,(1373/2000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(149557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[85, 110, 120, 121, 123, 117, 20],⟨areaIndex (2,7,9),true,(19179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 106, 11, 13, 3, 10, 18],⟨areaIndex (0,5,7),true,(183733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[83, 6, 33, 117, 22, 102],⟨areaIndex (4,7,9),true,(56091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[41, 14, 13, 118, 120, 112, 27],⟨areaIndex (3,7,9),true,(16109/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[83, 105, 111, 18, 13, 12],⟨areaIndex (0,5,8),true,(6463/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[84, 106, 112, 19, 5, 6],⟨areaIndex (2,3,8),false,(255661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[85, 107, 113, 20, 11, 106],⟨areaIndex (5,8,9),true,(8761/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[83, 20, 4, 11, 34, 29, 130],⟨areaIndex (1,2,7),true,(150209/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(150209/1000000)⟩, ⟨areaIndex (5,8,9),true,(8761/50000)⟩, ⟨areaIndex (2,3,8),false,(255661/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6463/62500)⟩, ⟨areaIndex (3,7,9),true,(16109/125000)⟩, ⟨areaIndex (4,7,9),true,(56091/500000)⟩,
   ⟨areaIndex (0,5,7),true,(183733/1000000)⟩, ⟨areaIndex (2,7,9),true,(19179/200000)⟩, ⟨areaIndex (2,3,4),false,(149557/500000)⟩,
   ⟨areaIndex (2,3,5),false,(1373/2000)⟩, ⟨areaIndex (0,2,5),true,(287067/1000000)⟩, ⟨areaIndex (4,8,9),true,(5987/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[84, 1, 11, 109, 84],⟨areaIndex (5,8,9),false,(430781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[46, 104, 6, 20, 38, 25, 30],⟨areaIndex (2,5,7),true,(5687/25000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 107],⟨areaIndex (2,4,5),true,(704653/1000000)⟩⟩, .regular ⟨.polynomial 29,[140, 9, 119],⟨areaIndex (0,3,5),true,(369733/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[138, 7, 113],⟨areaIndex (0,4,5),true,(4522/15625)⟩⟩, .regular ⟨.polynomial 30,[5, 133, 128],⟨areaIndex (1,2,4),true,(336209/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 10, 27],⟨areaIndex (3,5,9),true,(193253/500000)⟩⟩, .regular ⟨.polynomial 33,[120, 11, 110],⟨areaIndex (3,8,9),true,(39359/125000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 13, 111],⟨areaIndex (4,8,9),true,(29953/100000)⟩⟩, .regular ⟨.polynomial 5,[152, 6, 19, 3, 110],⟨areaIndex (1,2,5),true,(187873/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 38, 141, 7, 104],⟨areaIndex (2,5,9),true,(115163/1000000)⟩⟩, .regular ⟨.polynomial 35,[138, 0, 136, 8, 20],⟨areaIndex (2,4,9),true,(118519/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(118519/1000000)⟩, ⟨areaIndex (2,5,9),true,(115163/1000000)⟩, ⟨areaIndex (1,2,5),true,(187873/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29953/100000)⟩, ⟨areaIndex (3,8,9),true,(39359/125000)⟩, ⟨areaIndex (3,5,9),true,(193253/500000)⟩,
   ⟨areaIndex (1,2,4),true,(336209/1000000)⟩, ⟨areaIndex (0,4,5),true,(4522/15625)⟩, ⟨areaIndex (0,3,5),true,(369733/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(704653/1000000)⟩, ⟨areaIndex (2,5,7),true,(5687/25000)⟩, ⟨areaIndex (5,8,9),false,(430781/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[135, 120, 0, 24, 101],⟨areaIndex (4,7,9),true,(2267/20000)⟩⟩, .regular ⟨.polynomial 37,[9, 122, 8, 128, 100],⟨areaIndex (0,5,8),true,(53761/500000)⟩⟩,
   .regular ⟨.polynomial 9,[140, 123, 11, 129, 101],⟨areaIndex (2,5,8),true,(11567/62500)⟩⟩, .regular ⟨.polynomial 10,[130, 123, 8, 124, 102],⟨areaIndex (5,8,9),true,(88129/500000)⟩⟩,
   .regular ⟨.polynomial 11,[131, 7, 8, 125, 15],⟨areaIndex (3,4,8),true,(132641/1000000)⟩⟩, .regular ⟨.polynomial 16,[122, 5, 120, 14, 1, 140, 63],⟨areaIndex (5,7,9),true,(4159/25000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 25, 11, 141, 135, 16, 102],⟨areaIndex (2,3,7),true,(105893/1000000)⟩⟩, .regular ⟨.polynomial 39,[142, 134, 37, 33, 34, 135, 28],⟨areaIndex (4,7,8),true,(25009/250000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 123, 9, 0, 8, 125, 104],⟨areaIndex (2,7,8),true,(107/1000)⟩⟩, .regular ⟨.polynomial 41,[155, 7, 130],⟨areaIndex (0,4,5),true,(146761/500000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 1, 2],⟨areaIndex (2,4,8),true,(75009/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 138, 132],⟨areaIndex (3,4,5),true,(318641/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(318641/1000000)⟩, ⟨areaIndex (2,4,8),true,(75009/250000)⟩, ⟨areaIndex (0,4,5),true,(146761/500000)⟩,
   ⟨areaIndex (2,7,8),true,(107/1000)⟩, ⟨areaIndex (4,7,8),true,(25009/250000)⟩, ⟨areaIndex (2,3,7),true,(105893/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(4159/25000)⟩, ⟨areaIndex (3,4,8),true,(132641/1000000)⟩, ⟨areaIndex (5,8,9),true,(88129/500000)⟩,
   ⟨areaIndex (2,5,8),true,(11567/62500)⟩, ⟨areaIndex (0,5,8),true,(53761/500000)⟩, ⟨areaIndex (4,7,9),true,(2267/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[140, 28, 6],⟨areaIndex (3,5,9),true,(48529/125000)⟩⟩, .regular ⟨.polynomial 42,[134, 5, 130],⟨areaIndex (4,5,7),true,(71509/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 13, 129],⟨areaIndex (4,8,9),true,(153193/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(146761/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,5),false,(681359/1000000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,3,4),false,(295347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[123, 148, 158, 159, 161, 155, 18],⟨areaIndex (2,7,9),true,(9637/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 144, 10, 12, 3, 27, 17],⟨areaIndex (0,5,7),true,(98111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[121, 6, 30, 155, 20, 140],⟨areaIndex (4,7,9),true,(114131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[79, 13, 12, 156, 158, 150, 25],⟨areaIndex (3,7,9),true,(129931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[121, 143, 149, 17, 30, 12],⟨areaIndex (0,5,8),true,(108193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[122, 144, 150, 18, 5, 6],⟨areaIndex (2,3,8),false,(126811/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(126811/250000)⟩, ⟨areaIndex (0,5,8),true,(108193/1000000)⟩, ⟨areaIndex (3,7,9),true,(129931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(114131/1000000)⟩, ⟨areaIndex (0,5,7),true,(98111/500000)⟩, ⟨areaIndex (2,7,9),true,(9637/100000)⟩,
   ⟨areaIndex (2,3,4),false,(295347/1000000)⟩, ⟨areaIndex (2,3,5),false,(681359/1000000)⟩, ⟨areaIndex (0,2,5),true,(146761/500000)⟩,
   ⟨areaIndex (4,8,9),true,(153193/500000)⟩, ⟨areaIndex (4,5,7),true,(71509/250000)⟩, ⟨areaIndex (3,5,9),true,(48529/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[123, 145, 151, 19, 11, 144],⟨areaIndex (5,8,9),true,(176539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[121, 19, 4, 11, 31, 27, 168],⟨areaIndex (1,2,7),true,(38827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[122, 1, 11, 147, 122],⟨areaIndex (5,8,9),false,(84749/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[84, 142, 6, 19, 36, 24, 28],⟨areaIndex (2,5,7),true,(57897/250000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 145],⟨areaIndex (2,4,5),true,(14137/20000)⟩⟩, .regular ⟨.polynomial 29,[178, 9, 157],⟨areaIndex (0,3,5),true,(191111/500000)⟩⟩,
   .regular ⟨.polynomial 43,[176, 7, 151],⟨areaIndex (0,4,5),true,(294193/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 171, 166],⟨areaIndex (1,2,4),true,(85327/250000)⟩⟩,
   .regular ⟨.polynomial 44,[133, 167, 4],⟨areaIndex (4,5,7),false,(134487/250000)⟩⟩, .regular ⟨.polynomial 32,[161, 11, 27],⟨areaIndex (3,5,9),true,(389291/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[159, 12, 149],⟨areaIndex (3,8,9),true,(315931/1000000)⟩⟩, .regular ⟨.polynomial 34,[27, 14, 150],⟨areaIndex (4,8,9),true,(307167/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(307167/1000000)⟩, ⟨areaIndex (3,8,9),true,(315931/1000000)⟩, ⟨areaIndex (3,5,9),true,(389291/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(134487/250000)⟩, ⟨areaIndex (1,2,4),true,(85327/250000)⟩, ⟨areaIndex (0,4,5),true,(294193/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(191111/500000)⟩, ⟨areaIndex (2,4,5),true,(14137/20000)⟩, ⟨areaIndex (2,5,7),true,(57897/250000)⟩,
   ⟨areaIndex (5,8,9),false,(84749/200000)⟩, ⟨areaIndex (1,2,7),true,(38827/250000)⟩, ⟨areaIndex (5,8,9),true,(176539/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[191, 7, 20, 4, 149],⟨areaIndex (1,2,5),true,(192361/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 37, 180, 8, 143],⟨areaIndex (2,5,9),true,(117029/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[177, 0, 175, 9, 21],⟨areaIndex (2,4,9),true,(120089/1000000)⟩⟩, .regular ⟨.polynomial 7,[174, 159, 0, 25, 140],⟨areaIndex (4,7,9),true,(28663/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 161, 9, 167, 139],⟨areaIndex (0,5,8),true,(5517/50000)⟩⟩, .regular ⟨.polynomial 10,[168, 161, 7, 162, 140],⟨areaIndex (5,8,9),true,(22089/125000)⟩⟩,
   .regular ⟨.polynomial 11,[169, 6, 7, 163, 15],⟨areaIndex (3,4,8),true,(8547/62500)⟩⟩, .regular ⟨.polynomial 16,[160, 4, 158, 14, 1, 178, 101],⟨areaIndex (5,7,9),true,(83531/500000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 25, 10, 179, 173, 16, 140],⟨areaIndex (2,3,7),true,(53727/500000)⟩⟩, .regular ⟨.polynomial 39,[180, 172, 36, 33, 34, 173, 28],⟨areaIndex (4,7,8),true,(20737/200000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 161, 8, 0, 7, 163, 142],⟨areaIndex (2,7,8),true,(108171/1000000)⟩⟩, .regular ⟨.polynomial 41,[193, 6, 168],⟨areaIndex (0,4,5),true,(14817/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(14817/50000)⟩, ⟨areaIndex (2,7,8),true,(108171/1000000)⟩, ⟨areaIndex (4,7,8),true,(20737/200000)⟩,
   ⟨areaIndex (2,3,7),true,(53727/500000)⟩, ⟨areaIndex (5,7,9),true,(83531/500000)⟩, ⟨areaIndex (3,4,8),true,(8547/62500)⟩,
   ⟨areaIndex (5,8,9),true,(22089/125000)⟩, ⟨areaIndex (0,5,8),true,(5517/50000)⟩, ⟨areaIndex (4,7,9),true,(28663/250000)⟩,
   ⟨areaIndex (2,4,9),true,(120089/1000000)⟩, ⟨areaIndex (2,5,9),true,(117029/1000000)⟩, ⟨areaIndex (1,2,5),true,(192361/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[3, 20, 176],⟨areaIndex (2,3,5),true,(216021/500000)⟩⟩, .regular ⟨.polynomial 22,[184, 2, 3],⟨areaIndex (2,4,8),true,(38107/125000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 177, 171],⟨areaIndex (3,4,5),true,(5043/15625)⟩⟩, .regular ⟨.polynomial 24,[179, 29, 7],⟨areaIndex (3,5,9),true,(389993/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[173, 6, 169],⟨areaIndex (4,5,7),true,(57937/200000)⟩⟩, .regular ⟨.polynomial 25,[7, 13, 168],⟨areaIndex (4,8,9),true,(311337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(14817/50000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,5),false,(10582/15625)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(283979/500000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(5863/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[163, 188, 198, 199, 201, 195, 19],⟨areaIndex (2,7,9),true,(96577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[35, 184, 12, 14, 4, 29, 18],⟨areaIndex (0,5,7),true,(202421/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(202421/1000000)⟩, ⟨areaIndex (2,7,9),true,(96577/1000000)⟩, ⟨areaIndex (2,3,4),false,(5863/20000)⟩,
   ⟨areaIndex (3,4,5),false,(283979/500000)⟩, ⟨areaIndex (2,3,5),false,(10582/15625)⟩, ⟨areaIndex (0,2,5),true,(14817/50000)⟩,
   ⟨areaIndex (4,8,9),true,(311337/1000000)⟩, ⟨areaIndex (4,5,7),true,(57937/200000)⟩, ⟨areaIndex (3,5,9),true,(389993/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(5043/15625)⟩, ⟨areaIndex (2,4,8),true,(38107/125000)⟩, ⟨areaIndex (2,3,5),true,(216021/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[161, 7, 32, 195, 21, 180],⟨areaIndex (4,7,9),true,(2879/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[119, 15, 14, 196, 198, 190, 26],⟨areaIndex (3,7,9),true,(32527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[5, 183, 189, 19, 32, 14],⟨areaIndex (0,5,8),true,(11111/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[6, 184, 190, 20, 5, 7],⟨areaIndex (2,3,8),false,(503459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[7, 185, 191, 21, 203, 165],⟨areaIndex (2,4,8),false,(139389/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[8, 186, 192, 22, 16, 36],⟨areaIndex (2,5,8),true,(186487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[9, 187, 193, 23, 195, 162],⟨areaIndex (4,8,9),false,(16823/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[10, 188, 194, 24, 15, 187],⟨areaIndex (5,8,9),true,(177497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[35, 185, 22, 189, 36, 31, 42],⟨areaIndex (1,2,8),true,(38921/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[165, 1, 15, 190, 165],⟨areaIndex (5,8,9),false,(209397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 185, 9, 24, 38, 1, 213],⟨areaIndex (1,2,7),true,(157631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 186, 10, 25, 42, 5, 33],⟨areaIndex (2,5,7),true,(233781/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(233781/1000000)⟩, ⟨areaIndex (1,2,7),true,(157631/1000000)⟩, ⟨areaIndex (5,8,9),false,(209397/500000)⟩,
   ⟨areaIndex (1,2,8),true,(38921/200000)⟩, ⟨areaIndex (5,8,9),true,(177497/1000000)⟩, ⟨areaIndex (4,8,9),false,(16823/31250)⟩,
   ⟨areaIndex (2,5,8),true,(186487/1000000)⟩, ⟨areaIndex (2,4,8),false,(139389/250000)⟩, ⟨areaIndex (2,3,8),false,(503459/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(11111/100000)⟩, ⟨areaIndex (3,7,9),true,(32527/250000)⟩, ⟨areaIndex (4,7,9),true,(2879/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[25, 189],⟨areaIndex (2,4,5),true,(708021/1000000)⟩⟩, .regular ⟨.polynomial 29,[222, 13, 201],⟨areaIndex (0,3,5),true,(388421/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[220, 11, 195],⟨areaIndex (0,4,5),true,(29711/100000)⟩⟩, .regular ⟨.polynomial 30,[4, 215, 210],⟨areaIndex (1,2,4),true,(343631/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[177, 211, 4],⟨areaIndex (4,5,7),false,(107151/200000)⟩⟩, .regular ⟨.polynomial 32,[205, 15, 33],⟨areaIndex (3,5,9),true,(39017/100000)⟩⟩,
   .regular ⟨.polynomial 33,[203, 16, 193],⟨areaIndex (3,8,9),true,(79027/250000)⟩⟩, .regular ⟨.polynomial 34,[33, 18, 194],⟨areaIndex (4,8,9),true,(62369/200000)⟩⟩,
   .regular ⟨.polynomial 5,[235, 7, 25, 4, 193],⟨areaIndex (1,2,5),true,(243/1250)⟩⟩, .regular ⟨.polynomial 6,[0, 42, 224, 8, 187],⟨areaIndex (2,5,9),true,(14737/125000)⟩⟩,
   .regular ⟨.polynomial 35,[221, 0, 219, 9, 26],⟨areaIndex (2,4,9),true,(24231/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 204, 8, 210, 26],⟨areaIndex (0,5,8),true,(112251/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112251/1000000)⟩, ⟨areaIndex (2,4,9),true,(24231/200000)⟩, ⟨areaIndex (2,5,9),true,(14737/125000)⟩,
   ⟨areaIndex (1,2,5),true,(243/1250)⟩, ⟨areaIndex (4,8,9),true,(62369/200000)⟩, ⟨areaIndex (3,8,9),true,(79027/250000)⟩,
   ⟨areaIndex (3,5,9),true,(39017/100000)⟩, ⟨areaIndex (4,5,7),false,(107151/200000)⟩, ⟨areaIndex (1,2,4),true,(343631/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(29711/100000)⟩, ⟨areaIndex (0,3,5),true,(388421/1000000)⟩, ⟨areaIndex (2,4,5),true,(708021/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[211, 204, 6, 205, 27],⟨areaIndex (5,8,9),true,(88763/500000)⟩⟩, .regular ⟨.polynomial 11,[212, 5, 6, 206, 15],⟨areaIndex (3,4,8),true,(139447/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[203, 3, 201, 13, 1, 221, 21],⟨areaIndex (5,7,9),true,(167917/1000000)⟩⟩, .regular ⟨.polynomial 38,[36, 28, 9, 222, 216, 15, 183],⟨areaIndex (2,3,7),true,(27091/250000)⟩⟩,
   .regular ⟨.polynomial 39,[223, 215, 41, 37, 38, 216, 32],⟨areaIndex (4,7,8),true,(13273/125000)⟩⟩, .regular ⟨.polynomial 46,[224, 11, 30, 38, 6, 217, 33],⟨areaIndex (4,7,9),true,(1453/12500)⟩⟩,
   .regular ⟨.polynomial 17,[17, 205, 8, 1, 7, 207, 186],⟨areaIndex (2,7,8),true,(108891/1000000)⟩⟩, .regular ⟨.polynomial 41,[237, 7, 212],⟨areaIndex (0,4,5),true,(298251/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 20, 220],⟨areaIndex (2,3,5),true,(87029/200000)⟩⟩, .regular ⟨.polynomial 22,[228, 2, 4],⟨areaIndex (2,4,8),true,(12323/40000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 221, 215],⟨areaIndex (3,4,5),true,(325447/1000000)⟩⟩, .regular ⟨.polynomial 24,[223, 33, 8],⟨areaIndex (3,5,9),true,(15641/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(15641/40000)⟩, ⟨areaIndex (3,4,5),true,(325447/1000000)⟩, ⟨areaIndex (2,4,8),true,(12323/40000)⟩,
   ⟨areaIndex (2,3,5),true,(87029/200000)⟩, ⟨areaIndex (0,4,5),true,(298251/1000000)⟩, ⟨areaIndex (2,7,8),true,(108891/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1453/12500)⟩, ⟨areaIndex (4,7,8),true,(13273/125000)⟩, ⟨areaIndex (2,3,7),true,(27091/250000)⟩,
   ⟨areaIndex (5,7,9),true,(167917/1000000)⟩, ⟨areaIndex (3,4,8),true,(139447/1000000)⟩, ⟨areaIndex (5,8,9),true,(88763/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[7, 6, 211],⟨areaIndex (4,8,9),true,(9857/31250)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(298251/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(674553/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(112971/200000)⟩⟩,
   .regular ⟨.polynomial 28,[27],⟨areaIndex (2,3,4),false,(291979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[206, 231, 241, 242, 244, 238, 18],⟨areaIndex (2,7,9),true,(48359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[38, 227, 11, 14, 4, 28, 18],⟨areaIndex (0,5,7),true,(10317/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[38, 14, 12, 238, 240, 232, 24],⟨areaIndex (3,7,9),true,(65107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 225, 231, 18, 30, 12],⟨areaIndex (0,5,8),true,(3533/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 226, 232, 19, 4, 6],⟨areaIndex (2,3,8),false,(62563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 227, 233, 20, 245, 207],⟨areaIndex (2,4,8),false,(555881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 228, 234, 21, 14, 34],⟨areaIndex (2,5,8),true,(37643/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(37643/200000)⟩, ⟨areaIndex (2,4,8),false,(555881/1000000)⟩, ⟨areaIndex (2,3,8),false,(62563/125000)⟩,
   ⟨areaIndex (0,5,8),true,(3533/31250)⟩, ⟨areaIndex (3,7,9),true,(65107/500000)⟩, ⟨areaIndex (0,5,7),true,(10317/50000)⟩,
   ⟨areaIndex (2,7,9),true,(48359/500000)⟩, ⟨areaIndex (2,3,4),false,(291979/1000000)⟩, ⟨areaIndex (3,4,5),false,(112971/200000)⟩,
   ⟨areaIndex (2,3,5),false,(674553/1000000)⟩, ⟨areaIndex (0,2,5),true,(298251/1000000)⟩, ⟨areaIndex (4,8,9),true,(9857/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 229, 235, 22, 237, 204],⟨areaIndex (4,8,9),false,(134193/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 230, 236, 23, 13, 229],⟨areaIndex (5,8,9),true,(89321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[33, 227, 21, 231, 34, 29, 39],⟨areaIndex (1,2,8),true,(39441/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[207, 1, 14, 232, 207],⟨areaIndex (5,8,9),false,(414707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 227, 22, 23, 36, 1, 255],⟨areaIndex (1,2,7),true,(158989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 228, 23, 24, 40, 5, 31],⟨areaIndex (2,5,7),true,(235367/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 231],⟨areaIndex (2,4,5),true,(708741/1000000)⟩⟩, .regular ⟨.polynomial 29,[264, 12, 243],⟨areaIndex (0,3,5),true,(19617/50000)⟩⟩,
   .regular ⟨.polynomial 43,[262, 11, 237],⟨areaIndex (0,4,5),true,(18691/62500)⟩⟩, .regular ⟨.polynomial 30,[4, 257, 252],⟨areaIndex (1,2,4),true,(344989/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[219, 253, 4],⟨areaIndex (4,5,7),false,(534169/1000000)⟩⟩, .regular ⟨.polynomial 32,[247, 15, 32],⟨areaIndex (3,5,9),true,(391131/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(391131/1000000)⟩, ⟨areaIndex (4,5,7),false,(534169/1000000)⟩, ⟨areaIndex (1,2,4),true,(344989/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(18691/62500)⟩, ⟨areaIndex (0,3,5),true,(19617/50000)⟩, ⟨areaIndex (2,4,5),true,(708741/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(235367/1000000)⟩, ⟨areaIndex (1,2,7),true,(158989/1000000)⟩, ⟨areaIndex (5,8,9),false,(414707/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(39441/200000)⟩, ⟨areaIndex (5,8,9),true,(89321/500000)⟩, ⟨areaIndex (4,8,9),false,(134193/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[245, 16, 235],⟨areaIndex (3,8,9),true,(158107/500000)⟩⟩, .regular ⟨.polynomial 5,[276, 6, 23, 3, 234],⟨areaIndex (1,2,5),true,(195709/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 39, 265, 7, 228],⟨areaIndex (2,5,9),true,(29617/250000)⟩⟩, .regular ⟨.polynomial 35,[262, 0, 260, 8, 24],⟨areaIndex (2,4,9),true,(24371/200000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 245, 7, 251, 24],⟨areaIndex (0,5,8),true,(56917/500000)⟩⟩, .regular ⟨.polynomial 10,[252, 245, 5, 246, 25],⟨areaIndex (5,8,9),true,(8933/50000)⟩⟩,
   .regular ⟨.polynomial 11,[253, 29, 5, 247, 14],⟨areaIndex (3,4,8),true,(141647/1000000)⟩⟩, .regular ⟨.polynomial 16,[244, 3, 242, 12, 1, 262, 20],⟨areaIndex (5,7,9),true,(3377/20000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 26, 8, 263, 257, 14, 224],⟨areaIndex (2,3,7),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 39,[264, 256, 38, 34, 35, 257, 30],⟨areaIndex (4,7,8),true,(107831/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[265, 10, 28, 35, 6, 258, 31],⟨areaIndex (4,7,9),true,(117387/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 246, 8, 1, 7, 248, 227],⟨areaIndex (2,7,8),true,(54681/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(54681/500000)⟩, ⟨areaIndex (4,7,9),true,(117387/1000000)⟩, ⟨areaIndex (4,7,8),true,(107831/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109023/1000000)⟩, ⟨areaIndex (5,7,9),true,(3377/20000)⟩, ⟨areaIndex (3,4,8),true,(141647/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(8933/50000)⟩, ⟨areaIndex (0,5,8),true,(56917/500000)⟩, ⟨areaIndex (2,4,9),true,(24371/200000)⟩,
   ⟨areaIndex (2,5,9),true,(29617/250000)⟩, ⟨areaIndex (1,2,5),true,(195709/1000000)⟩, ⟨areaIndex (3,8,9),true,(158107/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[278, 7, 253],⟨areaIndex (0,4,5),true,(149917/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 19, 261],⟨areaIndex (2,3,5),true,(43739/100000)⟩⟩,
   .regular ⟨.polynomial 22,[269, 2, 4],⟨areaIndex (2,4,8),true,(310193/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 262, 256],⟨areaIndex (3,4,5),true,(327647/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[264, 32, 8],⟨areaIndex (3,5,9),true,(6126/15625)⟩⟩, .regular ⟨.polynomial 25,[7, 6, 252],⟨areaIndex (4,8,9),true,(159109/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(149917/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(672353/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(56261/100000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,3,4),false,(291259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[247, 272, 282, 283, 285, 279, 18],⟨areaIndex (2,7,9),true,(96811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[37, 268, 11, 14, 4, 27, 18],⟨areaIndex (0,5,7),true,(209249/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(209249/1000000)⟩, ⟨areaIndex (2,7,9),true,(96811/1000000)⟩, ⟨areaIndex (2,3,4),false,(291259/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(56261/100000)⟩, ⟨areaIndex (2,3,5),false,(672353/1000000)⟩, ⟨areaIndex (0,2,5),true,(149917/500000)⟩,
   ⟨areaIndex (4,8,9),true,(159109/500000)⟩, ⟨areaIndex (3,5,9),true,(6126/15625)⟩, ⟨areaIndex (3,4,5),true,(327647/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(310193/1000000)⟩, ⟨areaIndex (2,3,5),true,(43739/100000)⟩, ⟨areaIndex (0,4,5),true,(149917/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[37, 14, 12, 279, 281, 273, 23],⟨areaIndex (3,7,9),true,(16293/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 266, 272, 18, 29, 12],⟨areaIndex (0,5,8),true,(114417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 267, 273, 19, 4, 6],⟨areaIndex (2,3,8),false,(249109/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 268, 274, 20, 286, 248],⟨areaIndex (2,4,8),false,(554657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 269, 275, 21, 14, 33],⟨areaIndex (2,5,8),true,(11841/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 270, 276, 22, 278, 245],⟨areaIndex (4,8,9),false,(535629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 271, 277, 23, 13, 270],⟨areaIndex (5,8,9),true,(179527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[32, 268, 21, 272, 33, 29, 38],⟨areaIndex (1,2,8),true,(3106/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[248, 1, 14, 273, 248],⟨areaIndex (5,8,9),false,(411913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 268, 22, 23, 35, 1, 296],⟨areaIndex (1,2,7),true,(31987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 269, 23, 24, 39, 5, 31],⟨areaIndex (2,5,7),true,(236513/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 272],⟨areaIndex (2,4,5),true,(177303/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(177303/250000)⟩, ⟨areaIndex (2,5,7),true,(236513/1000000)⟩, ⟨areaIndex (1,2,7),true,(31987/200000)⟩,
   ⟨areaIndex (5,8,9),false,(411913/1000000)⟩, ⟨areaIndex (1,2,8),true,(3106/15625)⟩, ⟨areaIndex (5,8,9),true,(179527/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(535629/1000000)⟩, ⟨areaIndex (2,5,8),true,(11841/62500)⟩, ⟨areaIndex (2,4,8),false,(554657/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(249109/500000)⟩, ⟨areaIndex (0,5,8),true,(114417/1000000)⟩, ⟨areaIndex (3,7,9),true,(16293/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[305, 12, 284],⟨areaIndex (0,3,5),true,(395249/1000000)⟩⟩, .regular ⟨.polynomial 43,[303, 11, 278],⟨areaIndex (0,4,5),true,(300417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 298, 293],⟨areaIndex (1,2,4),true,(69187/200000)⟩⟩, .regular ⟨.polynomial 44,[260, 294, 4],⟨areaIndex (4,5,7),false,(533023/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[288, 15, 32],⟨areaIndex (3,5,9),true,(196097/500000)⟩⟩, .regular ⟨.polynomial 33,[286, 16, 276],⟨areaIndex (3,8,9),true,(39543/125000)⟩⟩,
   .regular ⟨.polynomial 5,[317, 6, 23, 3, 275],⟨areaIndex (1,2,5),true,(196721/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 39, 306, 7, 269],⟨areaIndex (2,5,9),true,(11887/100000)⟩⟩,
   .regular ⟨.polynomial 35,[303, 0, 301, 8, 24],⟨areaIndex (2,4,9),true,(122401/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 286, 7, 292, 24],⟨areaIndex (0,5,8),true,(57497/500000)⟩⟩,
   .regular ⟨.polynomial 10,[293, 286, 5, 287, 25],⟨areaIndex (5,8,9),true,(44887/250000)⟩⟩, .regular ⟨.polynomial 11,[294, 29, 5, 288, 14],⟨areaIndex (3,4,8),true,(35817/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(35817/250000)⟩, ⟨areaIndex (5,8,9),true,(44887/250000)⟩, ⟨areaIndex (0,5,8),true,(57497/500000)⟩,
   ⟨areaIndex (2,4,9),true,(122401/1000000)⟩, ⟨areaIndex (2,5,9),true,(11887/100000)⟩, ⟨areaIndex (1,2,5),true,(196721/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(39543/125000)⟩, ⟨areaIndex (3,5,9),true,(196097/500000)⟩, ⟨areaIndex (4,5,7),false,(533023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(69187/200000)⟩, ⟨areaIndex (0,4,5),true,(300417/1000000)⟩, ⟨areaIndex (0,3,5),true,(395249/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[285, 3, 283, 12, 1, 303, 20],⟨areaIndex (5,7,9),true,(84771/500000)⟩⟩, .regular ⟨.polynomial 38,[33, 26, 8, 304, 298, 14, 265],⟨areaIndex (2,3,7),true,(109569/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[305, 297, 38, 34, 35, 298, 30],⟨areaIndex (4,7,8),true,(109063/1000000)⟩⟩, .regular ⟨.polynomial 46,[306, 10, 28, 35, 6, 299, 31],⟨areaIndex (4,7,9),true,(29589/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 287, 8, 1, 7, 289, 268],⟨areaIndex (2,7,8),true,(27427/250000)⟩⟩, .regular ⟨.polynomial 41,[319, 7, 294],⟨areaIndex (0,4,5),true,(150497/500000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 19, 302],⟨areaIndex (2,3,5),true,(219541/500000)⟩⟩, .regular ⟨.polynomial 22,[310, 2, 4],⟨areaIndex (2,4,8),true,(311771/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 303, 297],⟨areaIndex (3,4,5),true,(82317/250000)⟩⟩, .regular ⟨.polynomial 24,[305, 32, 8],⟨areaIndex (3,5,9),true,(196443/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 6, 293],⟨areaIndex (4,8,9),true,(320419/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(150497/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(150497/500000)⟩, ⟨areaIndex (4,8,9),true,(320419/1000000)⟩, ⟨areaIndex (3,5,9),true,(196443/500000)⟩,
   ⟨areaIndex (3,4,5),true,(82317/250000)⟩, ⟨areaIndex (2,4,8),true,(311771/1000000)⟩, ⟨areaIndex (2,3,5),true,(219541/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150497/500000)⟩, ⟨areaIndex (2,7,8),true,(27427/250000)⟩, ⟨areaIndex (4,7,9),true,(29589/250000)⟩,
   ⟨areaIndex (4,7,8),true,(109063/1000000)⟩, ⟨areaIndex (2,3,7),true,(109569/1000000)⟩, ⟨areaIndex (5,7,9),true,(84771/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(167683/250000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(280459/500000)⟩⟩,
   .regular ⟨.polynomial 28,[26],⟨areaIndex (2,3,4),false,(72697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[288, 313, 323, 324, 326, 320, 18],⟨areaIndex (2,7,9),true,(96883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[37, 309, 11, 14, 4, 27, 18],⟨areaIndex (0,5,7),true,(105713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[37, 14, 12, 320, 322, 314, 23],⟨areaIndex (3,7,9),true,(8153/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 307, 313, 18, 29, 12],⟨areaIndex (0,5,8),true,(28859/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 308, 314, 19, 4, 6],⟨areaIndex (2,3,8),false,(496531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 309, 315, 20, 327, 289],⟨areaIndex (2,4,8),false,(553729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 310, 316, 21, 14, 33],⟨areaIndex (2,5,8),true,(95193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 311, 317, 22, 319, 286],⟨areaIndex (4,8,9),false,(267381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 312, 318, 23, 13, 311],⟨areaIndex (5,8,9),true,(36041/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(36041/200000)⟩, ⟨areaIndex (4,8,9),false,(267381/500000)⟩, ⟨areaIndex (2,5,8),true,(95193/500000)⟩,
   ⟨areaIndex (2,4,8),false,(553729/1000000)⟩, ⟨areaIndex (2,3,8),false,(496531/1000000)⟩, ⟨areaIndex (0,5,8),true,(28859/250000)⟩,
   ⟨areaIndex (3,7,9),true,(8153/62500)⟩, ⟨areaIndex (0,5,7),true,(105713/500000)⟩, ⟨areaIndex (2,7,9),true,(96883/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(72697/250000)⟩, ⟨areaIndex (3,4,5),false,(280459/500000)⟩, ⟨areaIndex (2,3,5),false,(167683/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[32, 309, 21, 313, 33, 29, 38],⟨areaIndex (1,2,8),true,(99957/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[289, 1, 14, 314, 289],⟨areaIndex (5,8,9),false,(25607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 309, 22, 23, 35, 1, 337],⟨areaIndex (1,2,7),true,(3213/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 310, 23, 24, 39, 5, 31],⟨areaIndex (2,5,7),true,(59341/250000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 313],⟨areaIndex (2,4,5),true,(354779/500000)⟩⟩, .regular ⟨.polynomial 29,[346, 12, 325],⟨areaIndex (0,3,5),true,(198713/500000)⟩⟩,
   .regular ⟨.polynomial 43,[344, 11, 319],⟨areaIndex (0,4,5),true,(75359/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 339, 334],⟨areaIndex (1,2,4),true,(6933/20000)⟩⟩,
   .regular ⟨.polynomial 44,[301, 335, 4],⟨areaIndex (4,5,7),false,(133043/250000)⟩⟩, .regular ⟨.polynomial 32,[329, 15, 32],⟨areaIndex (3,5,9),true,(39299/100000)⟩⟩,
   .regular ⟨.polynomial 33,[327, 16, 317],⟨areaIndex (3,8,9),true,(9889/31250)⟩⟩, .regular ⟨.polynomial 5,[358, 6, 23, 3, 316],⟨areaIndex (1,2,5),true,(98737/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(98737/500000)⟩, ⟨areaIndex (3,8,9),true,(9889/31250)⟩, ⟨areaIndex (3,5,9),true,(39299/100000)⟩,
   ⟨areaIndex (4,5,7),false,(133043/250000)⟩, ⟨areaIndex (1,2,4),true,(6933/20000)⟩, ⟨areaIndex (0,4,5),true,(75359/250000)⟩,
   ⟨areaIndex (0,3,5),true,(198713/500000)⟩, ⟨areaIndex (2,4,5),true,(354779/500000)⟩, ⟨areaIndex (2,5,7),true,(59341/250000)⟩,
   ⟨areaIndex (1,2,7),true,(3213/20000)⟩, ⟨areaIndex (5,8,9),false,(25607/62500)⟩, ⟨areaIndex (1,2,8),true,(99957/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[24, 39, 354, 7, 317],⟨areaIndex (2,5,9),true,(119219/1000000)⟩⟩, .regular ⟨.polynomial 35,[344, 0, 342, 8, 24],⟨areaIndex (2,4,9),true,(1919/15625)⟩⟩,
   .regular ⟨.polynomial 37,[8, 327, 7, 333, 24],⟨areaIndex (0,5,8),true,(115871/1000000)⟩⟩, .regular ⟨.polynomial 10,[334, 327, 5, 328, 25],⟨areaIndex (5,8,9),true,(90111/500000)⟩⟩,
   .regular ⟨.polynomial 11,[335, 29, 5, 329, 14],⟨areaIndex (3,4,8),true,(144561/1000000)⟩⟩, .regular ⟨.polynomial 16,[326, 3, 324, 12, 1, 344, 20],⟨areaIndex (5,7,9),true,(170067/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 26, 8, 345, 339, 14, 306],⟨areaIndex (2,3,7),true,(54987/500000)⟩⟩, .regular ⟨.polynomial 39,[346, 338, 38, 34, 35, 339, 30],⟨areaIndex (4,7,8),true,(109979/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[347, 10, 28, 35, 6, 340, 31],⟨areaIndex (4,7,9),true,(119079/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 328, 8, 1, 7, 330, 309],⟨areaIndex (2,7,8),true,(109973/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[360, 7, 335],⟨areaIndex (0,4,5),true,(301871/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 19, 343],⟨areaIndex (2,3,5),true,(220169/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(220169/500000)⟩, ⟨areaIndex (0,4,5),true,(301871/1000000)⟩, ⟨areaIndex (2,7,8),true,(109973/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(119079/1000000)⟩, ⟨areaIndex (4,7,8),true,(109979/1000000)⟩, ⟨areaIndex (2,3,7),true,(54987/500000)⟩,
   ⟨areaIndex (5,7,9),true,(170067/1000000)⟩, ⟨areaIndex (3,4,8),true,(144561/1000000)⟩, ⟨areaIndex (5,8,9),true,(90111/500000)⟩,
   ⟨areaIndex (0,5,8),true,(115871/1000000)⟩, ⟨areaIndex (2,4,9),true,(1919/15625)⟩, ⟨areaIndex (2,5,9),true,(119219/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[351, 2, 4],⟨areaIndex (2,4,8),true,(39119/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 344, 338],⟨areaIndex (3,4,5),true,(330561/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[346, 32, 8],⟨areaIndex (3,5,9),true,(78703/200000)⟩⟩, .regular ⟨.polynomial 25,[7, 6, 334],⟨areaIndex (4,8,9),true,(161029/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(301871/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(669439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (3,4,5),false,(279831/500000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,3,4),false,(145221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[329, 354, 364, 365, 367, 361, 18],⟨areaIndex (2,7,9),true,(48469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[37, 350, 11, 14, 4, 27, 18],⟨areaIndex (0,5,7),true,(53267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[37, 14, 12, 361, 363, 355, 23],⟨areaIndex (3,7,9),true,(4079/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 348, 354, 18, 29, 12],⟨areaIndex (0,5,8),true,(116203/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116203/1000000)⟩, ⟨areaIndex (3,7,9),true,(4079/31250)⟩, ⟨areaIndex (0,5,7),true,(53267/250000)⟩,
   ⟨areaIndex (2,7,9),true,(48469/500000)⟩, ⟨areaIndex (2,3,4),false,(145221/500000)⟩, ⟨areaIndex (3,4,5),false,(279831/500000)⟩,
   ⟨areaIndex (2,3,5),false,(669439/1000000)⟩, ⟨areaIndex (0,2,5),true,(301871/1000000)⟩, ⟨areaIndex (4,8,9),true,(161029/500000)⟩,
   ⟨areaIndex (3,5,9),true,(78703/200000)⟩, ⟨areaIndex (3,4,5),true,(330561/1000000)⟩, ⟨areaIndex (2,4,8),true,(39119/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 349, 355, 19, 4, 6],⟨areaIndex (2,3,8),false,(495219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 350, 356, 20, 368, 330],⟨areaIndex (2,4,8),false,(138259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 351, 357, 21, 14, 33],⟨areaIndex (2,5,8),true,(4777/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 352, 358, 22, 360, 327],⟨areaIndex (4,8,9),false,(106823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 353, 359, 23, 13, 352],⟨areaIndex (5,8,9),true,(90357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[32, 350, 21, 354, 33, 29, 38],⟨areaIndex (1,2,8),true,(50191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[330, 1, 14, 355, 330],⟨areaIndex (5,8,9),false,(408073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 350, 22, 23, 35, 1, 378],⟨areaIndex (1,2,7),true,(161191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 351, 23, 24, 39, 5, 31],⟨areaIndex (2,5,7),true,(238029/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 354],⟨areaIndex (2,4,5),true,(709823/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[387, 12, 366],⟨areaIndex (0,3,5),true,(99767/250000)⟩⟩, .regular ⟨.polynomial 43,[385, 11, 360],⟨areaIndex (0,4,5),true,(302203/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302203/1000000)⟩, ⟨areaIndex (0,3,5),true,(99767/250000)⟩, ⟨areaIndex (2,4,5),true,(709823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(238029/1000000)⟩, ⟨areaIndex (1,2,7),true,(161191/1000000)⟩, ⟨areaIndex (5,8,9),false,(408073/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50191/250000)⟩, ⟨areaIndex (5,8,9),true,(90357/500000)⟩, ⟨areaIndex (4,8,9),false,(106823/200000)⟩,
   ⟨areaIndex (2,5,8),true,(4777/25000)⟩, ⟨areaIndex (2,4,8),false,(138259/250000)⟩, ⟨areaIndex (2,3,8),false,(495219/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[4, 380, 375],⟨areaIndex (1,2,4),true,(347191/1000000)⟩⟩, .regular ⟨.polynomial 44,[342, 376, 4],⟨areaIndex (4,5,7),false,(531507/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[370, 15, 32],⟨areaIndex (3,5,9),true,(78719/200000)⟩⟩, .regular ⟨.polynomial 33,[368, 16, 358],⟨areaIndex (3,8,9),true,(19783/62500)⟩⟩,
   .regular ⟨.polynomial 5,[399, 6, 23, 3, 357],⟨areaIndex (1,2,5),true,(49511/250000)⟩⟩, .regular ⟨.polynomial 47,[24, 39, 395, 7, 358],⟨areaIndex (2,5,9),true,(119517/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[385, 0, 383, 8, 24],⟨areaIndex (2,4,9),true,(7697/62500)⟩⟩, .regular ⟨.polynomial 37,[8, 368, 7, 374, 24],⟨areaIndex (0,5,8),true,(116531/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[375, 368, 5, 369, 25],⟨areaIndex (5,8,9),true,(180727/1000000)⟩⟩, .regular ⟨.polynomial 11,[376, 29, 5, 370, 14],⟨areaIndex (3,4,8),true,(72767/500000)⟩⟩,
   .regular ⟨.polynomial 16,[367, 3, 365, 12, 1, 385, 20],⟨areaIndex (5,7,9),true,(85233/500000)⟩⟩, .regular ⟨.polynomial 38,[33, 26, 8, 386, 380, 14, 347],⟨areaIndex (2,3,7),true,(27573/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(27573/250000)⟩, ⟨areaIndex (5,7,9),true,(85233/500000)⟩, ⟨areaIndex (3,4,8),true,(72767/500000)⟩,
   ⟨areaIndex (5,8,9),true,(180727/1000000)⟩, ⟨areaIndex (0,5,8),true,(116531/1000000)⟩, ⟨areaIndex (2,4,9),true,(7697/62500)⟩,
   ⟨areaIndex (2,5,9),true,(119517/1000000)⟩, ⟨areaIndex (1,2,5),true,(49511/250000)⟩, ⟨areaIndex (3,8,9),true,(19783/62500)⟩,
   ⟨areaIndex (3,5,9),true,(78719/200000)⟩, ⟨areaIndex (4,5,7),false,(531507/1000000)⟩, ⟨areaIndex (1,2,4),true,(347191/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[387, 379, 38, 34, 35, 380, 30],⟨areaIndex (4,7,8),true,(110699/1000000)⟩⟩, .regular ⟨.polynomial 46,[388, 10, 28, 35, 6, 381, 31],⟨areaIndex (4,7,9),true,(59827/500000)⟩⟩,
   .regular ⟨.polynomial 48,[406, 371, 15, 40, 33, 379, 32],⟨areaIndex (0,7,8),true,(147463/1000000)⟩⟩, .regular ⟨.polynomial 17,[17, 370, 9, 2, 8, 372, 351],⟨areaIndex (2,7,8),true,(22037/200000)⟩⟩,
   .regular ⟨.polynomial 49,[405, 1, 381],⟨areaIndex (0,3,8),true,(333463/1000000)⟩⟩, .regular ⟨.polynomial 41,[403, 9, 378],⟨areaIndex (0,4,5),true,(302531/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 21, 386],⟨areaIndex (2,3,5),true,(441321/1000000)⟩⟩, .regular ⟨.polynomial 22,[394, 3, 6],⟨areaIndex (2,4,8),true,(78471/250000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 387, 381],⟨areaIndex (3,4,5),true,(165767/500000)⟩⟩, .regular ⟨.polynomial 24,[389, 34, 10],⟨areaIndex (3,5,9),true,(196997/500000)⟩⟩,
   .regular ⟨.polynomial 42,[383, 9, 379],⟨areaIndex (4,5,7),true,(296699/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 378],⟨areaIndex (4,8,9),true,(323353/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(323353/1000000)⟩, ⟨areaIndex (4,5,7),true,(296699/1000000)⟩, ⟨areaIndex (3,5,9),true,(196997/500000)⟩,
   ⟨areaIndex (3,4,5),true,(165767/500000)⟩, ⟨areaIndex (2,4,8),true,(78471/250000)⟩, ⟨areaIndex (2,3,5),true,(441321/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(302531/1000000)⟩, ⟨areaIndex (0,3,8),true,(333463/1000000)⟩, ⟨areaIndex (2,7,8),true,(22037/200000)⟩,
   ⟨areaIndex (0,7,8),true,(147463/1000000)⟩, ⟨areaIndex (4,7,9),true,(59827/500000)⟩, ⟨areaIndex (4,7,8),true,(110699/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(302531/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,5),false,(334233/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (3,4,5),false,(558679/1000000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (2,3,4),false,(290177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[373, 398, 408, 409, 411, 405, 21],⟨areaIndex (2,7,9),true,(48491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 394, 13, 17, 4, 30, 21],⟨areaIndex (0,5,7),true,(53581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[40, 17, 14, 405, 407, 399, 26],⟨areaIndex (3,7,9),true,(130589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[4, 392, 398, 21, 423, 422, 6],⟨areaIndex (0,2,8),true,(337279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[5, 393, 399, 22, 33, 14],⟨areaIndex (0,5,8),true,(116791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[6, 394, 400, 23, 5, 7],⟨areaIndex (2,3,8),false,(494219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[7, 395, 401, 24, 413, 375],⟨areaIndex (2,4,8),false,(552491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[8, 396, 402, 25, 16, 37],⟨areaIndex (2,5,8),true,(23953/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23953/125000)⟩, ⟨areaIndex (2,4,8),false,(552491/1000000)⟩, ⟨areaIndex (2,3,8),false,(494219/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(116791/1000000)⟩, ⟨areaIndex (0,2,8),true,(337279/1000000)⟩, ⟨areaIndex (3,7,9),true,(130589/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(53581/250000)⟩, ⟨areaIndex (2,7,9),true,(48491/500000)⟩, ⟨areaIndex (2,3,4),false,(290177/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(558679/1000000)⟩, ⟨areaIndex (2,3,5),false,(334233/500000)⟩, ⟨areaIndex (0,2,5),true,(302531/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[9, 397, 403, 26, 405, 372],⟨areaIndex (4,8,9),false,(266803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[10, 398, 404, 27, 15, 397],⟨areaIndex (5,8,9),true,(181111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[36, 395, 25, 399, 37, 33, 42],⟨areaIndex (1,2,8),true,(201411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[375, 1, 15, 400, 375],⟨areaIndex (5,8,9),false,(203389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 395, 26, 27, 39, 1, 423],⟨areaIndex (1,2,7),true,(161611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[4, 396, 27, 28, 43, 5, 35],⟨areaIndex (2,5,7),true,(29821/125000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 399],⟨areaIndex (2,4,5),true,(142007/200000)⟩⟩, .regular ⟨.polynomial 29,[432, 13, 411],⟨areaIndex (0,3,5),true,(100081/250000)⟩⟩,
   .regular ⟨.polynomial 43,[430, 11, 405],⟨areaIndex (0,4,5),true,(302791/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 425, 420],⟨areaIndex (1,2,4),true,(347611/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 4, 414],⟨areaIndex (2,3,5),true,(22093/50000)⟩⟩, .regular ⟨.polynomial 44,[388, 422, 5],⟨areaIndex (4,5,7),false,(66371/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(66371/125000)⟩, ⟨areaIndex (2,3,5),true,(22093/50000)⟩, ⟨areaIndex (1,2,4),true,(347611/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(302791/1000000)⟩, ⟨areaIndex (0,3,5),true,(100081/250000)⟩, ⟨areaIndex (2,4,5),true,(142007/200000)⟩,
   ⟨areaIndex (2,5,7),true,(29821/125000)⟩, ⟨areaIndex (1,2,7),true,(161611/1000000)⟩, ⟨areaIndex (5,8,9),false,(203389/500000)⟩,
   ⟨areaIndex (1,2,8),true,(201411/1000000)⟩, ⟨areaIndex (5,8,9),true,(181111/1000000)⟩, ⟨areaIndex (4,8,9),false,(266803/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[416, 17, 37],⟨areaIndex (3,5,9),true,(78811/200000)⟩⟩, .regular ⟨.polynomial 33,[414, 18, 404],⟨areaIndex (3,8,9),true,(316589/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 43, 440, 7, 403],⟨areaIndex (2,5,9),true,(14969/125000)⟩⟩, .regular ⟨.polynomial 35,[430, 0, 428, 8, 25],⟨areaIndex (2,4,9),true,(123409/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 388, 0, 31, 9],⟨areaIndex (3,4,9),false,(139387/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 414, 8, 420, 26],⟨areaIndex (0,5,8),true,(117043/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 415, 11, 421, 27],⟨areaIndex (2,5,8),true,(191749/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 391, 4, 34, 12],⟨areaIndex (3,5,9),false,(28761/40000)⟩⟩,
   .regular ⟨.polynomial 10,[423, 416, 7, 417, 29],⟨areaIndex (5,8,9),true,(90561/500000)⟩⟩, .regular ⟨.polynomial 11,[424, 33, 7, 418, 17],⟨areaIndex (3,4,8),true,(146307/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[415, 6, 413, 15, 1, 433, 23],⟨areaIndex (5,7,9),true,(8539/50000)⟩⟩, .regular ⟨.polynomial 38,[38, 30, 10, 434, 428, 17, 395],⟨areaIndex (2,3,7),true,(110537/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(110537/1000000)⟩, ⟨areaIndex (5,7,9),true,(8539/50000)⟩, ⟨areaIndex (3,4,8),true,(146307/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(90561/500000)⟩, ⟨areaIndex (3,5,9),false,(28761/40000)⟩, ⟨areaIndex (2,5,8),true,(191749/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(117043/1000000)⟩, ⟨areaIndex (3,4,9),false,(139387/500000)⟩, ⟨areaIndex (2,4,9),true,(123409/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14969/125000)⟩, ⟨areaIndex (3,8,9),true,(316589/1000000)⟩, ⟨areaIndex (3,5,9),true,(78811/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 53,[19, 427, 44, 442, 21, 428, 34],⟨areaIndex (1,7,8),true,(63467/500000)⟩⟩, .regular ⟨.polynomial 39,[436, 428, 45, 40, 41, 429, 35],⟨areaIndex (4,7,8),true,(22251/200000)⟩⟩,
   .regular ⟨.polynomial 46,[437, 13, 33, 41, 10, 430, 36],⟨areaIndex (4,7,9),true,(120091/1000000)⟩⟩, .regular ⟨.polynomial 54,[457, 40, 19, 443, 456, 433, 407],⟨areaIndex (0,4,7),true,(23383/250000)⟩⟩,
   .regular ⟨.polynomial 48,[456, 421, 20, 48, 39, 429, 38],⟨areaIndex (0,7,8),true,(148103/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 420, 14, 3, 13, 422, 401],⟨areaIndex (2,7,8),true,(110351/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[458, 421, 49, 37, 34, 35, 32],⟨areaIndex (0,7,9),true,(26087/125000)⟩⟩, .regular ⟨.polynomial 56,[456, 3, 437],⟨areaIndex (0,3,4),true,(69883/250000)⟩⟩,
   .regular ⟨.polynomial 49,[457, 3, 433],⟨areaIndex (0,3,8),true,(334103/1000000)⟩⟩, .regular ⟨.polynomial 41,[455, 15, 430],⟨areaIndex (0,4,5),true,(303043/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 28, 438],⟨areaIndex (2,3,5),true,(88421/200000)⟩⟩, .regular ⟨.polynomial 57,[45, 413, 22],⟨areaIndex (2,5,9),false,(284883/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(284883/500000)⟩, ⟨areaIndex (2,3,5),true,(88421/200000)⟩, ⟨areaIndex (0,4,5),true,(303043/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(334103/1000000)⟩, ⟨areaIndex (0,3,4),true,(69883/250000)⟩, ⟨areaIndex (0,7,9),true,(26087/125000)⟩,
   ⟨areaIndex (2,7,8),true,(110351/1000000)⟩, ⟨areaIndex (0,7,8),true,(148103/1000000)⟩, ⟨areaIndex (0,4,7),true,(23383/250000)⟩,
   ⟨areaIndex (4,7,9),true,(120091/1000000)⟩, ⟨areaIndex (4,7,8),true,(22251/200000)⟩, ⟨areaIndex (1,7,8),true,(63467/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[447, 6, 10],⟨areaIndex (2,4,8),true,(157303/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 440, 434],⟨areaIndex (3,4,5),true,(332307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[442, 43, 15],⟨areaIndex (3,5,9),true,(394369/1000000)⟩⟩, .regular ⟨.polynomial 42,[436, 13, 432],⟨areaIndex (4,5,7),true,(59451/200000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 13, 431],⟨areaIndex (4,8,9),true,(162173/500000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(303043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,5),false,(667693/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (3,4,5),false,(111579/200000)⟩⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (2,3,4),false,(57993/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[426, 451, 461, 462, 464, 458, 29],⟨areaIndex (2,7,9),true,(12127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[48, 447, 16, 22, 4, 38, 28],⟨areaIndex (0,5,7),true,(43059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[49, 448, 17, 23, 462, 48],⟨areaIndex (2,4,7),false,(29447/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(29447/100000)⟩, ⟨areaIndex (0,5,7),true,(43059/200000)⟩, ⟨areaIndex (2,7,9),true,(12127/125000)⟩,
   ⟨areaIndex (2,3,4),false,(57993/200000)⟩, ⟨areaIndex (3,4,5),false,(111579/200000)⟩, ⟨areaIndex (2,3,5),false,(667693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(303043/1000000)⟩, ⟨areaIndex (4,8,9),true,(162173/500000)⟩, ⟨areaIndex (4,5,7),true,(59451/200000)⟩,
   ⟨areaIndex (3,5,9),true,(394369/1000000)⟩, ⟨areaIndex (3,4,5),true,(332307/1000000)⟩, ⟨areaIndex (2,4,8),true,(157303/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[425, 8, 42, 459, 437, 14],⟨areaIndex (0,4,7),false,(249147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[426, 446, 30, 12, 437, 434],⟨areaIndex (0,5,8),false,(240337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[51, 24, 20, 461, 463, 455, 36],⟨areaIndex (3,7,9),true,(32659/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[7, 448, 454, 29, 438, 437],⟨areaIndex (0,3,8),false,(351759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[8, 449, 455, 30, 44, 18],⟨areaIndex (0,5,8),true,(117249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, true⟩,[9, 450, 456, 31, 478, 4, 394],⟨areaIndex (0,7,8),false,(129393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[10, 451, 457, 32, 469, 431],⟨areaIndex (2,4,8),false,(110411/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[11, 452, 458, 33, 11],⟨areaIndex (3,4,8),false,(74379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 453, 459, 34, 39, 36],⟨areaIndex (3,8,9),false,(32861/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[13, 454, 460, 35, 462, 429],⟨areaIndex (4,8,9),false,(533199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[14, 455, 461, 36, 19, 454],⟨areaIndex (5,8,9),true,(45357/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[2, 450, 8, 460, 2],⟨areaIndex (3,7,9),false,(5309/15625)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(5309/15625)⟩, ⟨areaIndex (5,8,9),true,(45357/250000)⟩, ⟨areaIndex (4,8,9),false,(533199/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(32861/62500)⟩, ⟨areaIndex (3,4,8),false,(74379/200000)⟩, ⟨areaIndex (2,4,8),false,(110411/200000)⟩,
   ⟨areaIndex (0,7,8),false,(129393/250000)⟩, ⟨areaIndex (0,5,8),true,(117249/1000000)⟩, ⟨areaIndex (0,3,8),false,(351759/500000)⟩,
   ⟨areaIndex (3,7,9),true,(32659/250000)⟩, ⟨areaIndex (0,5,8),false,(240337/500000)⟩, ⟨areaIndex (0,4,7),false,(249147/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,9, false⟩,[3, 451, 9, 461, 465, 2],⟨areaIndex (4,7,9),false,(82031/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[49, 454, 35, 458, 45, 46, 15],⟨areaIndex (2,8,9),true,(53201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, true⟩,[434, 39, 35, 22, 438, 26],⟨areaIndex (2,7,9),false,(168303/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[435, 4, 22, 460, 435],⟨areaIndex (5,8,9),false,(81157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,8, true⟩,[6, 455, 37, 38, 6],⟨areaIndex (4,7,8),false,(80027/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(80027/250000)⟩, ⟨areaIndex (5,8,9),false,(81157/200000)⟩, ⟨areaIndex (2,7,9),false,(168303/500000)⟩,
   ⟨areaIndex (2,8,9),true,(53201/500000)⟩, ⟨areaIndex (4,7,9),false,(82031/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(281153/500000)⟩,
   ⟨areaIndex (0,2,4),false,(107817/125000)⟩, ⟨areaIndex (0,3,4),true,(69883/250000)⟩, ⟨areaIndex (0,3,5),true,(100081/250000)⟩,
   ⟨areaIndex (0,3,5),false,(877253/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(334103/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(351759/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(43059/200000)⟩,
   ⟨areaIndex (0,5,7),false,(337539/500000)⟩, ⟨areaIndex (0,5,8),true,(117249/1000000)⟩, ⟨areaIndex (0,5,8),false,(240337/500000)⟩,
   ⟨areaIndex (0,7,8),true,(148103/1000000)⟩, ⟨areaIndex (0,7,8),false,(129393/250000)⟩, ⟨areaIndex (0,7,9),true,(26087/125000)⟩,
   ⟨areaIndex (0,7,9),false,(13487722561/25000000000)⟩, ⟨areaIndex (1,2,4),true,(347611/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(63467/500000)⟩, ⟨areaIndex (2,3,4),true,(17183/125000)⟩,
   ⟨areaIndex (2,3,4),false,(57993/200000)⟩, ⟨areaIndex (2,3,5),false,(667693/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(142007/200000)⟩, ⟨areaIndex (2,4,5),false,(107817/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(29447/100000)⟩, ⟨areaIndex (2,4,8),true,(157303/500000)⟩, ⟨areaIndex (2,4,8),false,(110411/200000)⟩,
   ⟨areaIndex (2,4,9),true,(123409/1000000)⟩, ⟨areaIndex (2,4,9),false,(218847/500000)⟩, ⟨areaIndex (2,7,8),true,(110351/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(131343/500000)⟩, ⟨areaIndex (2,7,9),true,(12127/125000)⟩, ⟨areaIndex (2,7,9),false,(168303/500000)⟩,
   ⟨areaIndex (2,8,9),true,(53201/500000)⟩, ⟨areaIndex (3,4,5),true,(332307/1000000)⟩, ⟨areaIndex (3,4,5),false,(111579/200000)⟩,
   ⟨areaIndex (3,4,8),true,(146307/1000000)⟩, ⟨areaIndex (3,4,8),false,(74379/200000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(394369/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(32659/250000)⟩, ⟨areaIndex (3,7,9),false,(5309/15625)⟩, ⟨areaIndex (3,8,9),true,(316589/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59451/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,7,8),true,(22251/200000)⟩, ⟨areaIndex (4,7,8),false,(80027/250000)⟩, ⟨areaIndex (4,7,9),true,(120091/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(82031/250000)⟩, ⟨areaIndex (4,8,9),true,(162173/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(223281/1000000)⟩, ⟨areaIndex (5,7,9),true,(8539/50000)⟩, ⟨areaIndex (5,8,9),true,(45357/250000)⟩,
   ⟨areaIndex (5,8,9),false,(81157/200000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmmStage0
