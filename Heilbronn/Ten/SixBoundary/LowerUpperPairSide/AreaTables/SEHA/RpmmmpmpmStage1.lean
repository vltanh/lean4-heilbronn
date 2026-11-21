module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(261389/1000000)), ((21139/200000),(86437/250000)), ((15593/31250),(881577/1000000)), ((490223/1000000),(907/1000)), ((48269/250000),(251841/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((29757/62500),(819731/1000000)), ((388999/1000000),(137623/200000)), ((60753/250000),(462197/1000000)), ((63503/125000),(764471/1000000)), ((836519/1000000),(1)), ((119863/1000000),(474143/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(15487465977/62500000000)⟩, ⟨areaIndex (3,5,9),false,(802340733/1000000000)⟩, ⟨areaIndex (3,4,8),false,(12260724807/31250000000)⟩,
   ⟨areaIndex (2,5,9),false,(23050311799/31250000000)⟩, ⟨areaIndex (2,3,8),false,(669709404233/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(883831251197/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(851468824037/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(3466287973/6250000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(5053933579/6250000000)⟩, ⟨areaIndex (0,1,3),false,(121151928007/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(176811162803/1000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(4387281983/6250000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(231077499003/500000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(13333683753/125000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(952074223/3125000000)⟩, ⟨areaIndex (0,1,9),true,(100267676897/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(116168748803/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(795041001/5000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (15487465977/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (802340733/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (12260724807/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (23050311799/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (669709404233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (883831251197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (851468824037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (3466287973/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (5053933579/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (121151928007/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (176811162803/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (4387281983/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (231077499003/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (13333683753/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (952074223/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (100267676897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (116168748803/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (795041001/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 3 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 7 1 4 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 3 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 1 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,7,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,7,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,5,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,5,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 7 0 4 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 9 1 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 2 3 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,3,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,5,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (3,4,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (1,5,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 1 4 3 5 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 9 1 3 4 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,4,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,5,8,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,3,8,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,4,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (3,4,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,4,7) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (0,4,9) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,4,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,4,8,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (4,5,7,9)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (1,3,4) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 3 7 0 1 8 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 9 3 4 7 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 0 3 2 5 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,3,5,8)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (0,3,5) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (1,3,5) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 3 8 0 1 2 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((1),[(4,5,9),(4,8,9)]), ((-2697/5000),[(4,5,9)]), ((2697/5000),[(4,5,8)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 9) (c := 8) (d := 5) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation98 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 3 7 1 2 4 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def terms100 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation101 : Relation := .fan (0,3,4) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 0 2 1 3 8 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 0 8 1 2 3 4

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 5 7 1 3 4 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 5 9 0 3 4 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (0,2,4,8)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,3,4,9)

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (1,3,5,7)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (2,5,7,8)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .fan (0,3,5) 8

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .fan (1,3,5) 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .fan (2,4,5) 8

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 3 8 4 5 7 9

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 5 7 0 3 4 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 5 9 1 3 4 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (1,3,7,9)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .affine (2,3,5,7)

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .affine (3,5,7,9)

def clause122 : Clause := [(relation122.index facts false).getD []]

def terms123 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause123 : Clause := [(terms123.index facts).getD []]

theorem clause123_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause123).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms123 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms123,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   clause100_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   clause123_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 23],⟨areaIndex (4,7,8),false,(10439/50000)⟩⟩, .regular ⟨.polynomial 1,[6, 38, 19],⟨areaIndex (1,8,9),false,(63979/125000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 41, 55, 45, 15],⟨areaIndex (1,2,5),true,(1907/12500)⟩⟩, .regular ⟨.polynomial 3,[0, 37, 44, 38, 6],⟨areaIndex (1,2,3),true,(6671/62500)⟩⟩,
   .regular ⟨.polynomial 4,[55, 30, 52, 39, 15],⟨areaIndex (2,3,7),true,(26381/250000)⟩⟩, .regular ⟨.polynomial 5,[56, 27, 52, 39, 9],⟨areaIndex (0,3,9),true,(82833/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 31, 53, 34, 17],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 30, 55, 0, 17],⟨areaIndex (3,4,7),true,(66807/500000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 26, 53, 45, 13],⟨areaIndex (0,4,8),true,(1714/15625)⟩⟩, .regular ⟨.polynomial 9,[59, 27, 0, 36, 18],⟨areaIndex (3,4,8),true,(115793/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 24, 33, 29, 9],⟨areaIndex (3,7,9),true,(6309/62500)⟩⟩, .regular ⟨.polynomial 11,[43, 26, 41, 29, 11],⟨areaIndex (2,8,9),true,(34903/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(34903/250000)⟩, ⟨areaIndex (3,7,9),true,(6309/62500)⟩, ⟨areaIndex (3,4,8),true,(115793/500000)⟩,
   ⟨areaIndex (0,4,8),true,(1714/15625)⟩, ⟨areaIndex (3,4,7),true,(66807/500000)⟩, ⟨areaIndex (3,4,8),true,(25703/250000)⟩,
   ⟨areaIndex (0,3,9),true,(82833/500000)⟩, ⟨areaIndex (2,3,7),true,(26381/250000)⟩, ⟨areaIndex (1,2,3),true,(6671/62500)⟩,
   ⟨areaIndex (1,2,5),true,(1907/12500)⟩, ⟨areaIndex (1,8,9),false,(63979/125000)⟩, ⟨areaIndex (4,7,8),false,(10439/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 29, 35, 33, 11],⟨areaIndex (3,5,8),true,(28917/200000)⟩⟩, .regular ⟨.polynomial 13,[65, 44, 58, 54, 18],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 61, 46, 69, 51, 65, 26],⟨areaIndex (1,2,8),true,(149589/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 62, 36, 70, 52, 64, 27],⟨areaIndex (1,5,8),true,(39777/250000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 10, 34, 71, 52, 63, 28],⟨areaIndex (1,8,9),true,(62673/200000)⟩⟩, .regular ⟨.polynomial 17,[66, 54, 4, 71, 64, 55, 24],⟨areaIndex (0,5,8),true,(76731/500000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 54, 40, 72, 12, 55, 25],⟨areaIndex (0,8,9),true,(283561/1000000)⟩⟩, .regular ⟨.polynomial 19,[34, 59, 41, 57, 43, 56, 24],⟨areaIndex (3,5,8),true,(39549/250000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 9, 56, 68, 72, 12, 29],⟨areaIndex (1,3,7),true,(25469/250000)⟩⟩, .regular ⟨.polynomial 21,[58, 10, 39, 0, 57, 44, 19],⟨areaIndex (3,4,7),true,(99987/500000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 37, 45, 66, 69, 38, 23],⟨areaIndex (0,7,8),true,(96687/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 37, 59, 0, 75, 43, 32],⟨areaIndex (1,7,8),true,(24777/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24777/250000)⟩, ⟨areaIndex (0,7,8),true,(96687/1000000)⟩, ⟨areaIndex (3,4,7),true,(99987/500000)⟩,
   ⟨areaIndex (1,3,7),true,(25469/250000)⟩, ⟨areaIndex (3,5,8),true,(39549/250000)⟩, ⟨areaIndex (0,8,9),true,(283561/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(76731/500000)⟩, ⟨areaIndex (1,8,9),true,(62673/200000)⟩, ⟨areaIndex (1,5,8),true,(39777/250000)⟩,
   ⟨areaIndex (1,2,8),true,(149589/1000000)⟩, ⟨areaIndex (0,2,9),true,(26169/250000)⟩, ⟨areaIndex (3,5,8),true,(28917/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[74, 41, 52, 1, 70, 47, 35],⟨areaIndex (4,7,8),true,(94819/1000000)⟩⟩, .regular ⟨.polynomial 25,[75, 39, 16, 14, 72, 44, 27],⟨areaIndex (0,7,9),true,(12943/50000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 17, 16],⟨areaIndex (0,3,8),false,(116837/250000)⟩⟩, .regular ⟨.polynomial 27,[75, 4, 50],⟨areaIndex (0,3,8),true,(282687/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 5, 3],⟨areaIndex (0,4,7),true,(150601/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 66, 61],⟨areaIndex (1,2,4),true,(335589/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 67, 20],⟨areaIndex (1,3,8),false,(526883/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 7, 54],⟨areaIndex (1,3,8),true,(9187/31250)⟩⟩,
   .regular ⟨.polynomial 32,[16, 8, 49],⟨areaIndex (1,5,7),true,(21951/62500)⟩⟩, .regular ⟨.polynomial 33,[17, 16, 48],⟨areaIndex (1,5,9),true,(565473/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 67, 12],⟨areaIndex (2,3,4),true,(199249/500000)⟩⟩, .regular ⟨.polynomial 35,[30, 64, 58],⟨areaIndex (2,3,8),true,(72881/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(72881/250000)⟩, ⟨areaIndex (2,3,4),true,(199249/500000)⟩, ⟨areaIndex (1,5,9),true,(565473/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(21951/62500)⟩, ⟨areaIndex (1,3,8),true,(9187/31250)⟩, ⟨areaIndex (1,3,8),false,(526883/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(335589/1000000)⟩, ⟨areaIndex (0,4,7),true,(150601/500000)⟩, ⟨areaIndex (0,3,8),true,(282687/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(116837/250000)⟩, ⟨areaIndex (0,7,9),true,(12943/50000)⟩, ⟨areaIndex (4,7,8),true,(94819/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[66, 24, 51],⟨areaIndex (2,5,9),true,(81403/250000)⟩⟩, .regular ⟨.polynomial 37,[60, 26, 51],⟨areaIndex (3,8,9),true,(8967/31250)⟩⟩,
   .regular ⟨.polynomial 38,[13, 57, 52],⟨areaIndex (4,8,9),true,(280819/1000000)⟩⟩, .regular ⟨.polynomial 39,[89],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 40,[68],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [3, 10] ⟨areaIndex (1,3,9),true,(139157/1000000)⟩,
   .regular ⟨.polynomial 42,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[55, 21, 14, 91, 98, 83],⟨areaIndex (1,3,7),true,(119139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[56, 22, 15, 92, 95, 9],⟨areaIndex (2,3,7),true,(60587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[57, 35, 36, 17, 101, 41, 15],⟨areaIndex (1,2,8),true,(179669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[58, 36, 37, 18, 55, 73],⟨areaIndex (4,8,9),false,(11011/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[58, 27, 29, 19, 33, 81, 10],⟨areaIndex (2,8,9),true,(16981/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(16981/100000)⟩, ⟨areaIndex (4,8,9),false,(11011/25000)⟩, ⟨areaIndex (1,2,8),true,(179669/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(60587/500000)⟩, ⟨areaIndex (1,3,7),true,(119139/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(139157/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (4,8,9),true,(280819/1000000)⟩, ⟨areaIndex (3,8,9),true,(8967/31250)⟩, ⟨areaIndex (2,5,9),true,(81403/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[21, 71, 25, 96, 97, 28],⟨areaIndex (3,5,7),true,(84791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[58, 10, 30, 40, 99, 76],⟨areaIndex (3,4,8),true,(11651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 0, 87, 18, 103, 99, 96],⟨areaIndex (0,5,8),true,(81681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[57, 2, 18, 7, 92, 85, 14],⟨areaIndex (2,7,9),true,(30247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[57, 13, 35, 89, 107, 64, 46],⟨areaIndex (0,3,8),false,(49833/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[58, 14, 36, 90, 105, 62],⟨areaIndex (0,8,9),false,(476023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[59, 15, 37, 91, 61, 12],⟨areaIndex (1,3,8),false,(95339/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 35, 85, 19, 111, 110, 108],⟨areaIndex (0,1,8),true,(12471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[9, 70, 75, 31, 9],⟨areaIndex (4,7,9),false,(252621/1000000)⟩⟩, .regular ⟨.polynomial 0,[80, 32],⟨areaIndex (0,3,4),true,(694669/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 72],⟨areaIndex (0,4,9),true,(696537/1000000)⟩⟩, .regular ⟨.polynomial 44,[82, 34],⟨areaIndex (1,3,4),true,(694669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(694669/1000000)⟩, ⟨areaIndex (0,4,9),true,(696537/1000000)⟩, ⟨areaIndex (0,3,4),true,(694669/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(252621/1000000)⟩, ⟨areaIndex (0,1,8),true,(12471/125000)⟩, ⟨areaIndex (1,3,8),false,(95339/200000)⟩,
   ⟨areaIndex (0,8,9),false,(476023/1000000)⟩, ⟨areaIndex (0,3,8),false,(49833/125000)⟩, ⟨areaIndex (2,7,9),true,(30247/250000)⟩,
   ⟨areaIndex (0,5,8),true,(81681/500000)⟩, ⟨areaIndex (3,4,8),true,(11651/50000)⟩, ⟨areaIndex (3,5,7),true,(84791/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 45,[36, 74],⟨areaIndex (1,4,9),true,(349479/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 109, 84],⟨areaIndex (0,7,8),false,(26583/125000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 43, 77],⟨areaIndex (0,5,9),true,(539923/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 100, 95],⟨areaIndex (1,2,4),true,(365669/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 40, 87],⟨areaIndex (1,3,8),true,(311247/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 94, 88],⟨areaIndex (2,3,8),true,(153587/500000)⟩⟩,
   .regular ⟨.polynomial 51,[99, 14, 85],⟨areaIndex (2,4,9),true,(76747/250000)⟩⟩, .regular ⟨.polynomial 52,[97, 19, 82],⟨areaIndex (2,5,9),true,(35581/100000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 57, 84],⟨areaIndex (3,5,9),true,(181763/500000)⟩⟩, .regular ⟨.polynomial 54,[125, 118, 122, 120, 29],⟨areaIndex (0,2,5),true,(60703/200000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 28, 111, 10, 75],⟨areaIndex (1,2,3),true,(130669/1000000)⟩⟩, .regular ⟨.polynomial 56,[126, 49, 119, 11, 83],⟨areaIndex (1,3,7),true,(7451/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(7451/62500)⟩, ⟨areaIndex (1,2,3),true,(130669/1000000)⟩, ⟨areaIndex (0,2,5),true,(60703/200000)⟩,
   ⟨areaIndex (3,5,9),true,(181763/500000)⟩, ⟨areaIndex (2,5,9),true,(35581/100000)⟩, ⟨areaIndex (2,4,9),true,(76747/250000)⟩,
   ⟨areaIndex (2,3,8),true,(153587/500000)⟩, ⟨areaIndex (1,3,8),true,(311247/1000000)⟩, ⟨areaIndex (1,2,4),true,(365669/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(539923/1000000)⟩, ⟨areaIndex (0,7,8),false,(26583/125000)⟩, ⟨areaIndex (1,4,9),true,(349479/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 57,[123, 3, 121, 106, 29],⟨areaIndex (0,3,9),true,(193269/1000000)⟩⟩, .regular ⟨.polynomial 58,[124, 96, 121, 7, 20],⟨areaIndex (2,3,7),true,(17841/125000)⟩⟩,
   .regular ⟨.polynomial 59,[123, 97, 122, 54, 21],⟨areaIndex (3,5,7),true,(198799/1000000)⟩⟩, .regular ⟨.polynomial 8,[129, 36, 16, 112, 80],⟨areaIndex (0,4,8),true,(55101/500000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 37, 0, 103, 85],⟨areaIndex (3,4,8),true,(233287/1000000)⟩⟩, .regular ⟨.polynomial 60,[125, 91, 51, 100, 15],⟨areaIndex (3,7,9),true,(153871/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 95, 27, 101, 16],⟨areaIndex (3,5,8),true,(195061/1000000)⟩⟩, .regular ⟨.polynomial 13,[131, 12, 20, 120, 84],⟨areaIndex (0,2,9),true,(54059/500000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 52, 112, 135, 117, 131, 92],⟨areaIndex (1,2,8),true,(4529/25000)⟩⟩, .regular ⟨.polynomial 15,[119, 53, 102, 136, 118, 130, 93],⟨areaIndex (1,5,8),true,(31983/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 21, 44, 136, 9, 119, 89],⟨areaIndex (0,8,9),true,(292311/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 5, 44, 131, 24, 106, 29],⟨areaIndex (3,4,7),true,(113283/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(113283/500000)⟩, ⟨areaIndex (0,8,9),true,(292311/1000000)⟩, ⟨areaIndex (1,5,8),true,(31983/200000)⟩,
   ⟨areaIndex (1,2,8),true,(4529/25000)⟩, ⟨areaIndex (0,2,9),true,(54059/500000)⟩, ⟨areaIndex (3,5,8),true,(195061/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(153871/1000000)⟩, ⟨areaIndex (3,4,8),true,(233287/1000000)⟩, ⟨areaIndex (0,4,8),true,(55101/500000)⟩,
   ⟨areaIndex (3,5,7),true,(198799/1000000)⟩, ⟨areaIndex (2,3,7),true,(17841/125000)⟩, ⟨areaIndex (0,3,9),true,(193269/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[132, 99, 107, 21, 56, 100, 43],⟨areaIndex (0,7,8),true,(108179/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 100, 108, 51, 20, 101, 44],⟨areaIndex (1,7,8),true,(117669/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 101, 109, 18, 20, 102, 45],⟨areaIndex (2,7,8),true,(47597/500000)⟩⟩, .regular ⟨.polynomial 24,[29, 104, 115, 2, 133, 110, 98],⟨areaIndex (4,7,8),true,(12013/125000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 102, 12, 10, 60, 107, 90],⟨areaIndex (0,7,9),true,(274889/1000000)⟩⟩, .regular ⟨.polynomial 65,[100, 137, 14],⟨areaIndex (0,5,7),false,(294169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[37, 5, 113],⟨areaIndex (0,3,7),false,(39497/200000)⟩⟩, .regular ⟨.polynomial 27,[139, 6, 114],⟨areaIndex (0,3,8),true,(294179/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 3, 14],⟨areaIndex (0,3,9),true,(9251/40000)⟩⟩, .regular ⟨.polynomial 28,[17, 8, 5],⟨areaIndex (0,4,7),true,(62897/200000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 9, 111],⟨areaIndex (0,5,8),false,(387159/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 132, 127],⟨areaIndex (1,2,4),true,(9179/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(9179/25000)⟩, ⟨areaIndex (0,5,8),false,(387159/1000000)⟩, ⟨areaIndex (0,4,7),true,(62897/200000)⟩,
   ⟨areaIndex (0,3,9),true,(9251/40000)⟩, ⟨areaIndex (0,3,8),true,(294179/1000000)⟩, ⟨areaIndex (0,3,7),false,(39497/200000)⟩,
   ⟨areaIndex (0,5,7),false,(294169/500000)⟩, ⟨areaIndex (0,7,9),true,(274889/1000000)⟩, ⟨areaIndex (4,7,8),true,(12013/125000)⟩,
   ⟨areaIndex (2,7,8),true,(47597/500000)⟩, ⟨areaIndex (1,7,8),true,(117669/1000000)⟩, ⟨areaIndex (0,7,8),true,(108179/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[24, 10, 119],⟨areaIndex (1,3,8),true,(65977/200000)⟩⟩, .regular ⟨.polynomial 32,[15, 11, 114],⟨areaIndex (1,5,7),true,(46323/125000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 11, 121],⟨areaIndex (2,3,8),true,(165461/500000)⟩⟩, .regular ⟨.polynomial 68,[15, 21, 42],⟨areaIndex (3,4,9),true,(15977/125000)⟩⟩,
   .regular ⟨.polynomial 37,[123, 22, 114],⟨areaIndex (3,8,9),true,(339871/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 120, 115],⟨areaIndex (4,8,9),true,(35263/125000)⟩⟩,
   .regular ⟨.polynomial 39,[44],⟨areaIndex (0,1,3),false,(305331/1000000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [2, 48] ⟨areaIndex (1,3,9),true,(90749/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[116, 20, 10, 152, 159, 44],⟨areaIndex (1,3,7),true,(24889/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[117, 21, 11, 153, 159, 112],⟨areaIndex (1,4,7),false,(19297/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[118, 29, 30, 14, 162, 35, 10],⟨areaIndex (1,2,8),true,(12367/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[119, 30, 31, 15, 159, 3, 46],⟨areaIndex (1,8,9),true,(329141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(329141/1000000)⟩, ⟨areaIndex (1,2,8),true,(12367/62500)⟩, ⟨areaIndex (1,4,7),false,(19297/40000)⟩,
   ⟨areaIndex (1,3,7),true,(24889/200000)⟩, ⟨areaIndex (1,3,9),true,(90749/500000)⟩, ⟨areaIndex (0,1,3),false,(305331/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(35263/125000)⟩, ⟨areaIndex (3,8,9),true,(339871/1000000)⟩, ⟨areaIndex (3,4,9),true,(15977/125000)⟩,
   ⟨areaIndex (2,3,8),true,(165461/500000)⟩, ⟨areaIndex (1,5,7),true,(46323/125000)⟩, ⟨areaIndex (1,3,8),true,(65977/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[120, 31, 32, 16, 117, 8],⟨areaIndex (4,8,9),false,(211289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[120, 30, 58, 17, 39, 66],⟨areaIndex (2,5,8),false,(335561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[121, 31, 59, 18, 30, 144, 42],⟨areaIndex (2,8,9),true,(2878/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[58, 134, 26, 159, 122, 16],⟨areaIndex (0,5,7),false,(279909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[59, 135, 27, 160, 163, 13],⟨areaIndex (2,3,7),true,(37067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[60, 136, 28, 161, 43, 70, 3],⟨areaIndex (2,5,7),false,(122827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[61, 137, 29, 162, 163, 35],⟨areaIndex (3,5,7),true,(207399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[124, 13, 32, 39, 57, 15],⟨areaIndex (3,4,8),true,(238661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[4, 133, 31, 65, 46, 2],⟨areaIndex (2,5,8),false,(33041/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[124, 1, 154, 20, 170, 166, 163],⟨areaIndex (0,5,8),true,(163939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[124, 3, 20, 13, 159, 152, 50],⟨areaIndex (2,7,9),true,(12603/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[124, 17, 11, 156, 174, 131, 26],⟨areaIndex (0,3,8),false,(195177/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(195177/500000)⟩, ⟨areaIndex (2,7,9),true,(12603/100000)⟩, ⟨areaIndex (0,5,8),true,(163939/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(33041/125000)⟩, ⟨areaIndex (3,4,8),true,(238661/1000000)⟩, ⟨areaIndex (3,5,7),true,(207399/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(122827/250000)⟩, ⟨areaIndex (2,3,7),true,(37067/250000)⟩, ⟨areaIndex (0,5,7),false,(279909/500000)⟩,
   ⟨areaIndex (2,8,9),true,(2878/15625)⟩, ⟨areaIndex (2,5,8),false,(335561/1000000)⟩, ⟨areaIndex (4,8,9),false,(211289/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[125, 18, 12, 157, 172, 129],⟨areaIndex (0,8,9),false,(237299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[126, 19, 13, 158, 128, 17],⟨areaIndex (1,3,8),false,(235501/500000)⟩⟩,
   .regular ⟨.polynomial 0,[145, 34],⟨areaIndex (0,3,4),true,(347977/500000)⟩⟩, .regular ⟨.polynomial 43,[38, 137],⟨areaIndex (0,4,9),true,(708029/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[147, 36],⟨areaIndex (1,3,4),true,(347977/500000)⟩⟩, .regular ⟨.polynomial 45,[39, 139],⟨areaIndex (1,4,9),true,(717519/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 174, 149],⟨areaIndex (0,7,8),false,(102177/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 44, 142],⟨areaIndex (0,5,9),true,(2197/4000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 165, 160],⟨areaIndex (1,2,4),true,(5998/15625)⟩⟩, .regular ⟨.polynomial 49,[24, 43, 152],⟨areaIndex (1,3,8),true,(167557/500000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 22, 145],⟨areaIndex (1,5,9),true,(72757/125000)⟩⟩, .regular ⟨.polynomial 50,[18, 44, 154],⟨areaIndex (2,3,8),true,(168231/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(168231/500000)⟩, ⟨areaIndex (1,5,9),true,(72757/125000)⟩, ⟨areaIndex (1,3,8),true,(167557/500000)⟩,
   ⟨areaIndex (1,2,4),true,(5998/15625)⟩, ⟨areaIndex (0,5,9),true,(2197/4000)⟩, ⟨areaIndex (0,7,8),false,(102177/500000)⟩,
   ⟨areaIndex (1,4,9),true,(717519/1000000)⟩, ⟨areaIndex (1,3,4),true,(347977/500000)⟩, ⟨areaIndex (0,4,9),true,(708029/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(347977/500000)⟩, ⟨areaIndex (1,3,8),false,(235501/500000)⟩, ⟨areaIndex (0,8,9),false,(237299/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[165, 13, 151],⟨areaIndex (2,4,9),true,(31203/100000)⟩⟩, .regular ⟨.polynomial 52,[163, 22, 148],⟨areaIndex (2,5,9),true,(23137/62500)⟩⟩,
   .regular ⟨.polynomial 54,[190, 183, 187, 185, 31],⟨areaIndex (0,2,5),true,(15209/50000)⟩⟩, .regular ⟨.polynomial 55,[6, 31, 176, 10, 140],⟨areaIndex (1,2,3),true,(7603/50000)⟩⟩,
   .regular ⟨.polynomial 56,[191, 52, 184, 11, 148],⟨areaIndex (1,3,7),true,(124593/1000000)⟩⟩, .regular ⟨.polynomial 58,[188, 160, 185, 5, 17],⟨areaIndex (2,3,7),true,(30549/200000)⟩⟩,
   .regular ⟨.polynomial 59,[187, 161, 186, 59, 18],⟨areaIndex (3,5,7),true,(105907/500000)⟩⟩, .regular ⟨.polynomial 8,[193, 37, 15, 176, 144],⟨areaIndex (0,4,8),true,(5579/50000)⟩⟩,
   .regular ⟨.polynomial 60,[188, 154, 51, 163, 13],⟨areaIndex (3,7,9),true,(167423/1000000)⟩⟩, .regular ⟨.polynomial 70,[49, 39, 1, 40, 20],⟨areaIndex (3,4,8),true,(127383/500000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 159, 24, 165, 15],⟨areaIndex (3,5,8),true,(104243/500000)⟩⟩, .regular ⟨.polynomial 13,[195, 10, 19, 184, 148],⟨areaIndex (0,2,9),true,(1099/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(1099/10000)⟩, ⟨areaIndex (3,5,8),true,(104243/500000)⟩, ⟨areaIndex (3,4,8),true,(127383/500000)⟩,
   ⟨areaIndex (3,7,9),true,(167423/1000000)⟩, ⟨areaIndex (0,4,8),true,(5579/50000)⟩, ⟨areaIndex (3,5,7),true,(105907/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30549/200000)⟩, ⟨areaIndex (1,3,7),true,(124593/1000000)⟩, ⟨areaIndex (1,2,3),true,(7603/50000)⟩,
   ⟨areaIndex (0,2,5),true,(15209/50000)⟩, ⟨areaIndex (2,5,9),true,(23137/62500)⟩, ⟨areaIndex (2,4,9),true,(31203/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[182, 52, 165, 199, 181, 193, 156],⟨areaIndex (1,5,8),true,(162427/1000000)⟩⟩, .regular ⟨.polynomial 16,[182, 52, 43, 200, 19, 53, 157],⟨areaIndex (1,8,9),true,(5361/15625)⟩⟩,
   .regular ⟨.polynomial 17,[195, 183, 3, 200, 54, 184, 153],⟨areaIndex (0,5,8),true,(41333/250000)⟩⟩, .regular ⟨.polynomial 18,[55, 21, 46, 201, 54, 184, 154],⟨areaIndex (0,8,9),true,(31953/100000)⟩⟩,
   .regular ⟨.polynomial 71,[9, 185, 165, 23, 171, 186, 42],⟨areaIndex (3,5,8),true,(5227/25000)⟩⟩, .regular ⟨.polynomial 62,[9, 8, 47, 197, 25, 172, 28],⟨areaIndex (3,4,7),true,(233383/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[198, 165, 173, 22, 58, 166, 109],⟨areaIndex (0,7,8),true,(55319/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 166, 174, 20, 21, 167, 110],⟨areaIndex (1,7,8),true,(123083/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 167, 175, 18, 20, 168, 111],⟨areaIndex (2,7,8),true,(101537/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 170, 181, 2, 199, 176, 164],⟨areaIndex (4,7,8),true,(193/2000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 168, 14, 13, 62, 173, 156],⟨areaIndex (0,7,9),true,(35289/125000)⟩⟩, .regular ⟨.polynomial 72,[30, 169, 192, 14, 25, 174, 157],⟨areaIndex (1,7,9),true,(284087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(284087/1000000)⟩, ⟨areaIndex (0,7,9),true,(35289/125000)⟩, ⟨areaIndex (4,7,8),true,(193/2000)⟩,
   ⟨areaIndex (2,7,8),true,(101537/1000000)⟩, ⟨areaIndex (1,7,8),true,(123083/1000000)⟩, ⟨areaIndex (0,7,8),true,(55319/500000)⟩,
   ⟨areaIndex (3,4,7),true,(233383/1000000)⟩, ⟨areaIndex (3,5,8),true,(5227/25000)⟩, ⟨areaIndex (0,8,9),true,(31953/100000)⟩,
   ⟨areaIndex (0,5,8),true,(41333/250000)⟩, ⟨areaIndex (1,8,9),true,(5361/15625)⟩, ⟨areaIndex (1,5,8),true,(162427/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[204, 5, 179],⟨areaIndex (0,3,8),true,(148319/500000)⟩⟩, .regular ⟨.polynomial 73,[37, 9, 56],⟨areaIndex (0,3,9),true,(269047/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 7, 4],⟨areaIndex (0,4,7),true,(159359/500000)⟩⟩, .regular ⟨.polynomial 74,[19, 11, 57],⟨areaIndex (0,4,9),true,(356607/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 9, 177],⟨areaIndex (0,5,7),true,(36897/100000)⟩⟩, .regular ⟨.polynomial 67,[49, 10, 178],⟨areaIndex (0,5,8),false,(17809/50000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 14, 177],⟨areaIndex (0,5,9),true,(288931/500000)⟩⟩, .regular ⟨.polynomial 76,[41, 17, 62],⟨areaIndex (1,3,9),true,(211973/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[201, 12, 10],⟨areaIndex (1,4,7),true,(312583/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 13, 182],⟨areaIndex (1,5,7),true,(37851/100000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 20, 181],⟨areaIndex (1,5,9),true,(598531/1000000)⟩⟩, .regular ⟨.polynomial 35,[29, 14, 190],⟨areaIndex (2,3,8),true,(173641/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(173641/500000)⟩, ⟨areaIndex (1,5,9),true,(598531/1000000)⟩, ⟨areaIndex (1,5,7),true,(37851/100000)⟩,
   ⟨areaIndex (1,4,7),true,(312583/1000000)⟩, ⟨areaIndex (1,3,9),true,(211973/1000000)⟩, ⟨areaIndex (0,5,9),true,(288931/500000)⟩,
   ⟨areaIndex (0,5,8),false,(17809/50000)⟩, ⟨areaIndex (0,5,7),true,(36897/100000)⟩, ⟨areaIndex (0,4,9),true,(356607/500000)⟩,
   ⟨areaIndex (0,4,7),true,(159359/500000)⟩, ⟨areaIndex (0,3,9),true,(269047/1000000)⟩, ⟨areaIndex (0,3,8),true,(148319/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[26, 67, 59],⟨areaIndex (3,4,9),true,(172059/1000000)⟩⟩, .regular ⟨.polynomial 37,[192, 28, 183],⟨areaIndex (3,8,9),true,(353423/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 189, 184],⟨areaIndex (4,8,9),true,(113/400)⟩⟩, .regular ⟨.polynomial 39,[48],⟨areaIndex (0,1,3),false,(152023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[184, 22, 13, 220, 227, 47],⟨areaIndex (1,3,7),true,(125933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[185, 31, 33, 16, 229, 37, 44],⟨areaIndex (1,2,8),true,(207853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[186, 32, 34, 17, 183, 5],⟨areaIndex (4,8,9),false,(412079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[186, 26, 28, 18, 31, 209, 41],⟨areaIndex (2,8,9),true,(95219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[56, 199, 25, 224, 187, 14],⟨areaIndex (0,5,7),false,(545619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[57, 200, 26, 225, 228, 9],⟨areaIndex (2,3,7),true,(155323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[58, 201, 27, 226, 43, 135, 61],⟨areaIndex (2,5,7),false,(465329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[59, 202, 28, 227, 228, 30],⟨areaIndex (3,5,7),true,(107577/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(107577/500000)⟩, ⟨areaIndex (2,5,7),false,(465329/1000000)⟩, ⟨areaIndex (2,3,7),true,(155323/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(545619/1000000)⟩, ⟨areaIndex (2,8,9),true,(95219/500000)⟩, ⟨areaIndex (4,8,9),false,(412079/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(207853/1000000)⟩, ⟨areaIndex (1,3,7),true,(125933/1000000)⟩, ⟨areaIndex (0,1,3),false,(152023/500000)⟩,
   ⟨areaIndex (4,8,9),true,(113/400)⟩, ⟨areaIndex (3,8,9),true,(353423/1000000)⟩, ⟨areaIndex (3,4,9),true,(172059/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 197, 29, 33, 45, 1],⟨areaIndex (2,5,8),false,(239811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[187, 1, 15, 8, 222, 215, 47],⟨areaIndex (2,7,9),true,(64127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[187, 201, 26, 17, 234, 191],⟨areaIndex (0,7,9),false,(465699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[188, 12, 37, 220, 238, 195, 25],⟨areaIndex (0,3,8),false,(192973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[189, 13, 38, 221, 238, 24],⟨areaIndex (0,4,8),true,(56089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[190, 14, 39, 222, 237, 194],⟨areaIndex (0,8,9),false,(237079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[191, 15, 40, 223, 193, 22],⟨areaIndex (1,3,8),false,(233707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[192, 16, 41, 224, 192],⟨areaIndex (1,8,9),false,(127083/250000)⟩⟩,
   .regular ⟨.polynomial 0,[211, 34],⟨areaIndex (0,3,4),true,(13927/20000)⟩⟩, .regular ⟨.polynomial 44,[212, 35],⟨areaIndex (1,3,4),true,(13927/20000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 204],⟨areaIndex (1,4,9),true,(722933/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 239, 214],⟨areaIndex (0,7,8),false,(99973/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(99973/500000)⟩, ⟨areaIndex (1,4,9),true,(722933/1000000)⟩, ⟨areaIndex (1,3,4),true,(13927/20000)⟩,
   ⟨areaIndex (0,3,4),true,(13927/20000)⟩, ⟨areaIndex (1,8,9),false,(127083/250000)⟩, ⟨areaIndex (1,3,8),false,(233707/500000)⟩,
   ⟨areaIndex (0,8,9),false,(237079/500000)⟩, ⟨areaIndex (0,4,8),true,(56089/500000)⟩, ⟨areaIndex (0,3,8),false,(192973/500000)⟩,
   ⟨areaIndex (0,7,9),false,(465699/1000000)⟩, ⟨areaIndex (2,7,9),true,(64127/500000)⟩, ⟨areaIndex (2,5,8),false,(239811/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 79,[7, 41, 38],⟨areaIndex (0,4,7),true,(79829/250000)⟩⟩, .regular ⟨.polynomial 80,[8, 45, 22],⟨areaIndex (0,4,9),true,(22319/31250)⟩⟩,
   .regular ⟨.polynomial 48,[20, 231, 226],⟨areaIndex (1,2,4),true,(393853/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 43, 218],⟨areaIndex (1,3,8),true,(5344/15625)⟩⟩,
   .regular ⟨.polynomial 50,[18, 43, 219],⟨areaIndex (2,3,8),true,(17493/50000)⟩⟩, .regular ⟨.polynomial 51,[230, 15, 216],⟨areaIndex (2,4,9),true,(157127/500000)⟩⟩,
   .regular ⟨.polynomial 52,[228, 22, 213],⟨areaIndex (2,5,9),true,(188219/500000)⟩⟩, .regular ⟨.polynomial 54,[255, 248, 252, 250, 27],⟨areaIndex (0,2,5),true,(152733/500000)⟩⟩,
   .regular ⟨.polynomial 81,[256, 9, 254, 241, 208],⟨areaIndex (0,1,9),true,(100577/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 37, 242, 11, 206],⟨areaIndex (1,2,3),true,(167731/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[253, 225, 250, 5, 18],⟨areaIndex (2,3,7),true,(78859/500000)⟩⟩, .regular ⟨.polynomial 60,[251, 217, 48, 226, 11],⟨areaIndex (3,7,9),true,(174567/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(174567/1000000)⟩, ⟨areaIndex (2,3,7),true,(78859/500000)⟩, ⟨areaIndex (1,2,3),true,(167731/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(100577/1000000)⟩, ⟨areaIndex (0,2,5),true,(152733/500000)⟩, ⟨areaIndex (2,5,9),true,(188219/500000)⟩,
   ⟨areaIndex (2,4,9),true,(157127/500000)⟩, ⟨areaIndex (2,3,8),true,(17493/50000)⟩, ⟨areaIndex (1,3,8),true,(5344/15625)⟩,
   ⟨areaIndex (1,2,4),true,(393853/1000000)⟩, ⟨areaIndex (0,4,9),true,(22319/31250)⟩, ⟨areaIndex (0,4,7),true,(79829/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 82,[11, 220, 43, 223, 21],⟨areaIndex (4,5,7),true,(2749/20000)⟩⟩, .regular ⟨.polynomial 83,[149, 34, 57, 242, 17],⟨areaIndex (0,4,8),true,(113903/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[49, 35, 0, 36, 20],⟨areaIndex (3,4,8),true,(130817/500000)⟩⟩, .regular ⟨.polynomial 61,[50, 224, 60, 230, 15],⟨areaIndex (3,5,8),true,(107437/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 10, 14, 249, 213],⟨areaIndex (0,2,9),true,(1733/15625)⟩⟩, .regular ⟨.polynomial 15,[247, 52, 230, 264, 246, 258, 221],⟨areaIndex (1,5,8),true,(32593/200000)⟩⟩,
   .regular ⟨.polynomial 16,[247, 52, 39, 265, 19, 53, 222],⟨areaIndex (1,8,9),true,(175847/500000)⟩⟩, .regular ⟨.polynomial 17,[260, 248, 3, 265, 54, 249, 218],⟨areaIndex (0,5,8),true,(83357/500000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 21, 42, 266, 54, 249, 219],⟨areaIndex (0,8,9),true,(329463/1000000)⟩⟩, .regular ⟨.polynomial 20,[267, 9, 22, 261, 12, 63, 222],⟨areaIndex (1,3,7),true,(126099/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 10, 43, 262, 20, 237, 28],⟨areaIndex (3,4,7),true,(118713/500000)⟩⟩, .regular ⟨.polynomial 22,[263, 230, 238, 52, 58, 231, 174],⟨areaIndex (0,7,8),true,(114309/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(114309/1000000)⟩, ⟨areaIndex (3,4,7),true,(118713/500000)⟩, ⟨areaIndex (1,3,7),true,(126099/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(329463/1000000)⟩, ⟨areaIndex (0,5,8),true,(83357/500000)⟩, ⟨areaIndex (1,8,9),true,(175847/500000)⟩,
   ⟨areaIndex (1,5,8),true,(32593/200000)⟩, ⟨areaIndex (0,2,9),true,(1733/15625)⟩, ⟨areaIndex (3,5,8),true,(107437/500000)⟩,
   ⟨areaIndex (3,4,8),true,(130817/500000)⟩, ⟨areaIndex (0,4,8),true,(113903/1000000)⟩, ⟨areaIndex (4,5,7),true,(2749/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 63,[2, 231, 239, 49, 20, 232, 175],⟨areaIndex (1,7,8),true,(126023/1000000)⟩⟩, .regular ⟨.polynomial 64,[14, 232, 240, 18, 20, 233, 176],⟨areaIndex (2,7,8),true,(52223/500000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 235, 246, 2, 264, 241, 229],⟨areaIndex (4,7,8),true,(96929/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 233, 13, 15, 62, 238, 221],⟨areaIndex (0,7,9),true,(143027/500000)⟩⟩,
   .regular ⟨.polynomial 27,[268, 4, 243],⟨areaIndex (0,3,8),true,(300309/1000000)⟩⟩, .regular ⟨.polynomial 73,[37, 8, 51],⟨areaIndex (0,3,9),true,(14847/50000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 6, 3],⟨areaIndex (0,4,7),true,(325141/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 232, 242],⟨areaIndex (0,7,9),false,(115499/250000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 8, 241],⟨areaIndex (0,5,7),true,(374023/1000000)⟩⟩, .regular ⟨.polynomial 67,[48, 9, 242],⟨areaIndex (0,5,8),false,(33831/100000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 13, 241],⟨areaIndex (0,5,9),true,(589177/1000000)⟩⟩, .regular ⟨.polynomial 30,[31, 264, 20],⟨areaIndex (1,3,4),true,(13933/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(13933/20000)⟩, ⟨areaIndex (0,5,9),true,(589177/1000000)⟩, ⟨areaIndex (0,5,8),false,(33831/100000)⟩,
   ⟨areaIndex (0,5,7),true,(374023/1000000)⟩, ⟨areaIndex (0,7,9),false,(115499/250000)⟩, ⟨areaIndex (0,4,7),true,(325141/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(14847/50000)⟩, ⟨areaIndex (0,3,8),true,(300309/1000000)⟩, ⟨areaIndex (0,7,9),true,(143027/500000)⟩,
   ⟨areaIndex (4,7,8),true,(96929/1000000)⟩, ⟨areaIndex (2,7,8),true,(52223/500000)⟩, ⟨areaIndex (1,7,8),true,(126023/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[14, 11, 251],⟨areaIndex (1,3,8),true,(172561/500000)⟩⟩, .regular ⟨.polynomial 76,[42, 18, 59],⟨areaIndex (1,3,9),true,(237703/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[267, 19, 59],⟨areaIndex (1,4,9),true,(363597/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 14, 248],⟨areaIndex (1,5,7),true,(95497/250000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 14, 255],⟨areaIndex (2,3,8),true,(88791/250000)⟩⟩, .regular ⟨.polynomial 78,[26, 63, 58],⟨areaIndex (3,4,9),true,(101489/500000)⟩⟩,
   .regular ⟨.polynomial 37,[257, 30, 248],⟨areaIndex (3,8,9),true,(360567/1000000)⟩⟩, .regular ⟨.polynomial 86,[30, 254, 251],⟨areaIndex (4,5,9),true,(6469/20000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 255, 250],⟨areaIndex (4,8,9),true,(282929/1000000)⟩⟩, .regular ⟨.polynomial 39,[48],⟨areaIndex (0,1,3),false,(6073/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[250, 23, 15, 286, 293, 10],⟨areaIndex (1,3,7),true,(15851/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[251, 32, 33, 18, 295, 37, 44],⟨areaIndex (1,2,8),true,(215257/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(215257/1000000)⟩, ⟨areaIndex (1,3,7),true,(15851/125000)⟩, ⟨areaIndex (0,1,3),false,(6073/20000)⟩,
   ⟨areaIndex (4,8,9),true,(282929/1000000)⟩, ⟨areaIndex (4,5,9),true,(6469/20000)⟩, ⟨areaIndex (3,8,9),true,(360567/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(101489/500000)⟩, ⟨areaIndex (2,3,8),true,(88791/250000)⟩, ⟨areaIndex (1,5,7),true,(95497/250000)⟩,
   ⟨areaIndex (1,4,9),true,(363597/500000)⟩, ⟨areaIndex (1,3,9),true,(237703/1000000)⟩, ⟨areaIndex (1,3,8),true,(172561/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[252, 33, 34, 19, 39, 10, 9],⟨areaIndex (1,8,9),true,(70521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[253, 34, 35, 20, 250, 7],⟨areaIndex (4,8,9),false,(80141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[253, 34, 30, 21, 33, 276, 43],⟨areaIndex (2,8,9),true,(48521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[59, 266, 27, 291, 254, 17],⟨areaIndex (0,5,7),false,(134373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[60, 267, 28, 292, 295, 11],⟨areaIndex (2,3,7),true,(39749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[61, 268, 29, 293, 45, 202, 64],⟨areaIndex (2,5,7),false,(454067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[62, 269, 30, 294, 295, 38],⟨areaIndex (3,5,7),true,(3422/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 264, 31, 35, 47, 1],⟨areaIndex (2,5,8),false,(113041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[254, 1, 16, 9, 289, 282, 49],⟨areaIndex (2,7,9),true,(129299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[254, 12, 8, 286, 304, 261, 27],⟨areaIndex (0,3,8),false,(382541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[255, 13, 9, 287, 49, 259],⟨areaIndex (0,8,9),false,(473583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[256, 14, 10, 288, 258, 21],⟨areaIndex (1,3,8),false,(464293/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(464293/1000000)⟩, ⟨areaIndex (0,8,9),false,(473583/1000000)⟩, ⟨areaIndex (0,3,8),false,(382541/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129299/1000000)⟩, ⟨areaIndex (2,5,8),false,(113041/500000)⟩, ⟨areaIndex (3,5,7),true,(3422/15625)⟩,
   ⟨areaIndex (2,5,7),false,(454067/1000000)⟩, ⟨areaIndex (2,3,7),true,(39749/250000)⟩, ⟨areaIndex (0,5,7),false,(134373/250000)⟩,
   ⟨areaIndex (2,8,9),true,(48521/250000)⟩, ⟨areaIndex (4,8,9),false,(80141/200000)⟩, ⟨areaIndex (1,8,9),true,(70521/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[275, 33],⟨areaIndex (0,3,4),true,(696779/1000000)⟩⟩, .regular ⟨.polynomial 46,[3, 301, 276],⟨areaIndex (0,7,8),false,(196541/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[48, 41, 17],⟨areaIndex (0,4,9),true,(145259/200000)⟩⟩, .regular ⟨.polynomial 48,[15, 292, 287],⟨areaIndex (1,2,4),true,(401257/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[27, 293, 49],⟨areaIndex (1,3,4),true,(174939/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 40, 280],⟨areaIndex (1,3,8),true,(345831/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[295, 17, 21],⟨areaIndex (1,4,9),true,(364267/500000)⟩⟩, .regular ⟨.polynomial 69,[49, 18, 274],⟨areaIndex (1,5,9),true,(60857/100000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 42, 283],⟨areaIndex (2,3,8),true,(178221/500000)⟩⟩, .regular ⟨.polynomial 51,[294, 12, 280],⟨areaIndex (2,4,9),true,(315299/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[292, 19, 277],⟨areaIndex (2,5,9),true,(95021/250000)⟩⟩, .regular ⟨.polynomial 54,[319, 312, 316, 314, 25],⟨areaIndex (0,2,5),true,(38233/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(38233/125000)⟩, ⟨areaIndex (2,5,9),true,(95021/250000)⟩, ⟨areaIndex (2,4,9),true,(315299/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(178221/500000)⟩, ⟨areaIndex (1,5,9),true,(60857/100000)⟩, ⟨areaIndex (1,4,9),true,(364267/500000)⟩,
   ⟨areaIndex (1,3,8),true,(345831/1000000)⟩, ⟨areaIndex (1,3,4),true,(174939/250000)⟩, ⟨areaIndex (1,2,4),true,(401257/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(145259/200000)⟩, ⟨areaIndex (0,7,8),false,(196541/1000000)⟩, ⟨areaIndex (0,3,4),true,(696779/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 81,[320, 5, 318, 305, 272],⟨areaIndex (0,1,9),true,(101249/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 35, 306, 8, 270],⟨areaIndex (1,2,3),true,(181547/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[317, 289, 314, 5, 16],⟨areaIndex (2,3,7),true,(80361/500000)⟩⟩, .regular ⟨.polynomial 60,[315, 281, 47, 290, 13],⟨areaIndex (3,7,9),true,(89681/500000)⟩⟩,
   .regular ⟨.polynomial 82,[45, 284, 43, 287, 44],⟨areaIndex (4,5,7),true,(70371/500000)⟩⟩, .regular ⟨.polynomial 88,[213, 62, 48, 306, 17],⟨areaIndex (0,4,8),true,(116373/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[49, 33, 0, 35, 19],⟨areaIndex (3,4,8),true,(67003/250000)⟩⟩, .regular ⟨.polynomial 61,[50, 288, 59, 294, 17],⟨areaIndex (3,5,8),true,(220987/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 10, 17, 313, 277],⟨areaIndex (0,2,9),true,(112543/1000000)⟩⟩, .regular ⟨.polynomial 15,[311, 52, 294, 328, 310, 322, 285],⟨areaIndex (1,5,8),true,(20471/125000)⟩⟩,
   .regular ⟨.polynomial 16,[311, 52, 37, 329, 15, 53, 286],⟨areaIndex (1,8,9),true,(90087/250000)⟩⟩, .regular ⟨.polynomial 17,[324, 312, 3, 329, 54, 313, 282],⟨areaIndex (0,5,8),true,(168311/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(168311/1000000)⟩, ⟨areaIndex (1,8,9),true,(90087/250000)⟩, ⟨areaIndex (1,5,8),true,(20471/125000)⟩,
   ⟨areaIndex (0,2,9),true,(112543/1000000)⟩, ⟨areaIndex (3,5,8),true,(220987/1000000)⟩, ⟨areaIndex (3,4,8),true,(67003/250000)⟩,
   ⟨areaIndex (0,4,8),true,(116373/1000000)⟩, ⟨areaIndex (4,5,7),true,(70371/500000)⟩, ⟨areaIndex (3,7,9),true,(89681/500000)⟩,
   ⟨areaIndex (2,3,7),true,(80361/500000)⟩, ⟨areaIndex (1,2,3),true,(181547/1000000)⟩, ⟨areaIndex (0,1,9),true,(101249/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[55, 17, 41, 330, 54, 313, 283],⟨areaIndex (0,8,9),true,(21161/62500)⟩⟩, .regular ⟨.polynomial 89,[221, 9, 2, 325, 12, 300, 26],⟨areaIndex (1,3,7),true,(128431/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 10, 41, 326, 23, 301, 27],⟨areaIndex (3,4,7),true,(242261/1000000)⟩⟩, .regular ⟨.polynomial 22,[327, 294, 302, 52, 58, 295, 238],⟨areaIndex (0,7,8),true,(1451/12500)⟩⟩,
   .regular ⟨.polynomial 63,[2, 295, 303, 20, 22, 296, 239],⟨areaIndex (1,7,8),true,(1999/15625)⟩⟩, .regular ⟨.polynomial 64,[14, 296, 304, 18, 20, 297, 240],⟨areaIndex (2,7,8),true,(106009/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[3, 297, 305, 46, 11, 298, 241],⟨areaIndex (4,7,8),true,(12313/125000)⟩⟩, .regular ⟨.polynomial 25,[30, 297, 13, 15, 62, 302, 285],⟨areaIndex (0,7,9),true,(289547/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[332, 4, 307],⟨areaIndex (0,3,8),true,(944/3125)⟩⟩, .regular ⟨.polynomial 73,[35, 8, 50],⟨areaIndex (0,3,9),true,(158301/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 6, 3],⟨areaIndex (0,4,7),true,(330957/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 296, 306],⟨areaIndex (0,7,9),false,(22809/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(22809/50000)⟩, ⟨areaIndex (0,4,7),true,(330957/1000000)⟩, ⟨areaIndex (0,3,9),true,(158301/500000)⟩,
   ⟨areaIndex (0,3,8),true,(944/3125)⟩, ⟨areaIndex (0,7,9),true,(289547/1000000)⟩, ⟨areaIndex (4,7,8),true,(12313/125000)⟩,
   ⟨areaIndex (2,7,8),true,(106009/1000000)⟩, ⟨areaIndex (1,7,8),true,(1999/15625)⟩, ⟨areaIndex (0,7,8),true,(1451/12500)⟩,
   ⟨areaIndex (3,4,7),true,(242261/1000000)⟩, ⟨areaIndex (1,3,7),true,(128431/1000000)⟩, ⟨areaIndex (0,8,9),true,(21161/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 67,[12, 8, 305],⟨areaIndex (0,5,7),true,(377391/1000000)⟩⟩, .regular ⟨.polynomial 67,[45, 9, 306],⟨areaIndex (0,5,8),false,(82103/250000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 13, 305],⟨areaIndex (0,5,9),true,(599887/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 328, 20],⟨areaIndex (1,3,4),true,(706843/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 11, 315],⟨areaIndex (1,3,8),true,(349367/1000000)⟩⟩, .regular ⟨.polynomial 76,[41, 18, 58],⟨areaIndex (1,3,9),true,(128311/500000)⟩⟩,
   .regular ⟨.polynomial 85,[331, 19, 57],⟨areaIndex (1,4,9),true,(736277/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 14, 312],⟨areaIndex (1,5,7),true,(6011/15625)⟩⟩,
   .regular ⟨.polynomial 35,[29, 14, 319],⟨areaIndex (2,3,8),true,(359731/1000000)⟩⟩, .regular ⟨.polynomial 78,[26, 62, 55],⟨areaIndex (3,4,9),true,(113937/500000)⟩⟩,
   .regular ⟨.polynomial 37,[321, 30, 312],⟨areaIndex (3,8,9),true,(182681/500000)⟩⟩, .regular ⟨.polynomial 86,[30, 318, 315],⟨areaIndex (4,5,9),true,(163371/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(163371/500000)⟩, ⟨areaIndex (3,8,9),true,(182681/500000)⟩, ⟨areaIndex (3,4,9),true,(113937/500000)⟩,
   ⟨areaIndex (2,3,8),true,(359731/1000000)⟩, ⟨areaIndex (1,5,7),true,(6011/15625)⟩, ⟨areaIndex (1,4,9),true,(736277/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(128311/500000)⟩, ⟨areaIndex (1,3,8),true,(349367/1000000)⟩, ⟨areaIndex (1,3,4),true,(706843/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(599887/1000000)⟩, ⟨areaIndex (0,5,8),false,(82103/250000)⟩, ⟨areaIndex (0,5,7),true,(377391/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[17, 319, 314],⟨areaIndex (4,8,9),true,(35563/125000)⟩⟩, .regular ⟨.polynomial 39,[48],⟨areaIndex (0,1,3),false,(303221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[314, 23, 15, 350, 357, 10],⟨areaIndex (1,3,7),true,(128931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[315, 32, 33, 18, 359, 37, 47],⟨areaIndex (1,2,8),true,(110449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[316, 33, 34, 19, 39, 10, 9],⟨areaIndex (1,8,9),true,(90209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[317, 34, 35, 20, 317],⟨areaIndex (3,4,8),false,(390177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[318, 35, 36, 21, 317, 334],⟨areaIndex (3,5,8),false,(194969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[319, 36, 37, 22, 316, 9],⟨areaIndex (4,8,9),false,(195943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[319, 36, 32, 23, 35, 342, 45],⟨areaIndex (2,8,9),true,(196439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[59, 332, 29, 357, 320, 19],⟨areaIndex (0,5,7),false,(133009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[60, 333, 30, 358, 361, 13],⟨areaIndex (2,3,7),true,(161521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[61, 334, 31, 359, 47, 268, 63],⟨areaIndex (2,5,7),false,(446601/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(446601/1000000)⟩, ⟨areaIndex (2,3,7),true,(161521/1000000)⟩, ⟨areaIndex (0,5,7),false,(133009/250000)⟩,
   ⟨areaIndex (2,8,9),true,(196439/1000000)⟩, ⟨areaIndex (4,8,9),false,(195943/500000)⟩, ⟨areaIndex (3,5,8),false,(194969/500000)⟩,
   ⟨areaIndex (3,4,8),false,(390177/1000000)⟩, ⟨areaIndex (1,8,9),true,(90209/250000)⟩, ⟨areaIndex (1,2,8),true,(110449/500000)⟩,
   ⟨areaIndex (1,3,7),true,(128931/1000000)⟩, ⟨areaIndex (0,1,3),false,(303221/1000000)⟩, ⟨areaIndex (4,8,9),true,(35563/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[62, 335, 32, 360, 361, 40],⟨areaIndex (3,5,7),true,(222443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 330, 33, 37, 49, 1],⟨areaIndex (2,5,8),false,(217631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[320, 1, 18, 11, 355, 348, 51],⟨areaIndex (2,7,9),true,(130381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[320, 14, 10, 352, 370, 327, 29],⟨areaIndex (0,3,8),false,(94687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[321, 15, 11, 353, 51, 325],⟨areaIndex (0,8,9),false,(471619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[322, 16, 12, 354, 324, 23],⟨areaIndex (1,3,8),false,(92157/200000)⟩⟩,
   .regular ⟨.polynomial 0,[341, 35],⟨areaIndex (0,3,4),true,(349177/500000)⟩⟩, .regular ⟨.polynomial 46,[3, 367, 342],⟨areaIndex (0,7,8),false,(48187/250000)⟩⟩,
   .regular ⟨.polynomial 80,[50, 43, 19],⟨areaIndex (0,4,9),true,(739453/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 358, 353],⟨areaIndex (1,2,4),true,(203449/500000)⟩⟩,
   .regular ⟨.polynomial 87,[29, 359, 51],⟨areaIndex (1,3,4),true,(710379/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 42, 346],⟨areaIndex (1,3,8),true,(349867/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(349867/1000000)⟩, ⟨areaIndex (1,3,4),true,(710379/1000000)⟩, ⟨areaIndex (1,2,4),true,(203449/500000)⟩,
   ⟨areaIndex (0,4,9),true,(739453/1000000)⟩, ⟨areaIndex (0,7,8),false,(48187/250000)⟩, ⟨areaIndex (0,3,4),true,(349177/500000)⟩,
   ⟨areaIndex (1,3,8),false,(92157/200000)⟩, ⟨areaIndex (0,8,9),false,(471619/1000000)⟩, ⟨areaIndex (0,3,8),false,(94687/250000)⟩,
   ⟨areaIndex (2,7,9),true,(130381/1000000)⟩, ⟨areaIndex (2,5,8),false,(217631/1000000)⟩, ⟨areaIndex (3,5,7),true,(222443/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 1,[361, 19, 23],⟨areaIndex (1,4,9),true,(36917/50000)⟩⟩, .regular ⟨.polynomial 69,[51, 20, 340],⟨areaIndex (1,5,9),true,(154401/250000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 44, 349],⟨areaIndex (2,3,8),true,(36053/100000)⟩⟩, .regular ⟨.polynomial 51,[360, 12, 346],⟨areaIndex (2,4,9),true,(316381/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[358, 19, 343],⟨areaIndex (2,5,9),true,(382439/1000000)⟩⟩, .regular ⟨.polynomial 54,[385, 378, 382, 380, 27],⟨areaIndex (0,2,5),true,(306297/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[386, 5, 384, 371, 338],⟨areaIndex (0,1,9),true,(12803/125000)⟩⟩, .regular ⟨.polynomial 55,[9, 37, 372, 8, 336],⟨areaIndex (1,2,3),true,(48223/250000)⟩⟩,
   .regular ⟨.polynomial 58,[383, 355, 380, 5, 16],⟨areaIndex (2,3,7),true,(32667/200000)⟩⟩, .regular ⟨.polynomial 60,[381, 347, 49, 356, 13],⟨areaIndex (3,7,9),true,(184577/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[47, 350, 45, 353, 46],⟨areaIndex (4,5,7),true,(18051/125000)⟩⟩, .regular ⟨.polynomial 88,[279, 64, 50, 372, 17],⟨areaIndex (0,4,8),true,(118997/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(118997/1000000)⟩, ⟨areaIndex (4,5,7),true,(18051/125000)⟩, ⟨areaIndex (3,7,9),true,(184577/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32667/200000)⟩, ⟨areaIndex (1,2,3),true,(48223/250000)⟩, ⟨areaIndex (0,1,9),true,(12803/125000)⟩,
   ⟨areaIndex (0,2,5),true,(306297/1000000)⟩, ⟨areaIndex (2,5,9),true,(382439/1000000)⟩, ⟨areaIndex (2,4,9),true,(316381/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(36053/100000)⟩, ⟨areaIndex (1,5,9),true,(154401/250000)⟩, ⟨areaIndex (1,4,9),true,(36917/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 70,[51, 35, 0, 37, 19],⟨areaIndex (3,4,8),true,(17151/62500)⟩⟩, .regular ⟨.polynomial 61,[52, 354, 61, 360, 17],⟨areaIndex (3,5,8),true,(226961/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[11, 355, 368, 361, 31],⟨areaIndex (2,7,8),true,(54083/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 11, 18, 380, 344],⟨areaIndex (0,2,9),true,(14309/125000)⟩⟩,
   .regular ⟨.polynomial 15,[378, 55, 361, 395, 377, 389, 352],⟨areaIndex (1,5,8),true,(32831/200000)⟩⟩, .regular ⟨.polynomial 16,[378, 55, 40, 396, 16, 56, 353],⟨areaIndex (1,8,9),true,(184089/500000)⟩⟩,
   .regular ⟨.polynomial 92,[372, 56, 357, 393, 13, 57, 353],⟨areaIndex (2,8,9),true,(98453/500000)⟩⟩, .regular ⟨.polynomial 17,[392, 380, 5, 397, 58, 381, 350],⟨areaIndex (0,5,8),true,(84747/500000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 19, 45, 398, 58, 381, 351],⟨areaIndex (0,8,9),true,(86593/250000)⟩⟩, .regular ⟨.polynomial 89,[289, 11, 3, 393, 14, 368, 28],⟨areaIndex (1,3,7),true,(26369/200000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 12, 45, 394, 25, 369, 29],⟨areaIndex (3,4,7),true,(31061/125000)⟩⟩, .regular ⟨.polynomial 22,[395, 362, 370, 56, 62, 363, 306],⟨areaIndex (0,7,8),true,(23511/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(23511/200000)⟩, ⟨areaIndex (3,4,7),true,(31061/125000)⟩, ⟨areaIndex (1,3,7),true,(26369/200000)⟩,
   ⟨areaIndex (0,8,9),true,(86593/250000)⟩, ⟨areaIndex (0,5,8),true,(84747/500000)⟩, ⟨areaIndex (2,8,9),true,(98453/500000)⟩,
   ⟨areaIndex (1,8,9),true,(184089/500000)⟩, ⟨areaIndex (1,5,8),true,(32831/200000)⟩, ⟨areaIndex (0,2,9),true,(14309/125000)⟩,
   ⟨areaIndex (2,7,8),true,(54083/500000)⟩, ⟨areaIndex (3,5,8),true,(226961/1000000)⟩, ⟨areaIndex (3,4,8),true,(17151/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 63,[2, 363, 371, 22, 24, 364, 307],⟨areaIndex (1,7,8),true,(129883/1000000)⟩⟩, .regular ⟨.polynomial 90,[2, 364, 372, 49, 12, 365, 308],⟨areaIndex (4,7,8),true,(20077/200000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 364, 14, 16, 65, 369, 44],⟨areaIndex (0,7,9),true,(294749/1000000)⟩⟩, .regular ⟨.polynomial 93,[66, 7, 13],⟨areaIndex (0,3,5),true,(139707/200000)⟩⟩,
   .regular ⟨.polynomial 27,[400, 4, 375],⟨areaIndex (0,3,8),true,(60711/200000)⟩⟩, .regular ⟨.polynomial 73,[37, 8, 54],⟨areaIndex (0,3,9),true,(166493/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 6, 4],⟨areaIndex (0,4,7),true,(336937/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 364, 374],⟨areaIndex (0,7,9),false,(2251/5000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 8, 373],⟨areaIndex (0,5,7),true,(380049/1000000)⟩⟩, .regular ⟨.polynomial 67,[47, 9, 374],⟨areaIndex (0,5,8),false,(321481/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 13, 373],⟨areaIndex (0,5,9),true,(304433/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 10, 382],⟨areaIndex (1,3,8),true,(44341/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(44341/125000)⟩, ⟨areaIndex (0,5,9),true,(304433/500000)⟩, ⟨areaIndex (0,5,8),false,(321481/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(380049/1000000)⟩, ⟨areaIndex (0,7,9),false,(2251/5000)⟩, ⟨areaIndex (0,4,7),true,(336937/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(166493/500000)⟩, ⟨areaIndex (0,3,8),true,(60711/200000)⟩, ⟨areaIndex (0,3,5),true,(139707/200000)⟩,
   ⟨areaIndex (0,7,9),true,(294749/1000000)⟩, ⟨areaIndex (4,7,8),true,(20077/200000)⟩, ⟨areaIndex (1,7,8),true,(129883/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 76,[42, 18, 61],⟨areaIndex (1,3,9),true,(54551/200000)⟩⟩, .regular ⟨.polynomial 85,[398, 19, 60],⟨areaIndex (1,4,9),true,(372841/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 13, 379],⟨areaIndex (1,5,7),true,(193519/500000)⟩⟩, .regular ⟨.polynomial 35,[30, 24, 386],⟨areaIndex (2,3,8),true,(364501/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[394, 21, 379],⟨areaIndex (2,5,9),true,(191453/500000)⟩⟩, .regular ⟨.polynomial 78,[28, 66, 57],⟨areaIndex (3,4,9),true,(61973/250000)⟩⟩,
   .regular ⟨.polynomial 37,[389, 32, 380],⟨areaIndex (3,8,9),true,(370577/1000000)⟩⟩, .regular ⟨.polynomial 86,[32, 386, 383],⟨areaIndex (4,5,9),true,(41301/125000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 387, 382],⟨areaIndex (4,8,9),true,(57277/200000)⟩⟩, .regular ⟨.polynomial 39,[50],⟨areaIndex (0,1,3),false,(150823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[382, 33, 34, 17, 426, 38, 48],⟨areaIndex (1,2,8),true,(45107/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[383, 34, 35, 18, 40, 10, 9],⟨areaIndex (1,8,9),true,(73793/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(73793/200000)⟩, ⟨areaIndex (1,2,8),true,(45107/200000)⟩, ⟨areaIndex (0,1,3),false,(150823/500000)⟩,
   ⟨areaIndex (4,8,9),true,(57277/200000)⟩, ⟨areaIndex (4,5,9),true,(41301/125000)⟩, ⟨areaIndex (3,8,9),true,(370577/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(61973/250000)⟩, ⟨areaIndex (2,5,9),true,(191453/500000)⟩, ⟨areaIndex (2,3,8),true,(364501/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(193519/500000)⟩, ⟨areaIndex (1,4,9),true,(372841/500000)⟩, ⟨areaIndex (1,3,9),true,(54551/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[384, 35, 36, 19, 384],⟨areaIndex (3,4,8),false,(193039/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[385, 36, 37, 20, 384, 401],⟨areaIndex (3,5,8),false,(385307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[386, 37, 38, 21, 383, 8],⟨areaIndex (4,8,9),false,(383739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[386, 37, 31, 22, 35, 409, 10],⟨areaIndex (2,8,9),true,(49631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[60, 399, 28, 424, 387, 18],⟨areaIndex (0,5,7),false,(8232/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[61, 400, 29, 425, 428, 13],⟨areaIndex (2,3,7),true,(16431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[62, 401, 30, 426, 48, 335, 64],⟨areaIndex (2,5,7),false,(439809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[63, 402, 31, 427, 27, 41],⟨areaIndex (3,5,7),true,(227251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[3, 397, 32, 36, 50, 1],⟨areaIndex (2,5,8),false,(52493/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[387, 1, 18, 35, 422, 415, 16],⟨areaIndex (2,7,9),true,(65801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[387, 13, 10, 419, 437, 394, 28],⟨areaIndex (0,3,8),false,(93741/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[388, 14, 11, 420, 52, 392],⟨areaIndex (0,8,9),false,(9383/20000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(9383/20000)⟩, ⟨areaIndex (0,3,8),false,(93741/250000)⟩, ⟨areaIndex (2,7,9),true,(65801/500000)⟩,
   ⟨areaIndex (2,5,8),false,(52493/250000)⟩, ⟨areaIndex (3,5,7),true,(227251/1000000)⟩, ⟨areaIndex (2,5,7),false,(439809/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16431/100000)⟩, ⟨areaIndex (0,5,7),false,(8232/15625)⟩, ⟨areaIndex (2,8,9),true,(49631/250000)⟩,
   ⟨areaIndex (4,8,9),false,(383739/1000000)⟩, ⟨areaIndex (3,5,8),false,(385307/1000000)⟩, ⟨areaIndex (3,4,8),false,(193039/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[389, 15, 12, 421, 391, 23],⟨areaIndex (1,3,8),false,(114319/250000)⟩⟩, .regular ⟨.polynomial 94,[433, 28, 5],⟨areaIndex (0,3,5),true,(7003/10000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 434, 409],⟨areaIndex (0,7,8),false,(47241/250000)⟩⟩, .regular ⟨.polynomial 80,[51, 42, 18],⟨areaIndex (0,4,9),true,(375877/500000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 425, 420],⟨areaIndex (1,2,4),true,(82307/200000)⟩⟩, .regular ⟨.polynomial 87,[29, 426, 52],⟨areaIndex (1,3,4),true,(22567/31250)⟩⟩,
   .regular ⟨.polynomial 95,[44, 27, 10],⟨areaIndex (1,3,5),true,(373067/500000)⟩⟩, .regular ⟨.polynomial 1,[428, 19, 22],⟨areaIndex (1,4,9),true,(14967/20000)⟩⟩,
   .regular ⟨.polynomial 69,[51, 20, 407],⟨areaIndex (1,5,9),true,(15653/25000)⟩⟩, .regular ⟨.polynomial 50,[15, 54, 416],⟨areaIndex (2,3,8),true,(91369/250000)⟩⟩,
   .regular ⟨.polynomial 51,[427, 12, 413],⟨areaIndex (2,4,9),true,(158801/500000)⟩⟩, .regular ⟨.polynomial 52,[425, 19, 410],⟨areaIndex (2,5,9),true,(96131/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(96131/250000)⟩, ⟨areaIndex (2,4,9),true,(158801/500000)⟩, ⟨areaIndex (2,3,8),true,(91369/250000)⟩,
   ⟨areaIndex (1,5,9),true,(15653/25000)⟩, ⟨areaIndex (1,4,9),true,(14967/20000)⟩, ⟨areaIndex (1,3,5),true,(373067/500000)⟩,
   ⟨areaIndex (1,3,4),true,(22567/31250)⟩, ⟨areaIndex (1,2,4),true,(82307/200000)⟩, ⟨areaIndex (0,4,9),true,(375877/500000)⟩,
   ⟨areaIndex (0,7,8),false,(47241/250000)⟩, ⟨areaIndex (0,3,5),true,(7003/10000)⟩, ⟨areaIndex (1,3,8),false,(114319/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 2,[452, 5, 449, 64, 26],⟨areaIndex (1,2,5),true,(289509/1000000)⟩⟩, .regular ⟨.polynomial 81,[453, 5, 451, 438, 405],⟨areaIndex (0,1,9),true,(12953/125000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 37, 439, 8, 403],⟨areaIndex (1,2,3),true,(50747/250000)⟩⟩, .regular ⟨.polynomial 58,[450, 422, 447, 5, 16],⟨areaIndex (2,3,7),true,(16621/100000)⟩⟩,
   .regular ⟨.polynomial 60,[448, 414, 49, 423, 13],⟨areaIndex (3,7,9),true,(190833/1000000)⟩⟩, .regular ⟨.polynomial 82,[46, 417, 44, 420, 45],⟨areaIndex (4,5,7),true,(148111/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[346, 65, 49, 439, 17],⟨areaIndex (0,4,8),true,(15201/125000)⟩⟩, .regular ⟨.polynomial 70,[50, 34, 0, 36, 19],⟨areaIndex (3,4,8),true,(281357/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[51, 421, 60, 427, 17],⟨areaIndex (3,5,8),true,(116407/500000)⟩⟩, .regular ⟨.polynomial 91,[11, 422, 435, 428, 31],⟨areaIndex (2,7,8),true,(5533/50000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 11, 18, 447, 411],⟨areaIndex (0,2,9),true,(116339/1000000)⟩⟩, .regular ⟨.polynomial 15,[445, 54, 428, 462, 444, 21, 419],⟨areaIndex (1,5,8),true,(82601/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(82601/500000)⟩, ⟨areaIndex (0,2,9),true,(116339/1000000)⟩, ⟨areaIndex (2,7,8),true,(5533/50000)⟩,
   ⟨areaIndex (3,5,8),true,(116407/500000)⟩, ⟨areaIndex (3,4,8),true,(281357/1000000)⟩, ⟨areaIndex (0,4,8),true,(15201/125000)⟩,
   ⟨areaIndex (4,5,7),true,(148111/1000000)⟩, ⟨areaIndex (3,7,9),true,(190833/1000000)⟩, ⟨areaIndex (2,3,7),true,(16621/100000)⟩,
   ⟨areaIndex (1,2,3),true,(50747/250000)⟩, ⟨areaIndex (0,1,9),true,(12953/125000)⟩, ⟨areaIndex (1,2,5),true,(289509/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 16,[445, 54, 39, 463, 16, 55, 420],⟨areaIndex (1,8,9),true,(375537/1000000)⟩⟩, .regular ⟨.polynomial 92,[439, 55, 424, 460, 13, 56, 420],⟨areaIndex (2,8,9),true,(199997/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 447, 5, 464, 57, 448, 417],⟨areaIndex (0,5,8),true,(85643/500000)⟩⟩, .regular ⟨.polynomial 18,[58, 19, 44, 465, 57, 448, 418],⟨areaIndex (0,8,9),true,(353721/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[356, 11, 3, 460, 14, 435, 28],⟨areaIndex (1,3,7),true,(67783/500000)⟩⟩, .regular ⟨.polynomial 62,[10, 12, 44, 461, 25, 436, 29],⟨areaIndex (3,4,7),true,(31907/125000)⟩⟩,
   .regular ⟨.polynomial 96,[470, 9, 17, 61, 467, 20, 29],⟨areaIndex (0,2,5),true,(39233/125000)⟩⟩, .regular ⟨.polynomial 22,[463, 430, 438, 56, 62, 431, 374],⟨areaIndex (0,7,8),true,(11879/100000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 431, 439, 23, 56, 432, 375],⟨areaIndex (1,7,8),true,(131903/1000000)⟩⟩, .regular ⟨.polynomial 90,[3, 432, 440, 49, 13, 433, 376],⟨areaIndex (4,7,8),true,(51219/500000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 432, 455, 17, 58, 437, 45],⟨areaIndex (1,7,9),true,(305369/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 16, 15],⟨areaIndex (0,3,4),true,(17663/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(17663/25000)⟩, ⟨areaIndex (1,7,9),true,(305369/1000000)⟩, ⟨areaIndex (4,7,8),true,(51219/500000)⟩,
   ⟨areaIndex (1,7,8),true,(131903/1000000)⟩, ⟨areaIndex (0,7,8),true,(11879/100000)⟩, ⟨areaIndex (0,2,5),true,(39233/125000)⟩,
   ⟨areaIndex (3,4,7),true,(31907/125000)⟩, ⟨areaIndex (1,3,7),true,(67783/500000)⟩, ⟨areaIndex (0,8,9),true,(353721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(85643/500000)⟩, ⟨areaIndex (2,8,9),true,(199997/1000000)⟩, ⟨areaIndex (1,8,9),true,(375537/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 93,[67, 9, 15],⟨areaIndex (0,3,5),true,(141531/200000)⟩⟩, .regular ⟨.polynomial 27,[469, 5, 444],⟨areaIndex (0,3,8),true,(30479/100000)⟩⟩,
   .regular ⟨.polynomial 73,[39, 10, 55],⟨areaIndex (0,3,9),true,(174667/500000)⟩⟩, .regular ⟨.polynomial 28,[20, 7, 5],⟨areaIndex (0,4,7),true,(85709/250000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 433, 443],⟨areaIndex (0,7,9),false,(444301/1000000)⟩⟩, .regular ⟨.polynomial 67,[14, 9, 442],⟨areaIndex (0,5,7),true,(95769/250000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 10, 443],⟨areaIndex (0,5,8),false,(157529/500000)⟩⟩, .regular ⟨.polynomial 75,[16, 15, 442],⟨areaIndex (0,5,9),true,(618007/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 11, 451],⟨areaIndex (1,3,8),true,(360469/1000000)⟩⟩, .regular ⟨.polynomial 76,[44, 20, 62],⟨areaIndex (1,3,9),true,(144419/500000)⟩⟩,
   .regular ⟨.polynomial 85,[467, 21, 61],⟨areaIndex (1,4,9),true,(377461/500000)⟩⟩, .regular ⟨.polynomial 32,[23, 14, 448],⟨areaIndex (1,5,7),true,(78021/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(78021/200000)⟩, ⟨areaIndex (1,4,9),true,(377461/500000)⟩, ⟨areaIndex (1,3,9),true,(144419/500000)⟩,
   ⟨areaIndex (1,3,8),true,(360469/1000000)⟩, ⟨areaIndex (0,5,9),true,(618007/1000000)⟩, ⟨areaIndex (0,5,8),false,(157529/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95769/250000)⟩, ⟨areaIndex (0,7,9),false,(444301/1000000)⟩, ⟨areaIndex (0,4,7),true,(85709/250000)⟩,
   ⟨areaIndex (0,3,9),true,(174667/500000)⟩, ⟨areaIndex (0,3,8),true,(30479/100000)⟩, ⟨areaIndex (0,3,5),true,(141531/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[32, 26, 455],⟨areaIndex (2,3,8),true,(36987/100000)⟩⟩, .regular ⟨.polynomial 36,[463, 23, 448],⟨areaIndex (2,5,9),true,(385997/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[30, 67, 59],⟨areaIndex (3,4,9),true,(53639/200000)⟩⟩, .regular ⟨.polynomial 37,[458, 34, 449],⟨areaIndex (3,8,9),true,(376833/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[34, 455, 452],⟨areaIndex (4,5,9),true,(334111/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 456, 451],⟨areaIndex (4,8,9),true,(144219/500000)⟩⟩,
   .support 97 ⟨areaIndex (4,5,9), areaIndex (4,8,9), areaIndex (4,5,8), (2697/5000)⟩ [1, 63] ⟨areaIndex (4,5,8),true,(48209/500000)⟩, .regular ⟨.polynomial 39,[19],⟨areaIndex (0,1,3),false,(7337/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[452, 36, 37, 18, 496, 41, 51],⟨areaIndex (1,2,8),true,(229603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[453, 37, 38, 19, 43, 11, 10],⟨areaIndex (1,8,9),true,(188483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[454, 38, 39, 20, 454],⟨areaIndex (3,4,8),false,(47779/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[455, 39, 40, 21, 454, 471],⟨areaIndex (3,5,8),false,(380979/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(380979/1000000)⟩, ⟨areaIndex (3,4,8),false,(47779/125000)⟩, ⟨areaIndex (1,8,9),true,(188483/500000)⟩,
   ⟨areaIndex (1,2,8),true,(229603/1000000)⟩, ⟨areaIndex (0,1,3),false,(7337/25000)⟩, ⟨areaIndex (4,5,8),true,(48209/500000)⟩,
   ⟨areaIndex (4,8,9),true,(144219/500000)⟩, ⟨areaIndex (4,5,9),true,(334111/1000000)⟩, ⟨areaIndex (3,8,9),true,(376833/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(53639/200000)⟩, ⟨areaIndex (2,5,9),true,(385997/1000000)⟩, ⟨areaIndex (2,3,8),true,(36987/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[456, 40, 41, 22, 453, 9],⟨areaIndex (4,8,9),false,(3757/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[456, 40, 34, 23, 38, 479, 11],⟨areaIndex (2,8,9),true,(100319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[63, 469, 30, 494, 457, 19],⟨areaIndex (0,5,7),false,(52169/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,8, false⟩,[64, 470, 31, 495, 391, 62],⟨areaIndex (1,7,8),false,(205701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[65, 471, 32, 496, 499, 15],⟨areaIndex (2,3,7),true,(1673/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[66, 472, 33, 497, 34, 406, 68],⟨areaIndex (2,5,7),false,(215659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[67, 473, 34, 498, 29, 45],⟨areaIndex (3,5,7),true,(116629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[4, 468, 35, 40, 36, 1],⟨areaIndex (2,5,8),false,(40053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[458, 1, 20, 39, 493, 486, 18],⟨areaIndex (2,7,9),true,(66557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[458, 15, 11, 490, 508, 465, 30],⟨areaIndex (0,3,8),false,(370997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[459, 16, 12, 491, 56, 463],⟨areaIndex (0,8,9),false,(116619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[460, 17, 13, 492, 462, 25],⟨areaIndex (1,3,8),false,(90721/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(90721/200000)⟩, ⟨areaIndex (0,8,9),false,(116619/250000)⟩, ⟨areaIndex (0,3,8),false,(370997/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(66557/500000)⟩, ⟨areaIndex (2,5,8),false,(40053/200000)⟩, ⟨areaIndex (3,5,7),true,(116629/500000)⟩,
   ⟨areaIndex (2,5,7),false,(215659/500000)⟩, ⟨areaIndex (2,3,7),true,(1673/10000)⟩, ⟨areaIndex (1,7,8),false,(205701/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(52169/100000)⟩, ⟨areaIndex (2,8,9),true,(100319/500000)⟩, ⟨areaIndex (4,8,9),false,(3757/10000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 94,[504, 30, 5],⟨areaIndex (0,3,5),true,(354667/500000)⟩⟩, .regular ⟨.polynomial 46,[3, 505, 480],⟨areaIndex (0,7,8),false,(184997/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[55, 46, 20],⟨areaIndex (0,4,9),true,(763767/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 496, 491],⟨areaIndex (1,2,4),true,(415603/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[31, 497, 56],⟨areaIndex (1,3,4),true,(367413/500000)⟩⟩, .regular ⟨.polynomial 95,[48, 29, 10],⟨areaIndex (1,3,5),true,(758929/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[499, 20, 24],⟨areaIndex (1,4,9),true,(189601/250000)⟩⟩, .regular ⟨.polynomial 69,[55, 21, 478],⟨areaIndex (1,5,9),true,(19849/31250)⟩⟩,
   .regular ⟨.polynomial 50,[15, 58, 487],⟨areaIndex (2,3,8),true,(4637/12500)⟩⟩, .regular ⟨.polynomial 51,[498, 12, 484],⟨areaIndex (2,4,9),true,(159557/500000)⟩⟩,
   .regular ⟨.polynomial 52,[496, 20, 481],⟨areaIndex (2,5,9),true,(193319/500000)⟩⟩, .regular ⟨.polynomial 2,[523, 5, 520, 68, 27],⟨areaIndex (1,2,5),true,(304819/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(304819/1000000)⟩, ⟨areaIndex (2,5,9),true,(193319/500000)⟩, ⟨areaIndex (2,4,9),true,(159557/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4637/12500)⟩, ⟨areaIndex (1,5,9),true,(19849/31250)⟩, ⟨areaIndex (1,4,9),true,(189601/250000)⟩,
   ⟨areaIndex (1,3,5),true,(758929/1000000)⟩, ⟨areaIndex (1,3,4),true,(367413/500000)⟩, ⟨areaIndex (1,2,4),true,(415603/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(763767/1000000)⟩, ⟨areaIndex (0,7,8),false,(184997/1000000)⟩, ⟨areaIndex (0,3,5),true,(354667/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 81,[524, 5, 522, 509, 476],⟨areaIndex (0,1,9),true,(104829/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 39, 510, 8, 474],⟨areaIndex (1,2,3),true,(213141/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 486, 44, 489, 45],⟨areaIndex (4,5,7),true,(75973/500000)⟩⟩, .regular ⟨.polynomial 98,[58, 485, 52, 494, 23],⟨areaIndex (3,7,9),true,(24919/125000)⟩⟩,
   .regular ⟨.polynomial 88,[416, 68, 50, 509, 16],⟨areaIndex (0,4,8),true,(31093/250000)⟩⟩, .regular ⟨.polynomial 70,[51, 35, 0, 37, 18],⟨areaIndex (3,4,8),true,(288933/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[52, 491, 63, 497, 16],⟨areaIndex (3,5,8),true,(7479/31250)⟩⟩, .regular ⟨.polynomial 91,[10, 492, 505, 498, 31],⟨areaIndex (2,7,8),true,(14157/125000)⟩⟩,
   .regular ⟨.polynomial 15,[514, 54, 37, 531, 513, 19, 488],⟨areaIndex (1,5,8),true,(167183/1000000)⟩⟩, .regular ⟨.polynomial 16,[514, 54, 39, 532, 14, 55, 489],⟨areaIndex (1,8,9),true,(382753/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[508, 55, 493, 529, 11, 56, 489],⟨areaIndex (2,8,9),true,(202997/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 516, 4, 533, 57, 517, 486],⟨areaIndex (0,5,8),true,(86709/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(86709/500000)⟩, ⟨areaIndex (2,8,9),true,(202997/1000000)⟩, ⟨areaIndex (1,8,9),true,(382753/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(167183/1000000)⟩, ⟨areaIndex (2,7,8),true,(14157/125000)⟩, ⟨areaIndex (3,5,8),true,(7479/31250)⟩,
   ⟨areaIndex (3,4,8),true,(288933/1000000)⟩, ⟨areaIndex (0,4,8),true,(31093/250000)⟩, ⟨areaIndex (3,7,9),true,(24919/125000)⟩,
   ⟨areaIndex (4,5,7),true,(75973/500000)⟩, ⟨areaIndex (1,2,3),true,(213141/1000000)⟩, ⟨areaIndex (0,1,9),true,(104829/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 18,[58, 17, 44, 534, 57, 517, 487],⟨areaIndex (0,8,9),true,(90261/250000)⟩⟩, .regular ⟨.polynomial 89,[425, 9, 3, 529, 12, 504, 26],⟨areaIndex (1,3,7),true,(34961/250000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 10, 44, 530, 23, 505, 27],⟨areaIndex (3,4,7),true,(131463/500000)⟩⟩, .regular ⟨.polynomial 99,[23, 11, 17, 1, 524, 0, 488],⟨areaIndex (2,3,7),true,(85949/500000)⟩⟩,
   .regular ⟨.polynomial 96,[540, 9, 16, 62, 537, 19, 28],⟨areaIndex (0,2,5),true,(16497/50000)⟩⟩, .regular ⟨.polynomial 22,[533, 500, 508, 57, 63, 501, 444],⟨areaIndex (0,7,8),true,(7501/62500)⟩⟩,
   .regular ⟨.polynomial 63,[4, 501, 509, 22, 57, 502, 445],⟨areaIndex (1,7,8),true,(33539/250000)⟩⟩, .regular ⟨.polynomial 90,[4, 502, 510, 50, 13, 503, 446],⟨areaIndex (4,7,8),true,(104677/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 502, 525, 16, 59, 507, 45],⟨areaIndex (1,7,9),true,(314997/1000000)⟩⟩, .regular ⟨.polynomial 26,[67, 16, 15],⟨areaIndex (0,3,4),true,(143619/200000)⟩⟩,
   .regular ⟨.polynomial 93,[68, 10, 15],⟨areaIndex (0,3,5),true,(22423/31250)⟩⟩, .regular ⟨.polynomial 27,[539, 5, 514],⟨areaIndex (0,3,8),true,(9563/31250)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(9563/31250)⟩, ⟨areaIndex (0,3,5),true,(22423/31250)⟩, ⟨areaIndex (0,3,4),true,(143619/200000)⟩,
   ⟨areaIndex (1,7,9),true,(314997/1000000)⟩, ⟨areaIndex (4,7,8),true,(104677/1000000)⟩, ⟨areaIndex (1,7,8),true,(33539/250000)⟩,
   ⟨areaIndex (0,7,8),true,(7501/62500)⟩, ⟨areaIndex (0,2,5),true,(16497/50000)⟩, ⟨areaIndex (2,3,7),true,(85949/500000)⟩,
   ⟨areaIndex (3,4,7),true,(131463/500000)⟩, ⟨areaIndex (1,3,7),true,(34961/250000)⟩, ⟨areaIndex (0,8,9),true,(90261/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 73,[38, 11, 56],⟨areaIndex (0,3,9),true,(2293/6250)⟩⟩, .regular ⟨.polynomial 28,[20, 7, 5],⟨areaIndex (0,4,7),true,(69813/200000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 503, 513],⟨areaIndex (0,7,9),false,(54759/125000)⟩⟩, .regular ⟨.polynomial 67,[15, 9, 512],⟨areaIndex (0,5,7),true,(193217/500000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 10, 513],⟨areaIndex (0,5,8),false,(154337/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 10, 520],⟨areaIndex (1,3,8),true,(367/1000)⟩⟩,
   .regular ⟨.polynomial 76,[42, 20, 62],⟨areaIndex (1,3,9),true,(305981/1000000)⟩⟩, .regular ⟨.polynomial 85,[536, 21, 61],⟨areaIndex (1,4,9),true,(764191/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 13, 517],⟨areaIndex (1,5,7),true,(394339/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 534, 18],⟨areaIndex (2,3,4),true,(32989/62500)⟩⟩,
   .regular ⟨.polynomial 35,[18, 26, 525],⟨areaIndex (2,3,8),true,(189077/500000)⟩⟩, .regular ⟨.polynomial 36,[533, 24, 518],⟨areaIndex (2,5,9),true,(388997/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(388997/1000000)⟩, ⟨areaIndex (2,3,8),true,(189077/500000)⟩, ⟨areaIndex (2,3,4),true,(32989/62500)⟩,
   ⟨areaIndex (1,5,7),true,(394339/1000000)⟩, ⟨areaIndex (1,4,9),true,(764191/1000000)⟩, ⟨areaIndex (1,3,9),true,(305981/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(367/1000)⟩, ⟨areaIndex (0,5,8),false,(154337/500000)⟩, ⟨areaIndex (0,5,7),true,(193217/500000)⟩,
   ⟨areaIndex (0,7,9),false,(54759/125000)⟩, ⟨areaIndex (0,4,7),true,(69813/200000)⟩, ⟨areaIndex (0,3,9),true,(2293/6250)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 78,[30, 68, 59],⟨areaIndex (3,4,9),true,(145033/500000)⟩⟩, .regular ⟨.polynomial 37,[528, 33, 519],⟨areaIndex (3,8,9),true,(48169/125000)⟩⟩,
   .regular ⟨.polynomial 86,[35, 525, 522],⟨areaIndex (4,5,9),true,(168973/500000)⟩⟩, .regular ⟨.polynomial 38,[19, 526, 521],⟨areaIndex (4,8,9),true,(290677/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18],⟨areaIndex (0,1,3),false,(56381/200000)⟩⟩, .regular ⟨.polynomial 100,[2],⟨areaIndex (3,4,9),false,(542191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[522, 27, 16, 558, 564, 517],⟨areaIndex (1,4,7),false,(87783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[523, 37, 38, 19, 567, 41, 51],⟨areaIndex (1,2,8),true,(233563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[524, 38, 39, 20, 43, 13, 12],⟨areaIndex (1,8,9),true,(192647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[525, 39, 40, 21, 525],⟨areaIndex (3,4,8),false,(189121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[526, 40, 41, 22, 525, 542],⟨areaIndex (3,5,8),false,(75299/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[527, 41, 42, 23, 524, 10],⟨areaIndex (4,8,9),false,(91769/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(91769/250000)⟩, ⟨areaIndex (3,5,8),false,(75299/200000)⟩, ⟨areaIndex (3,4,8),false,(189121/500000)⟩,
   ⟨areaIndex (1,8,9),true,(192647/500000)⟩, ⟨areaIndex (1,2,8),true,(233563/1000000)⟩, ⟨areaIndex (1,4,7),false,(87783/200000)⟩,
   ⟨areaIndex (3,4,9),false,(542191/1000000)⟩, ⟨areaIndex (0,1,3),false,(56381/200000)⟩, ⟨areaIndex (4,8,9),true,(290677/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(168973/500000)⟩, ⟨areaIndex (3,8,9),true,(48169/125000)⟩, ⟨areaIndex (3,4,9),true,(145033/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[62, 539, 30, 564, 527, 19],⟨areaIndex (0,5,7),false,(16133/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,8, false⟩,[63, 540, 31, 565, 461, 61],⟨areaIndex (1,7,8),false,(10059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[64, 541, 32, 566, 33, 475, 66],⟨areaIndex (2,5,7),false,(52471/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[65, 542, 33, 567, 28, 44],⟨areaIndex (3,5,7),true,(119931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, true⟩,[66, 543, 34, 568, 47, 6],⟨areaIndex (4,7,8),false,(157433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[4, 538, 35, 41, 36, 2],⟨areaIndex (2,5,8),false,(187129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[528, 2, 21, 40, 563, 556, 18],⟨areaIndex (2,7,9),true,(33701/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[528, 15, 10, 560, 578, 535, 30],⟨areaIndex (0,3,8),false,(366699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[529, 16, 11, 561, 55, 533],⟨areaIndex (0,8,9),false,(115897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[530, 17, 12, 562, 532, 26],⟨areaIndex (1,3,8),false,(89929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[531, 18, 13, 563, 531],⟨areaIndex (1,8,9),false,(100031/200000)⟩⟩, .regular ⟨.polynomial 101,[35, 54, 53],⟨areaIndex (0,3,4),true,(719321/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(719321/1000000)⟩, ⟨areaIndex (1,8,9),false,(100031/200000)⟩, ⟨areaIndex (1,3,8),false,(89929/200000)⟩,
   ⟨areaIndex (0,8,9),false,(115897/250000)⟩, ⟨areaIndex (0,3,8),false,(366699/1000000)⟩, ⟨areaIndex (2,7,9),true,(33701/250000)⟩,
   ⟨areaIndex (2,5,8),false,(187129/1000000)⟩, ⟨areaIndex (4,7,8),false,(157433/1000000)⟩, ⟨areaIndex (3,5,7),true,(119931/500000)⟩,
   ⟨areaIndex (2,5,7),false,(52471/125000)⟩, ⟨areaIndex (1,7,8),false,(10059/50000)⟩, ⟨areaIndex (0,5,7),false,(16133/31250)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 94,[576, 32, 8],⟨areaIndex (0,3,5),true,(11239/15625)⟩⟩, .regular ⟨.polynomial 80,[56, 48, 21],⟨areaIndex (0,4,9),true,(776093/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 567, 562],⟨areaIndex (1,2,4),true,(419563/1000000)⟩⟩, .regular ⟨.polynomial 87,[33, 568, 57],⟨areaIndex (1,3,4),true,(748933/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[50, 31, 12],⟨areaIndex (1,3,5),true,(154809/200000)⟩⟩, .regular ⟨.polynomial 1,[570, 20, 25],⟨areaIndex (1,4,9),true,(768971/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[57, 21, 549],⟨areaIndex (1,5,9),true,(645477/1000000)⟩⟩, .regular ⟨.polynomial 51,[568, 12, 554],⟨areaIndex (2,4,9),true,(80201/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 64, 552],⟨areaIndex (3,5,9),true,(266107/500000)⟩⟩, .regular ⟨.polynomial 2,[593, 4, 590, 67, 28],⟨areaIndex (1,2,5),true,(325671/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[594, 4, 592, 579, 546],⟨areaIndex (0,1,9),true,(6631/62500)⟩⟩, .regular ⟨.polynomial 55,[8, 40, 580, 7, 544],⟨areaIndex (1,2,3),true,(224057/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(224057/1000000)⟩, ⟨areaIndex (0,1,9),true,(6631/62500)⟩, ⟨areaIndex (1,2,5),true,(325671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(266107/500000)⟩, ⟨areaIndex (2,4,9),true,(80201/250000)⟩, ⟨areaIndex (1,5,9),true,(645477/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(768971/1000000)⟩, ⟨areaIndex (1,3,5),true,(154809/200000)⟩, ⟨areaIndex (1,3,4),true,(748933/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(419563/1000000)⟩, ⟨areaIndex (0,4,9),true,(776093/1000000)⟩, ⟨areaIndex (0,3,5),true,(11239/15625)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 82,[46, 556, 44, 559, 45],⟨areaIndex (4,5,7),true,(156141/1000000)⟩⟩, .regular ⟨.polynomial 98,[59, 555, 52, 564, 23],⟨areaIndex (3,7,9),true,(10513/50000)⟩⟩,
   .regular ⟨.polynomial 102,[59, 559, 565, 1, 21],⟨areaIndex (3,5,7),true,(123777/500000)⟩⟩, .regular ⟨.polynomial 103,[487, 40, 51, 31, 17],⟨areaIndex (0,2,8),true,(242861/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[488, 70, 52, 581, 18],⟨areaIndex (0,4,8),true,(63701/500000)⟩⟩, .regular ⟨.polynomial 70,[53, 37, 0, 39, 20],⟨areaIndex (3,4,8),true,(148889/500000)⟩⟩,
   .regular ⟨.polynomial 104,[48, 563, 69, 569, 28],⟨areaIndex (3,5,8),true,(123469/500000)⟩⟩, .regular ⟨.polynomial 91,[44, 564, 577, 570, 32],⟨areaIndex (2,7,8),true,(58191/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 12, 18, 589, 553],⟨areaIndex (0,2,9),true,(120173/1000000)⟩⟩, .regular ⟨.polynomial 105,[51, 0, 43, 605, 50, 5, 22],⟨areaIndex (0,2,3),true,(38551/125000)⟩⟩,
   .regular ⟨.polynomial 16,[587, 57, 42, 605, 16, 58, 562],⟨areaIndex (1,8,9),true,(9759/25000)⟩⟩, .regular ⟨.polynomial 92,[581, 58, 566, 1, 47, 59, 562],⟨areaIndex (2,8,9),true,(41321/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(41321/200000)⟩, ⟨areaIndex (1,8,9),true,(9759/25000)⟩, ⟨areaIndex (0,2,3),true,(38551/125000)⟩,
   ⟨areaIndex (0,2,9),true,(120173/1000000)⟩, ⟨areaIndex (2,7,8),true,(58191/500000)⟩, ⟨areaIndex (3,5,8),true,(123469/500000)⟩,
   ⟨areaIndex (3,4,8),true,(148889/500000)⟩, ⟨areaIndex (0,4,8),true,(63701/500000)⟩, ⟨areaIndex (0,2,8),true,(242861/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(123777/500000)⟩, ⟨areaIndex (3,7,9),true,(10513/50000)⟩, ⟨areaIndex (4,5,7),true,(156141/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 106,[12, 7, 50, 496, 21, 60, 559],⟨areaIndex (0,2,8),true,(3077/12500)⟩⟩, .regular ⟨.polynomial 17,[24, 590, 6, 607, 61, 591, 560],⟨areaIndex (0,5,8),true,(175799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 20, 48, 608, 61, 591, 561],⟨areaIndex (0,8,9),true,(369013/1000000)⟩⟩, .regular ⟨.polynomial 71,[12, 592, 572, 23, 578, 593, 44],⟨areaIndex (3,5,8),true,(49721/200000)⟩⟩,
   .regular ⟨.polynomial 89,[500, 14, 5, 604, 17, 579, 31],⟨areaIndex (1,3,7),true,(144843/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 15, 49, 605, 27, 580, 32],⟨areaIndex (3,4,7),true,(135893/500000)⟩⟩,
   .regular ⟨.polynomial 99,[27, 16, 22, 1, 599, 0, 563],⟨areaIndex (2,3,7),true,(22623/125000)⟩⟩, .regular ⟨.polynomial 96,[615, 3, 21, 67, 612, 56, 33],⟨areaIndex (0,2,5),true,(14051/40000)⟩⟩,
   .regular ⟨.polynomial 107,[28, 577, 597, 17, 62, 19, 46],⟨areaIndex (1,5,7),true,(39651/100000)⟩⟩, .regular ⟨.polynomial 108,[33, 576, 16, 24, 69, 54, 47],⟨areaIndex (0,5,9),true,(629541/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[610, 577, 585, 0, 70, 578, 521],⟨areaIndex (0,7,8),true,(121523/1000000)⟩⟩, .regular ⟨.polynomial 63,[6, 578, 586, 28, 65, 579, 522],⟨areaIndex (1,7,8),true,(136737/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136737/1000000)⟩, ⟨areaIndex (0,7,8),true,(121523/1000000)⟩, ⟨areaIndex (0,5,9),true,(629541/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(39651/100000)⟩, ⟨areaIndex (0,2,5),true,(14051/40000)⟩, ⟨areaIndex (2,3,7),true,(22623/125000)⟩,
   ⟨areaIndex (3,4,7),true,(135893/500000)⟩, ⟨areaIndex (1,3,7),true,(144843/1000000)⟩, ⟨areaIndex (3,5,8),true,(49721/200000)⟩,
   ⟨areaIndex (0,8,9),true,(369013/1000000)⟩, ⟨areaIndex (0,5,8),true,(175799/1000000)⟩, ⟨areaIndex (0,2,8),true,(3077/12500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 90,[6, 579, 587, 57, 18, 580, 523],⟨areaIndex (4,7,8),true,(53611/500000)⟩⟩, .regular ⟨.polynomial 109,[12, 20, 597],⟨areaIndex (0,2,4),true,(233281/500000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 21, 20],⟨areaIndex (0,3,4),true,(182799/250000)⟩⟩, .regular ⟨.polynomial 110,[0, 576, 57],⟨areaIndex (0,3,9),false,(172783/250000)⟩⟩,
   .regular ⟨.polynomial 93,[76, 14, 12],⟨areaIndex (0,3,5),true,(36521/50000)⟩⟩, .regular ⟨.polynomial 27,[617, 6, 592],⟨areaIndex (0,3,8),true,(307523/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[46, 15, 64],⟨areaIndex (0,3,9),true,(193833/500000)⟩⟩, .regular ⟨.polynomial 28,[26, 8, 6],⟨areaIndex (0,4,7),true,(356147/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 581, 591],⟨areaIndex (0,7,9),false,(43099/100000)⟩⟩, .regular ⟨.polynomial 67,[19, 10, 590],⟨areaIndex (0,5,7),true,(195161/500000)⟩⟩,
   .regular ⟨.polynomial 67,[57, 11, 591],⟨areaIndex (0,5,8),false,(301733/1000000)⟩⟩, .regular ⟨.polynomial 111,[18, 14, 32],⟨areaIndex (1,3,5),true,(788907/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(788907/1000000)⟩, ⟨areaIndex (0,5,8),false,(301733/1000000)⟩, ⟨areaIndex (0,5,7),true,(195161/500000)⟩,
   ⟨areaIndex (0,7,9),false,(43099/100000)⟩, ⟨areaIndex (0,4,7),true,(356147/1000000)⟩, ⟨areaIndex (0,3,9),true,(193833/500000)⟩,
   ⟨areaIndex (0,3,8),true,(307523/1000000)⟩, ⟨areaIndex (0,3,5),true,(36521/50000)⟩, ⟨areaIndex (0,3,9),false,(172783/250000)⟩,
   ⟨areaIndex (0,3,4),true,(182799/250000)⟩, ⟨areaIndex (0,2,4),true,(233281/500000)⟩, ⟨areaIndex (4,7,8),true,(53611/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 31,[19, 12, 599],⟨areaIndex (1,3,8),true,(18729/50000)⟩⟩, .regular ⟨.polynomial 76,[51, 26, 71],⟨areaIndex (1,3,9),true,(326067/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[615, 27, 70],⟨areaIndex (1,4,9),true,(774037/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 31, 602],⟨areaIndex (2,3,8),true,(195183/500000)⟩⟩,
   .regular ⟨.polynomial 112,[610, 32, 597],⟨areaIndex (2,5,7),true,(151191/500000)⟩⟩, .regular ⟨.polynomial 36,[611, 29, 596],⟨areaIndex (2,5,9),true,(78521/200000)⟩⟩,
   .regular ⟨.polynomial 78,[36, 76, 66],⟨areaIndex (3,4,9),true,(158027/500000)⟩⟩, .regular ⟨.polynomial 37,[606, 41, 597],⟨areaIndex (3,8,9),true,(19813/50000)⟩⟩,
   .regular ⟨.polynomial 86,[43, 603, 600],⟨areaIndex (4,5,9),true,(342141/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 604, 599],⟨areaIndex (4,8,9),true,(146611/500000)⟩⟩,
   .support 97 ⟨areaIndex (4,5,9), areaIndex (4,8,9), areaIndex (4,5,8), (2697/5000)⟩ [1, 70] ⟨areaIndex (4,5,8),true,(13663/125000)⟩, .regular ⟨.polynomial 39,[20],⟨areaIndex (0,1,3),false,(67201/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(67201/250000)⟩, ⟨areaIndex (4,5,8),true,(13663/125000)⟩, ⟨areaIndex (4,8,9),true,(146611/500000)⟩,
   ⟨areaIndex (4,5,9),true,(342141/1000000)⟩, ⟨areaIndex (3,8,9),true,(19813/50000)⟩, ⟨areaIndex (3,4,9),true,(158027/500000)⟩,
   ⟨areaIndex (2,5,9),true,(78521/200000)⟩, ⟨areaIndex (2,5,7),true,(151191/500000)⟩, ⟨areaIndex (2,3,8),true,(195183/500000)⟩,
   ⟨areaIndex (1,4,9),true,(774037/1000000)⟩, ⟨areaIndex (1,3,9),true,(326067/1000000)⟩, ⟨areaIndex (1,3,8),true,(18729/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 100,[3],⟨areaIndex (3,4,9),false,(134499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[601, 31, 17, 637, 643, 596],⟨areaIndex (1,4,7),false,(428313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[602, 44, 45, 20, 646, 50, 59],⟨areaIndex (1,2,8),true,(2973/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[603, 45, 46, 21, 52, 13, 12],⟨areaIndex (1,8,9),true,(98693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[604, 46, 47, 22, 604],⟨areaIndex (3,4,8),false,(74741/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,5, true⟩,[605, 47, 48, 23, 604, 621],⟨areaIndex (3,5,8),false,(46423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[606, 48, 49, 24, 26, 5],⟨areaIndex (3,8,9),false,(104801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[607, 49, 50, 25, 604, 12],⟨areaIndex (4,8,9),false,(356957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[72, 619, 33, 644, 607, 21],⟨areaIndex (0,5,7),false,(510231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,8, false⟩,[73, 620, 34, 645, 541, 71],⟨areaIndex (1,7,8),false,(19627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[74, 621, 35, 646, 38, 555, 76],⟨areaIndex (2,5,7),false,(81063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[75, 622, 36, 647, 30, 43],⟨areaIndex (3,5,7),true,(124147/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(124147/500000)⟩, ⟨areaIndex (2,5,7),false,(81063/200000)⟩, ⟨areaIndex (1,7,8),false,(19627/100000)⟩,
   ⟨areaIndex (0,5,7),false,(510231/1000000)⟩, ⟨areaIndex (4,8,9),false,(356957/1000000)⟩, ⟨areaIndex (3,8,9),false,(104801/200000)⟩,
   ⟨areaIndex (3,5,8),false,(46423/125000)⟩, ⟨areaIndex (3,4,8),false,(74741/200000)⟩, ⟨areaIndex (1,8,9),true,(98693/250000)⟩,
   ⟨areaIndex (1,2,8),true,(2973/12500)⟩, ⟨areaIndex (1,4,7),false,(428313/1000000)⟩, ⟨areaIndex (3,4,9),false,(134499/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,8, true⟩,[76, 623, 37, 648, 55, 7],⟨areaIndex (4,7,8),false,(151841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[610, 15, 46, 56, 610],⟨areaIndex (0,8,9),false,(459513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[5, 619, 39, 48, 42, 3],⟨areaIndex (2,5,8),false,(170877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[608, 17, 11, 640, 658, 615, 32],⟨areaIndex (0,3,8),false,(14469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[609, 18, 12, 641, 611, 26],⟨areaIndex (1,3,8),false,(445079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[610, 19, 13, 642, 610],⟨areaIndex (1,8,9),false,(49761/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[563, 50, 636, 26, 68, 30],⟨areaIndex (1,5,8),true,(42539/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[11, 621, 626, 42, 41, 54, 58],⟨areaIndex (0,2,7),true,(243243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, false⟩,[12, 622, 627, 43, 72, 56],⟨areaIndex (2,7,9),true,(2147/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[13, 623, 628, 44, 13],⟨areaIndex (4,7,9),false,(31347/200000)⟩⟩,
   .regular ⟨.polynomial 101,[40, 65, 64],⟨areaIndex (0,3,4),true,(732703/1000000)⟩⟩, .regular ⟨.polynomial 113,[41, 57, 55],⟨areaIndex (0,3,5),true,(731927/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(731927/1000000)⟩, ⟨areaIndex (0,3,4),true,(732703/1000000)⟩, ⟨areaIndex (4,7,9),false,(31347/200000)⟩,
   ⟨areaIndex (2,7,9),true,(2147/15625)⟩, ⟨areaIndex (0,2,7),true,(243243/1000000)⟩, ⟨areaIndex (1,5,8),true,(42539/250000)⟩,
   ⟨areaIndex (1,8,9),false,(49761/100000)⟩, ⟨areaIndex (1,3,8),false,(445079/1000000)⟩, ⟨areaIndex (0,3,8),false,(14469/40000)⟩,
   ⟨areaIndex (2,5,8),false,(170877/1000000)⟩, ⟨areaIndex (0,8,9),false,(459513/1000000)⟩, ⟨areaIndex (4,7,8),false,(151841/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 46,[8, 660, 635],⟨areaIndex (0,7,8),false,(7029/40000)⟩⟩, .regular ⟨.polynomial 80,[68, 58, 27],⟨areaIndex (0,4,9),true,(789637/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 651, 646],⟨areaIndex (1,2,4),true,(2649/6250)⟩⟩, .regular ⟨.polynomial 87,[38, 652, 69],⟨areaIndex (1,3,4),true,(382679/500000)⟩⟩,
   .regular ⟨.polynomial 114,[39, 9, 60],⟨areaIndex (1,3,5),true,(793341/1000000)⟩⟩, .regular ⟨.polynomial 1,[654, 25, 31],⟨areaIndex (1,4,9),true,(390497/500000)⟩⟩,
   .regular ⟨.polynomial 115,[650, 648, 31],⟨areaIndex (2,4,5),true,(36913/125000)⟩⟩, .regular ⟨.polynomial 51,[652, 10, 638],⟨areaIndex (2,4,9),true,(20213/62500)⟩⟩,
   .regular ⟨.polynomial 53,[20, 78, 636],⟨areaIndex (3,5,9),true,(275777/500000)⟩⟩, .regular ⟨.polynomial 2,[677, 4, 674, 81, 33],⟨areaIndex (1,2,5),true,(87999/250000)⟩⟩,
   .regular ⟨.polynomial 81,[678, 4, 676, 663, 630],⟨areaIndex (0,1,9),true,(107537/1000000)⟩⟩, .regular ⟨.polynomial 116,[1, 67, 6, 653, 580],⟨areaIndex (1,5,8),true,(88913/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(88913/500000)⟩, ⟨areaIndex (0,1,9),true,(107537/1000000)⟩, ⟨areaIndex (1,2,5),true,(87999/250000)⟩,
   ⟨areaIndex (3,5,9),true,(275777/500000)⟩, ⟨areaIndex (2,4,9),true,(20213/62500)⟩, ⟨areaIndex (2,4,5),true,(36913/125000)⟩,
   ⟨areaIndex (1,4,9),true,(390497/500000)⟩, ⟨areaIndex (1,3,5),true,(793341/1000000)⟩, ⟨areaIndex (1,3,4),true,(382679/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2649/6250)⟩, ⟨areaIndex (0,4,9),true,(789637/1000000)⟩, ⟨areaIndex (0,7,8),false,(7029/40000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 82,[52, 640, 50, 643, 51],⟨areaIndex (4,5,7),true,(80537/500000)⟩⟩, .regular ⟨.polynomial 102,[67, 642, 648, 0, 24],⟨areaIndex (3,5,7),true,(265119/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 640, 649, 645, 25],⟨areaIndex (3,7,9),true,(8937/40000)⟩⟩, .regular ⟨.polynomial 103,[571, 47, 57, 36, 22],⟨areaIndex (0,2,8),true,(62959/250000)⟩⟩,
   .regular ⟨.polynomial 88,[572, 82, 58, 665, 23],⟨areaIndex (0,4,8),true,(65503/500000)⟩⟩, .regular ⟨.polynomial 70,[59, 43, 0, 45, 36],⟨areaIndex (0,8,9),true,(190103/500000)⟩⟩,
   .regular ⟨.polynomial 70,[60, 44, 1, 46, 28],⟨areaIndex (3,4,8),true,(309207/1000000)⟩⟩, .regular ⟨.polynomial 104,[54, 648, 7, 654, 33],⟨areaIndex (3,5,8),true,(1047/4000)⟩⟩,
   .regular ⟨.polynomial 91,[52, 649, 662, 655, 38],⟨areaIndex (2,7,8),true,(121041/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 13, 19, 674, 638],⟨areaIndex (0,2,9),true,(61219/500000)⟩⟩,
   .regular ⟨.polynomial 105,[57, 0, 50, 690, 56, 6, 28],⟨areaIndex (0,2,3),true,(82811/250000)⟩⟩, .regular ⟨.polynomial 16,[672, 64, 49, 690, 17, 65, 647],⟨areaIndex (1,8,9),true,(399257/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(399257/1000000)⟩, ⟨areaIndex (0,2,3),true,(82811/250000)⟩, ⟨areaIndex (0,2,9),true,(61219/500000)⟩,
   ⟨areaIndex (2,7,8),true,(121041/1000000)⟩, ⟨areaIndex (3,5,8),true,(1047/4000)⟩, ⟨areaIndex (3,4,8),true,(309207/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(190103/500000)⟩, ⟨areaIndex (0,4,8),true,(65503/500000)⟩, ⟨areaIndex (0,2,8),true,(62959/250000)⟩,
   ⟨areaIndex (3,7,9),true,(8937/40000)⟩, ⟨areaIndex (3,5,7),true,(265119/1000000)⟩, ⟨areaIndex (4,5,7),true,(80537/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 92,[666, 65, 651, 1, 54, 66, 647],⟨areaIndex (2,8,9),true,(213141/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 674, 5, 691, 67, 675, 644],⟨areaIndex (0,5,8),true,(179513/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[12, 675, 655, 22, 661, 676, 48],⟨areaIndex (3,5,8),true,(262139/1000000)⟩⟩, .regular ⟨.polynomial 89,[583, 12, 3, 687, 16, 662, 37],⟨areaIndex (1,3,7),true,(75539/500000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 13, 54, 688, 26, 663, 38],⟨areaIndex (3,4,7),true,(56571/200000)⟩⟩, .regular ⟨.polynomial 99,[26, 14, 21, 1, 682, 0, 646],⟨areaIndex (2,3,7),true,(48047/250000)⟩⟩,
   .regular ⟨.polynomial 96,[698, 3, 20, 72, 695, 62, 37],⟨areaIndex (0,2,5),true,(7591/20000)⟩⟩, .regular ⟨.polynomial 117,[659, 12, 662, 4, 58, 666, 48],⟨areaIndex (4,5,7),true,(40531/250000)⟩⟩,
   .regular ⟨.polynomial 118,[33, 661, 15, 18, 74, 0, 51],⟨areaIndex (0,5,7),true,(102173/250000)⟩⟩, .regular ⟨.polynomial 108,[34, 660, 16, 24, 75, 60, 52],⟨areaIndex (0,5,9),true,(657241/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[694, 661, 669, 0, 76, 662, 605],⟨areaIndex (0,7,8),true,(62487/500000)⟩⟩, .regular ⟨.polynomial 22,[695, 662, 670, 1, 77, 663, 34],⟨areaIndex (3,5,9),true,(279903/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(279903/500000)⟩, ⟨areaIndex (0,7,8),true,(62487/500000)⟩, ⟨areaIndex (0,5,9),true,(657241/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(102173/250000)⟩, ⟨areaIndex (4,5,7),true,(40531/250000)⟩, ⟨areaIndex (0,2,5),true,(7591/20000)⟩,
   ⟨areaIndex (2,3,7),true,(48047/250000)⟩, ⟨areaIndex (3,4,7),true,(56571/200000)⟩, ⟨areaIndex (1,3,7),true,(75539/500000)⟩,
   ⟨areaIndex (3,5,8),true,(262139/1000000)⟩, ⟨areaIndex (0,5,8),true,(179513/1000000)⟩, ⟨areaIndex (2,8,9),true,(213141/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 119,[32, 663, 685, 0, 71, 63, 55],⟨areaIndex (1,5,9),true,(672721/1000000)⟩⟩, .regular ⟨.polynomial 63,[9, 664, 672, 0, 72, 665, 608],⟨areaIndex (1,7,8),true,(35397/250000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 664, 21, 23, 80, 669, 57],⟨areaIndex (0,7,9),true,(337193/1000000)⟩⟩, .regular ⟨.polynomial 72,[35, 665, 688, 24, 74, 670, 58],⟨areaIndex (1,7,9),true,(67857/200000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 23, 21],⟨areaIndex (0,3,4),true,(93467/125000)⟩⟩, .regular ⟨.polynomial 110,[0, 662, 64],⟨areaIndex (0,3,9),false,(670397/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[702, 9, 28],⟨areaIndex (0,3,5),true,(766811/1000000)⟩⟩, .regular ⟨.polynomial 27,[51, 8, 678],⟨areaIndex (0,3,7),false,(143751/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[704, 9, 679],⟨areaIndex (0,3,8),true,(155487/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 6, 30],⟨areaIndex (0,3,9),true,(416867/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[29, 28, 72],⟨areaIndex (0,4,9),true,(402217/500000)⟩⟩, .regular ⟨.polynomial 67,[62, 12, 676],⟨areaIndex (0,5,8),false,(292257/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(292257/1000000)⟩, ⟨areaIndex (0,4,9),true,(402217/500000)⟩, ⟨areaIndex (0,3,9),true,(416867/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(155487/500000)⟩, ⟨areaIndex (0,3,7),false,(143751/1000000)⟩, ⟨areaIndex (0,3,5),true,(766811/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(670397/1000000)⟩, ⟨areaIndex (0,3,4),true,(93467/125000)⟩, ⟨areaIndex (1,7,9),true,(67857/200000)⟩,
   ⟨areaIndex (0,7,9),true,(337193/1000000)⟩, ⟨areaIndex (1,7,8),true,(35397/250000)⟩, ⟨areaIndex (1,5,9),true,(672721/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 30,[83, 697, 29],⟨areaIndex (1,3,4),true,(776787/1000000)⟩⟩, .regular ⟨.polynomial 31,[56, 11, 684],⟨areaIndex (1,3,7),false,(210491/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 12, 685],⟨areaIndex (1,3,8),true,(192833/500000)⟩⟩, .regular ⟨.polynomial 120,[1, 11, 36],⟨areaIndex (1,3,9),true,(352219/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[701, 28, 78],⟨areaIndex (1,4,9),true,(785479/1000000)⟩⟩, .regular ⟨.polynomial 121,[23, 84, 39],⟨areaIndex (2,3,5),true,(759689/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[696, 33, 683],⟨areaIndex (2,5,7),true,(307041/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 40, 57],⟨areaIndex (3,4,9),true,(69909/200000)⟩⟩,
   .regular ⟨.polynomial 122,[42, 41, 684],⟨areaIndex (3,5,9),true,(72693/125000)⟩⟩, .regular ⟨.polynomial 37,[692, 42, 683],⟨areaIndex (3,8,9),true,(16377/40000)⟩⟩,
   .regular ⟨.polynomial 86,[26, 689, 686],⟨areaIndex (4,5,9),true,(87031/250000)⟩⟩, .regular ⟨.polynomial 39,[18],⟨areaIndex (0,1,3),false,(31533/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(31533/125000)⟩, ⟨areaIndex (4,5,9),true,(87031/250000)⟩, ⟨areaIndex (3,8,9),true,(16377/40000)⟩,
   ⟨areaIndex (3,5,9),true,(72693/125000)⟩, ⟨areaIndex (3,4,9),true,(69909/200000)⟩, ⟨areaIndex (2,5,7),true,(307041/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(759689/1000000)⟩, ⟨areaIndex (1,4,9),true,(785479/1000000)⟩, ⟨areaIndex (1,3,9),true,(352219/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(192833/500000)⟩, ⟨areaIndex (1,3,7),false,(210491/1000000)⟩, ⟨areaIndex (1,3,4),true,(776787/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 123,[11],⟨areaIndex (0,1,4),false,(223213/1000000)⟩⟩, .regular ⟨.polynomial 100,[2],⟨areaIndex (3,4,9),false,(532013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[686, 43, 45, 17, 686],⟨areaIndex (0,4,8),false,(188449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[687, 44, 46, 18, 21, 1],⟨areaIndex (3,8,9),false,(63571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[72, 699, 29, 724, 687, 16],⟨areaIndex (0,5,7),false,(125677/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[73, 700, 30, 725, 34, 634, 74],⟨areaIndex (2,5,7),false,(48371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[1, 695, 31, 40, 35, 0],⟨areaIndex (2,5,8),false,(148963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[2, 696, 32, 41, 71, 12],⟨areaIndex (2,7,8),true,(12133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,5, false⟩,[75, 703, 30, 40, 58, 637, 1],⟨areaIndex (2,5,7),false,(193311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 698, 1, 711, 38, 36],⟨areaIndex (0,5,8),true,(189607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,4, true⟩,[6, 696, 55, 705, 29, 53, 23],⟨areaIndex (0,4,7),true,(91733/250000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(91733/250000)⟩, ⟨areaIndex (0,5,8),true,(189607/1000000)⟩, ⟨areaIndex (2,5,7),false,(193311/500000)⟩,
   ⟨areaIndex (2,7,8),true,(12133/100000)⟩, ⟨areaIndex (2,5,8),false,(148963/1000000)⟩, ⟨areaIndex (2,5,7),false,(48371/125000)⟩,
   ⟨areaIndex (0,5,7),false,(125677/250000)⟩, ⟨areaIndex (3,8,9),false,(63571/125000)⟩, ⟨areaIndex (0,4,8),false,(188449/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(532013/1000000)⟩, ⟨areaIndex (0,1,4),false,(223213/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(31533/125000)⟩, ⟨areaIndex (0,1,4),false,(223213/1000000)⟩, ⟨areaIndex (0,3,4),true,(93467/125000)⟩,
   ⟨areaIndex (0,3,5),true,(766811/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(155487/500000)⟩,
   ⟨areaIndex (0,3,9),true,(416867/1000000)⟩, ⟨areaIndex (0,4,7),true,(91733/250000)⟩, ⟨areaIndex (0,4,8),false,(188449/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(402217/500000)⟩, ⟨areaIndex (0,5,7),true,(102173/250000)⟩, ⟨areaIndex (0,5,8),true,(189607/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(337193/1000000)⟩, ⟨areaIndex (1,2,4),true,(2649/6250)⟩, ⟨areaIndex (1,3,8),true,(192833/500000)⟩,
   ⟨areaIndex (1,3,9),true,(352219/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(785479/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(759689/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(36913/125000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(307041/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(213141/1000000)⟩, ⟨areaIndex (3,4,7),true,(56571/200000)⟩, ⟨areaIndex (3,4,8),true,(309207/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(69909/200000)⟩, ⟨areaIndex (3,5,9),true,(72693/125000)⟩, ⟨areaIndex (3,7,9),true,(8937/40000)⟩,
   ⟨areaIndex (3,8,9),true,(16377/40000)⟩, ⟨areaIndex (4,5,9),true,(87031/250000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpmStage1
