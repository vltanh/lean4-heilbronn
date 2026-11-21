module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26923/200000),(73091/250000)), ((31387/250000),(288861/1000000)), ((53297/125000),(99809/125000)), ((425409/1000000),(855107/1000000)), ((31387/250000),(288861/1000000)), ((503863/1000000),(855107/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((469383/1000000),(907/1000)), ((180197/500000),(780479/1000000)), ((257953/1000000),(625163/1000000)), ((500989/1000000),(869009/1000000)), ((71/100),(1)), ((69101/500000),(1602/3125))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(601762202121/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(33445899053/50000000000)⟩, ⟨areaIndex (3,4,5),false,(259399650447/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(142156341/195312500)⟩, ⟨areaIndex (2,3,9),false,(10280847843/25000000000)⟩, ⟨areaIndex (2,3,8),false,(642504104877/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(207716032149/250000000000)⟩, ⟨areaIndex (1,4,9),false,(218613/250000)⟩, ⟨areaIndex (1,3,4),false,(218613/250000)⟩,
   ⟨areaIndex (0,4,9),false,(216233664831/250000000000)⟩, ⟨areaIndex (0,4,5),false,(52030509903/250000000000)⟩, ⟨areaIndex (0,3,5),false,(180123/250000)⟩,
   ⟨areaIndex (0,3,4),false,(103609549361/125000000000)⟩, ⟨areaIndex (0,1,4),false,(288861/1000000)⟩, ⟨areaIndex (0,1,3),false,(454918505723/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(252117527879/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(421139/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(31387/250000)⟩, ⟨areaIndex (1,3,5),true,(240600349553/500000000000)⟩, ⟨areaIndex (1,3,4),true,(711139/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(99274035117/1000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(109698103591/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(21151545163/62500000000)⟩,
   ⟨areaIndex (0,2,3),true,(16162661409/62500000000)⟩, ⟨areaIndex (0,1,9),true,(24006747669/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(31387/250000)⟩, ⟨areaIndex (0,1,3),true,(21390450639/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (601762202121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (33445899053/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (259399650447/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (142156341/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (10280847843/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (642504104877/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (207716032149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (218613/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (218613/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (216233664831/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (52030509903/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (180123/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (103609549361/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (288861/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (454918505723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (252117527879/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (421139/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (31387/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (240600349553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (711139/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (99274035117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (109698103591/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (21151545163/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (16162661409/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24006747669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (31387/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (21390450639/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 1 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,4,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 3 2 4 5 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 1 2 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 0 2 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 2 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 1 2 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,3,4)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,3,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (1,4,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (4,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,3,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation67 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 3 1 4 5 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 4 0 3 8 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((1),[(2,4,5),(1,2,4)]), ((-1023/1000),[(2,4,5)]), ((1023/1000),[(1,4,5)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms73 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation74 : Relation := .fan (0,4,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (0,4,9) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,3,8) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (2,3,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 4 7 1 2 3 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 8 0 2 3 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,4,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,3,4,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,4,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (3,7,8,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,3,4) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨0,1,2,4,7⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 45, 28],⟨areaIndex (0,4,7),false,(642877/1000000)⟩⟩, .regular ⟨.polynomial 1,[46, 42, 26],⟨areaIndex (0,3,5),true,(142637/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 32, 19],⟨areaIndex (2,8,9),false,(541841/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 46, 53, 50, 16],⟨areaIndex (0,2,5),true,(69449/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 42, 55, 44, 18],⟨areaIndex (1,2,4),true,(34209/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 37, 44, 38, 8],⟨areaIndex (1,2,3),true,(110531/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 34, 51, 44, 18],⟨areaIndex (1,3,7),true,(98989/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 35, 52, 40, 19],⟨areaIndex (2,3,7),true,(53441/500000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 34, 54, 40, 14],⟨areaIndex (0,3,9),true,(82259/500000)⟩⟩, .regular ⟨.polynomial 9,[42, 33, 1, 36, 14],⟨areaIndex (3,4,7),true,(28981/250000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 37, 56, 40, 16],⟨areaIndex (0,4,8),true,(115561/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 32, 54, 42, 10],⟨areaIndex (2,4,5),true,(5851/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5851/31250)⟩, ⟨areaIndex (0,4,8),true,(115561/1000000)⟩, ⟨areaIndex (3,4,7),true,(28981/250000)⟩,
   ⟨areaIndex (0,3,9),true,(82259/500000)⟩, ⟨areaIndex (2,3,7),true,(53441/500000)⟩, ⟨areaIndex (1,3,7),true,(98989/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(110531/1000000)⟩, ⟨areaIndex (1,2,4),true,(34209/200000)⟩, ⟨areaIndex (0,2,5),true,(69449/500000)⟩,
   ⟨areaIndex (2,8,9),false,(541841/1000000)⟩, ⟨areaIndex (0,3,5),true,(142637/500000)⟩, ⟨areaIndex (0,4,7),false,(642877/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 31, 1, 2, 11],⟨areaIndex (3,4,8),true,(121233/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 0, 51, 43, 19],⟨areaIndex (1,4,8),true,(26139/250000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 31, 44, 40, 17],⟨areaIndex (3,4,8),true,(4973/40000)⟩⟩, .regular ⟨.polynomial 15,[3, 59, 35, 63, 45, 13, 27],⟨areaIndex (2,5,8),true,(24809/200000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 7, 33, 64, 45, 60, 28],⟨areaIndex (2,8,9),true,(28277/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 10, 38, 11, 48, 54, 25],⟨areaIndex (2,5,7),true,(209991/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 49, 43, 65, 63, 6, 24],⟨areaIndex (0,5,7),true,(154631/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 36, 43, 61, 63, 37, 20],⟨areaIndex (0,7,8),true,(28181/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 37, 36, 49, 4, 38, 20],⟨areaIndex (2,7,8),true,(47371/500000)⟩⟩, .regular ⟨.polynomial 21,[57, 36, 55, 40, 56, 37, 21],⟨areaIndex (1,7,8),true,(30863/250000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 11, 7],⟨areaIndex (0,3,8),false,(588991/1000000)⟩⟩, .regular ⟨.polynomial 23,[68, 4, 48],⟨areaIndex (0,3,5),true,(340631/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(340631/1000000)⟩, ⟨areaIndex (0,3,8),false,(588991/1000000)⟩, ⟨areaIndex (1,7,8),true,(30863/250000)⟩,
   ⟨areaIndex (2,7,8),true,(47371/500000)⟩, ⟨areaIndex (0,7,8),true,(28181/250000)⟩, ⟨areaIndex (0,5,7),true,(154631/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(209991/1000000)⟩, ⟨areaIndex (2,8,9),true,(28277/200000)⟩, ⟨areaIndex (2,5,8),true,(24809/200000)⟩,
   ⟨areaIndex (3,4,8),true,(4973/40000)⟩, ⟨areaIndex (1,4,8),true,(26139/250000)⟩, ⟨areaIndex (3,4,8),true,(121233/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 4, 48],⟨areaIndex (0,3,8),true,(74681/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 5, 44],⟨areaIndex (0,4,7),true,(64257/200000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 4, 50],⟨areaIndex (1,3,8),true,(315441/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 6, 51],⟨areaIndex (2,3,8),true,(9207/31250)⟩⟩,
   .regular ⟨.polynomial 28,[58, 7, 47],⟨areaIndex (2,4,7),true,(140371/500000)⟩⟩, .regular ⟨.polynomial 29,[59, 12, 46],⟨areaIndex (2,4,9),true,(65477/200000)⟩⟩,
   .regular ⟨.polynomial 30,[63],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,3,4),false,(25399/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[44, 22, 6, 77, 84, 70],⟨areaIndex (1,3,7),true,(51861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[45, 23, 7, 78, 81, 66],⟨areaIndex (2,3,7),true,(57017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[46, 19, 23, 9, 48, 47],⟨areaIndex (0,1,8),false,(163419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[46, 60, 16, 80, 47, 78],⟨areaIndex (0,4,7),false,(150723/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(150723/250000)⟩, ⟨areaIndex (0,1,8),false,(163419/500000)⟩, ⟨areaIndex (2,3,7),true,(57017/500000)⟩,
   ⟨areaIndex (1,3,7),true,(51861/500000)⟩, ⟨areaIndex (2,3,4),false,(25399/31250)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,4,9),true,(65477/200000)⟩, ⟨areaIndex (2,4,7),true,(140371/500000)⟩, ⟨areaIndex (2,3,8),true,(9207/31250)⟩,
   ⟨areaIndex (1,3,8),true,(315441/1000000)⟩, ⟨areaIndex (0,4,7),true,(64257/200000)⟩, ⟨areaIndex (0,3,8),true,(74681/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[47, 61, 17, 81, 87, 44, 72],⟨areaIndex (1,4,7),false,(77037/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,4, false⟩,[48, 62, 18, 82, 84, 5, 25],⟨areaIndex (2,4,7),false,(66887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[49, 63, 19, 83, 48, 40],⟨areaIndex (4,5,7),false,(102933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[16, 63, 19, 84, 53, 4],⟨areaIndex (0,1,7),false,(72573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[17, 64, 20, 85, 86, 25],⟨areaIndex (3,4,7),true,(129211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[5, 60, 21, 30, 54, 1],⟨areaIndex (0,1,8),false,(58611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[6, 61, 22, 31, 88, 1],⟨areaIndex (3,4,8),true,(6591/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[51, 0, 29, 16, 51],⟨areaIndex (1,3,8),false,(159519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[52, 1, 30, 17, 83, 76, 14],⟨areaIndex (2,8,9),true,(177549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[1, 69, 23, 12, 59, 3],⟨areaIndex (0,1,7),false,(362303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[9, 65, 24, 32, 59, 0],⟨areaIndex (0,1,8),false,(7323/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[15, 6, 18, 13, 43, 23, 90],⟨areaIndex (0,5,7),true,(23229/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(23229/125000)⟩, ⟨areaIndex (0,1,8),false,(7323/25000)⟩, ⟨areaIndex (0,1,7),false,(362303/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(177549/1000000)⟩, ⟨areaIndex (1,3,8),false,(159519/250000)⟩, ⟨areaIndex (3,4,8),true,(6591/50000)⟩,
   ⟨areaIndex (0,1,8),false,(58611/200000)⟩, ⟨areaIndex (3,4,7),true,(129211/1000000)⟩, ⟨areaIndex (0,1,7),false,(72573/200000)⟩,
   ⟨areaIndex (4,5,7),false,(102933/250000)⟩, ⟨areaIndex (2,4,7),false,(66887/125000)⟩, ⟨areaIndex (1,4,7),false,(77037/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[16, 5, 78, 20, 42, 56],⟨areaIndex (1,3,8),false,(614643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[17, 6, 79, 21, 17],⟨areaIndex (2,3,8),false,(146987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[0, 74, 29, 16, 83, 7],⟨areaIndex (3,4,7),true,(135341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[13, 70, 30, 81, 84, 0],⟨areaIndex (3,4,8),true,(144139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[13, 68, 71, 72, 26, 4],⟨areaIndex (0,7,8),true,(22909/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[14, 69, 72, 73, 89, 16],⟨areaIndex (1,4,8),false,(309527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[15, 70, 73, 74, 25, 36],⟨areaIndex (2,7,8),true,(27711/250000)⟩⟩, .regular ⟨.polynomial 0,[67, 100, 4],⟨areaIndex (0,4,7),false,(75067/125000)⟩⟩,
   .regular ⟨.polynomial 1,[101, 8, 81],⟨areaIndex (0,3,5),true,(46479/125000)⟩⟩, .regular ⟨.polynomial 31,[102, 4, 81],⟨areaIndex (0,3,8),true,(60109/200000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 88, 6],⟨areaIndex (2,3,8),false,(575629/1000000)⟩⟩, .regular ⟨.polynomial 33,[89, 4, 78],⟨areaIndex (2,4,7),true,(74211/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(74211/250000)⟩, ⟨areaIndex (2,3,8),false,(575629/1000000)⟩, ⟨areaIndex (0,3,8),true,(60109/200000)⟩,
   ⟨areaIndex (0,3,5),true,(46479/125000)⟩, ⟨areaIndex (0,4,7),false,(75067/125000)⟩, ⟨areaIndex (2,7,8),true,(27711/250000)⟩,
   ⟨areaIndex (1,4,8),false,(309527/1000000)⟩, ⟨areaIndex (0,7,8),true,(22909/200000)⟩, ⟨areaIndex (3,4,8),true,(144139/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(135341/1000000)⟩, ⟨areaIndex (2,3,8),false,(146987/250000)⟩, ⟨areaIndex (1,3,8),false,(614643/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[90, 15, 77],⟨areaIndex (2,4,9),true,(363549/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 84, 79],⟨areaIndex (3,4,9),true,(321341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 100, 113, 56, 76],⟨areaIndex (1,2,4),true,(175883/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 100, 113, 57, 77],⟨areaIndex (1,2,5),true,(120969/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 96, 103, 97, 67],⟨areaIndex (1,2,3),true,(111149/1000000)⟩⟩, .regular ⟨.polynomial 7,[113, 14, 110, 98, 77],⟨areaIndex (2,3,7),true,(30023/250000)⟩⟩,
   .regular ⟨.polynomial 8,[114, 4, 112, 98, 34],⟨areaIndex (0,3,9),true,(45413/250000)⟩⟩, .regular ⟨.polynomial 9,[100, 91, 1, 15, 8],⟨areaIndex (3,4,7),true,(28439/200000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 16, 114, 98, 36],⟨areaIndex (0,4,8),true,(139427/1000000)⟩⟩, .regular ⟨.polynomial 11,[116, 90, 112, 9, 13],⟨areaIndex (2,4,5),true,(50799/250000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 39, 113, 10, 91],⟨areaIndex (0,2,4),false,(111941/200000)⟩⟩, .regular ⟨.polynomial 13,[8, 19, 109, 101, 39],⟨areaIndex (1,4,8),true,(56281/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(56281/500000)⟩, ⟨areaIndex (0,2,4),false,(111941/200000)⟩, ⟨areaIndex (2,4,5),true,(50799/250000)⟩,
   ⟨areaIndex (0,4,8),true,(139427/1000000)⟩, ⟨areaIndex (3,4,7),true,(28439/200000)⟩, ⟨areaIndex (0,3,9),true,(45413/250000)⟩,
   ⟨areaIndex (2,3,7),true,(30023/250000)⟩, ⟨areaIndex (1,2,3),true,(111149/1000000)⟩, ⟨areaIndex (1,2,5),true,(120969/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(175883/1000000)⟩, ⟨areaIndex (3,4,9),true,(321341/1000000)⟩, ⟨areaIndex (2,4,9),true,(363549/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 36,[35, 41, 108, 12, 93],⟨areaIndex (1,2,4),false,(13559/25000)⟩⟩, .regular ⟨.polynomial 37,[106, 92, 103, 5, 35],⟨areaIndex (3,4,8),true,(145331/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 119, 95, 122, 14, 17, 86],⟨areaIndex (2,5,7),true,(243007/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 17, 95, 123, 105, 18, 87],⟨areaIndex (2,5,8),true,(36103/250000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 9, 93, 124, 15, 18, 88],⟨areaIndex (2,8,9),true,(181217/1000000)⟩⟩, .regular ⟨.polynomial 18,[20, 17, 102, 124, 122, 7, 45],⟨areaIndex (0,5,7),true,(197777/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[131, 95, 117, 9, 127, 108, 24],⟨areaIndex (0,2,9),true,(49343/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 96, 95, 18, 3, 97, 79],⟨areaIndex (2,7,8),true,(116059/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[127, 96, 123, 0, 76, 99, 49],⟨areaIndex (0,7,8),true,(180341/1000000)⟩⟩, .regular ⟨.polynomial 41,[128, 96, 20, 0, 2, 100, 90],⟨areaIndex (2,7,8),true,(307/2500)⟩⟩,
   .regular ⟨.polynomial 42,[19, 98, 118, 0, 18, 101, 51],⟨areaIndex (1,7,8),true,(140603/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 129, 51],⟨areaIndex (0,2,3),false,(678473/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(678473/1000000)⟩, ⟨areaIndex (1,7,8),true,(140603/1000000)⟩, ⟨areaIndex (2,7,8),true,(307/2500)⟩,
   ⟨areaIndex (0,7,8),true,(180341/1000000)⟩, ⟨areaIndex (2,7,8),true,(116059/1000000)⟩, ⟨areaIndex (0,2,9),true,(49343/500000)⟩,
   ⟨areaIndex (0,5,7),true,(197777/1000000)⟩, ⟨areaIndex (2,8,9),true,(181217/1000000)⟩, ⟨areaIndex (2,5,8),true,(36103/250000)⟩,
   ⟨areaIndex (2,5,7),true,(243007/1000000)⟩, ⟨areaIndex (3,4,8),true,(145331/1000000)⟩, ⟨areaIndex (1,2,4),false,(13559/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 44,[96, 129, 16],⟨areaIndex (0,4,7),false,(296841/500000)⟩⟩, .regular ⟨.polynomial 22,[97, 16, 11],⟨areaIndex (0,3,8),false,(544119/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[131, 8, 111],⟨areaIndex (0,3,5),true,(383777/1000000)⟩⟩, .regular ⟨.polynomial 24,[132, 6, 111],⟨areaIndex (0,3,8),true,(366341/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 7, 107],⟨areaIndex (0,4,7),true,(12899/31250)⟩⟩, .regular ⟨.polynomial 28,[119, 7, 108],⟨areaIndex (2,4,7),true,(193/625)⟩⟩,
   .regular ⟨.polynomial 29,[120, 13, 107],⟨areaIndex (2,4,9),true,(367217/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [28, 60] ⟨areaIndex (1,2,5),true,(15409/125000)⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,3,4),false,(199201/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[105, 25, 4, 138, 145, 131],⟨areaIndex (1,3,7),true,(54573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[106, 26, 5, 139, 145, 102],⟨areaIndex (1,4,7),false,(604787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[107, 27, 6, 140, 143, 128],⟨areaIndex (2,3,7),true,(12223/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(12223/100000)⟩, ⟨areaIndex (1,4,7),false,(604787/1000000)⟩, ⟨areaIndex (1,3,7),true,(54573/500000)⟩,
   ⟨areaIndex (2,3,4),false,(199201/250000)⟩, ⟨areaIndex (1,2,5),true,(15409/125000)⟩, ⟨areaIndex (2,4,9),true,(367217/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(193/625)⟩, ⟨areaIndex (0,4,7),true,(12899/31250)⟩, ⟨areaIndex (0,3,8),true,(366341/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(383777/1000000)⟩, ⟨areaIndex (0,3,8),false,(544119/1000000)⟩, ⟨areaIndex (0,4,7),false,(296841/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[108, 22, 27, 8, 12, 25],⟨areaIndex (0,2,8),false,(507021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[109, 23, 28, 9, 145, 130],⟨areaIndex (2,3,8),true,(352071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[110, 24, 29, 10, 145, 5],⟨areaIndex (2,4,8),false,(245593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[111, 25, 30, 11, 20, 131, 8],⟨areaIndex (2,8,9),true,(215193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[14, 124, 19, 145, 114, 53],⟨areaIndex (0,1,7),false,(87369/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[15, 125, 20, 146, 17, 4],⟨areaIndex (0,2,7),false,(266603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[16, 126, 21, 147, 149, 9, 3],⟨areaIndex (2,4,7),false,(508561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[17, 127, 22, 148, 149, 29],⟨areaIndex (3,4,7),true,(143457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[19, 123, 23, 35, 117, 3],⟨areaIndex (0,1,8),false,(138159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[20, 124, 24, 36, 34, 3],⟨areaIndex (0,2,8),false,(93161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[21, 125, 25, 37, 153, 3],⟨areaIndex (2,4,8),false,(110699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[58, 131, 24, 13, 160, 23, 1],⟨areaIndex (0,2,7),false,(523979/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(523979/1000000)⟩, ⟨areaIndex (2,4,8),false,(110699/500000)⟩, ⟨areaIndex (0,2,8),false,(93161/200000)⟩,
   ⟨areaIndex (0,1,8),false,(138159/500000)⟩, ⟨areaIndex (3,4,7),true,(143457/1000000)⟩, ⟨areaIndex (2,4,7),false,(508561/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(266603/500000)⟩, ⟨areaIndex (0,1,7),false,(87369/250000)⟩, ⟨areaIndex (2,8,9),true,(215193/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(245593/1000000)⟩, ⟨areaIndex (2,3,8),true,(352071/1000000)⟩, ⟨areaIndex (0,2,8),false,(507021/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[13, 127, 25, 36, 161, 37, 0],⟨areaIndex (0,2,8),false,(28293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[16, 5, 19, 13, 105, 22, 152],⟨areaIndex (0,5,7),true,(213953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 6, 20, 14, 79, 112],⟨areaIndex (4,5,7),false,(400903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[18, 37, 141, 13, 158, 157],⟨areaIndex (0,4,8),true,(142727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[19, 38, 142, 14, 47, 120],⟨areaIndex (1,3,8),false,(37039/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[20, 39, 143, 15, 20],⟨areaIndex (2,3,8),false,(558473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 138, 32, 18, 30, 5],⟨areaIndex (0,2,7),false,(258037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[1, 139, 33, 19, 119, 112],⟨areaIndex (2,7,9),false,(422893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[2, 140, 34, 20, 149, 42],⟨areaIndex (3,4,7),true,(9211/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[14, 136, 35, 147, 46, 2],⟨areaIndex (0,2,8),false,(224687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[15, 137, 36, 148, 121, 2],⟨areaIndex (2,8,9),false,(16843/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[16, 138, 37, 149, 152, 2],⟨areaIndex (3,4,8),true,(153861/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(153861/1000000)⟩, ⟨areaIndex (2,8,9),false,(16843/31250)⟩, ⟨areaIndex (0,2,8),false,(224687/500000)⟩,
   ⟨areaIndex (3,4,7),true,(9211/62500)⟩, ⟨areaIndex (2,7,9),false,(422893/1000000)⟩, ⟨areaIndex (0,2,7),false,(258037/500000)⟩,
   ⟨areaIndex (2,3,8),false,(558473/1000000)⟩, ⟨areaIndex (1,3,8),false,(37039/62500)⟩, ⟨areaIndex (0,4,8),true,(142727/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(400903/1000000)⟩, ⟨areaIndex (0,5,7),true,(213953/1000000)⟩, ⟨areaIndex (0,2,8),false,(28293/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 136, 139, 140, 30, 45],⟨areaIndex (2,7,8),true,(64003/500000)⟩⟩, .regular ⟨.polynomial 0,[133, 166, 4],⟨areaIndex (0,4,7),false,(588501/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[134, 34, 10],⟨areaIndex (3,4,8),false,(319809/1000000)⟩⟩, .regular ⟨.polynomial 1,[168, 13, 148],⟨areaIndex (0,3,5),true,(399953/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 154, 4],⟨areaIndex (2,3,8),false,(549943/1000000)⟩⟩, .regular ⟨.polynomial 33,[155, 4, 144],⟨areaIndex (2,4,7),true,(157003/500000)⟩⟩,
   .regular ⟨.polynomial 2,[156, 26, 143],⟨areaIndex (2,4,9),true,(401193/1000000)⟩⟩, .regular ⟨.polynomial 47,[180, 173, 178, 175, 56],⟨areaIndex (0,1,3),true,(173321/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[181, 166, 179, 63, 142],⟨areaIndex (1,2,4),true,(88027/500000)⟩⟩, .regular ⟨.polynomial 48,[182, 2, 176, 168, 56],⟨areaIndex (0,2,9),true,(15853/125000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 162, 169, 163, 133],⟨areaIndex (1,2,3),true,(111171/1000000)⟩⟩, .regular ⟨.polynomial 7,[179, 14, 176, 164, 143],⟨areaIndex (2,3,7),true,(61923/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(61923/500000)⟩, ⟨areaIndex (1,2,3),true,(111171/1000000)⟩, ⟨areaIndex (0,2,9),true,(15853/125000)⟩,
   ⟨areaIndex (1,2,4),true,(88027/500000)⟩, ⟨areaIndex (0,1,3),true,(173321/1000000)⟩, ⟨areaIndex (2,4,9),true,(401193/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(157003/500000)⟩, ⟨areaIndex (2,3,8),false,(549943/1000000)⟩, ⟨areaIndex (0,3,5),true,(399953/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(319809/1000000)⟩, ⟨areaIndex (0,4,7),false,(588501/1000000)⟩, ⟨areaIndex (2,7,8),true,(64003/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[180, 12, 44, 165, 144],⟨areaIndex (2,3,8),true,(88683/250000)⟩⟩, .regular ⟨.polynomial 50,[181, 155, 45, 165, 8],⟨areaIndex (0,3,9),true,(96573/500000)⟩⟩,
   .regular ⟨.polynomial 9,[167, 158, 2, 14, 9],⟨areaIndex (3,4,7),true,(15201/100000)⟩⟩, .regular ⟨.polynomial 10,[182, 15, 181, 165, 42],⟨areaIndex (0,4,8),true,(2927/20000)⟩⟩,
   .regular ⟨.polynomial 11,[183, 157, 179, 10, 14],⟨areaIndex (2,4,5),true,(13129/62500)⟩⟩, .regular ⟨.polynomial 11,[15, 106, 180, 11, 158],⟨areaIndex (0,2,4),false,(108157/200000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 18, 176, 168, 45],⟨areaIndex (1,4,8),true,(116997/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 108, 175, 13, 160],⟨areaIndex (1,2,4),false,(104403/200000)⟩⟩,
   .regular ⟨.polynomial 37,[173, 159, 170, 5, 37],⟨areaIndex (3,4,8),true,(38677/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 160, 171, 165, 18],⟨areaIndex (2,7,8),true,(130199/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 187, 163, 190, 16, 18, 154],⟨areaIndex (2,5,7),true,(26213/100000)⟩⟩, .regular ⟨.polynomial 16,[173, 9, 160, 191, 16, 55, 155],⟨areaIndex (2,8,9),true,(114001/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(114001/500000)⟩, ⟨areaIndex (2,5,7),true,(26213/100000)⟩, ⟨areaIndex (2,7,8),true,(130199/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(38677/250000)⟩, ⟨areaIndex (1,2,4),false,(104403/200000)⟩, ⟨areaIndex (1,4,8),true,(116997/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(108157/200000)⟩, ⟨areaIndex (2,4,5),true,(13129/62500)⟩, ⟨areaIndex (0,4,8),true,(2927/20000)⟩,
   ⟨areaIndex (3,4,7),true,(15201/100000)⟩, ⟨areaIndex (0,3,9),true,(96573/500000)⟩, ⟨areaIndex (2,3,8),true,(88683/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[20, 18, 169, 191, 189, 7, 51],⟨areaIndex (0,5,7),true,(221631/1000000)⟩⟩, .regular ⟨.polynomial 40,[192, 161, 188, 3, 141, 164, 114],⟨areaIndex (0,7,8),true,(92319/500000)⟩⟩,
   .regular ⟨.polynomial 41,[193, 161, 19, 0, 16, 165, 155],⟨areaIndex (2,7,8),true,(135667/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 163, 183, 0, 55, 166, 116],⟨areaIndex (1,7,8),true,(73317/500000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 60, 23],⟨areaIndex (0,2,3),false,(39561/62500)⟩⟩, .regular ⟨.polynomial 44,[161, 194, 14],⟨areaIndex (0,4,7),false,(583867/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[162, 14, 9],⟨areaIndex (0,3,8),false,(527819/1000000)⟩⟩, .regular ⟨.polynomial 23,[196, 6, 176],⟨areaIndex (0,3,5),true,(407631/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 6, 176],⟨areaIndex (0,3,7),false,(250181/1000000)⟩⟩, .regular ⟨.polynomial 24,[198, 7, 177],⟨areaIndex (0,3,8),true,(185319/500000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 8, 173],⟨areaIndex (0,4,7),true,(105997/250000)⟩⟩, .regular ⟨.polynomial 28,[185, 8, 174],⟨areaIndex (2,4,7),true,(321667/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(321667/1000000)⟩, ⟨areaIndex (0,4,7),true,(105997/250000)⟩, ⟨areaIndex (0,3,8),true,(185319/500000)⟩,
   ⟨areaIndex (0,3,7),false,(250181/1000000)⟩, ⟨areaIndex (0,3,5),true,(407631/1000000)⟩, ⟨areaIndex (0,3,8),false,(527819/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(583867/1000000)⟩, ⟨areaIndex (0,2,3),false,(39561/62500)⟩, ⟨areaIndex (1,7,8),true,(73317/500000)⟩,
   ⟨areaIndex (2,7,8),true,(135667/1000000)⟩, ⟨areaIndex (0,7,8),true,(92319/500000)⟩, ⟨areaIndex (0,5,7),true,(221631/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[186, 12, 173],⟨areaIndex (2,4,9),true,(207001/500000)⟩⟩, .support 45 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [28, 126] ⟨areaIndex (1,2,5),true,(1928/15625)⟩,
   .regular ⟨.polynomial 30,[21],⟨areaIndex (2,3,4),false,(49371/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[171, 24, 4, 204, 31, 197],⟨areaIndex (1,3,7),true,(4463/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[172, 25, 5, 205, 211, 168],⟨areaIndex (1,4,7),false,(296473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[173, 26, 6, 206, 209, 194],⟨areaIndex (2,3,7),true,(31323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[174, 21, 26, 8, 210, 195],⟨areaIndex (2,3,8),true,(179297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[175, 22, 27, 9, 33, 195, 6],⟨areaIndex (2,8,9),true,(242851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[13, 188, 18, 209, 178, 59],⟨areaIndex (0,1,7),false,(68659/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[14, 189, 19, 210, 16, 47],⟨areaIndex (0,2,7),false,(244549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[15, 190, 20, 211, 213, 7, 59],⟨areaIndex (2,4,7),false,(122737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[17, 186, 21, 31, 180, 2],⟨areaIndex (0,1,8),false,(271401/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(271401/1000000)⟩, ⟨areaIndex (2,4,7),false,(122737/250000)⟩, ⟨areaIndex (0,2,7),false,(244549/500000)⟩,
   ⟨areaIndex (0,1,7),false,(68659/200000)⟩, ⟨areaIndex (2,8,9),true,(242851/1000000)⟩, ⟨areaIndex (2,3,8),true,(179297/500000)⟩,
   ⟨areaIndex (2,3,7),true,(31323/250000)⟩, ⟨areaIndex (1,4,7),false,(296473/500000)⟩, ⟨areaIndex (1,3,7),true,(4463/40000)⟩,
   ⟨areaIndex (2,3,4),false,(49371/62500)⟩, ⟨areaIndex (1,2,5),true,(1928/15625)⟩, ⟨areaIndex (2,4,9),true,(207001/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[18, 187, 22, 32, 30, 2],⟨areaIndex (0,2,8),false,(110423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[19, 188, 23, 33, 216, 2],⟨areaIndex (2,4,8),false,(20359/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[57, 194, 22, 10, 223, 21, 1],⟨areaIndex (0,2,7),false,(120759/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[10, 190, 23, 32, 224, 33, 0],⟨areaIndex (0,2,8),false,(85997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[13, 37, 16, 10, 168, 20, 215],⟨areaIndex (0,5,7),true,(3593/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 38, 17, 11, 142, 175],⟨areaIndex (4,5,7),false,(395563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 33, 204, 11, 43, 182],⟨areaIndex (1,3,8),false,(578469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 34, 205, 12, 16],⟨areaIndex (2,3,8),false,(135557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 200, 29, 14, 27, 4],⟨areaIndex (0,2,7),false,(477507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[1, 201, 30, 15, 181, 58],⟨areaIndex (2,7,9),false,(414573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[2, 202, 31, 16, 211, 37],⟨areaIndex (3,4,7),true,(154779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[12, 198, 32, 209, 41, 2],⟨areaIndex (0,2,8),false,(213179/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(213179/500000)⟩, ⟨areaIndex (3,4,7),true,(154779/1000000)⟩, ⟨areaIndex (2,7,9),false,(414573/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(477507/1000000)⟩, ⟨areaIndex (2,3,8),false,(135557/250000)⟩, ⟨areaIndex (1,3,8),false,(578469/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(395563/1000000)⟩, ⟨areaIndex (0,5,7),true,(3593/15625)⟩, ⟨areaIndex (0,2,8),false,(85997/200000)⟩,
   ⟨areaIndex (0,2,7),false,(120759/250000)⟩, ⟨areaIndex (2,4,8),false,(20359/100000)⟩, ⟨areaIndex (0,2,8),false,(110423/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[13, 199, 33, 210, 228, 192, 27],⟨areaIndex (0,3,8),false,(256627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[14, 200, 34, 211, 184, 3],⟨areaIndex (2,8,9),false,(8291/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[15, 201, 35, 212, 215, 3],⟨areaIndex (3,4,8),true,(160783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 199, 202, 203, 27, 40],⟨areaIndex (2,7,8),true,(27451/200000)⟩⟩,
   .regular ⟨.polynomial 0,[196, 229, 5],⟨areaIndex (0,4,7),false,(290549/500000)⟩⟩, .regular ⟨.polynomial 1,[230, 12, 210],⟨areaIndex (0,3,5),true,(25997/62500)⟩⟩,
   .regular ⟨.polynomial 32,[27, 216, 3],⟨areaIndex (2,3,8),false,(536153/1000000)⟩⟩, .regular ⟨.polynomial 33,[217, 3, 206],⟨areaIndex (2,4,7),true,(64651/200000)⟩⟩,
   .regular ⟨.polynomial 2,[218, 24, 205],⟨areaIndex (2,4,9),true,(428851/1000000)⟩⟩, .regular ⟨.polynomial 47,[242, 235, 240, 237, 51],⟨areaIndex (0,1,3),true,(35877/200000)⟩⟩,
   .regular ⟨.polynomial 4,[243, 228, 241, 59, 204],⟨areaIndex (1,2,4),true,(8803/50000)⟩⟩, .regular ⟨.polynomial 48,[244, 2, 238, 230, 51],⟨areaIndex (0,2,9),true,(68347/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(68347/500000)⟩, ⟨areaIndex (1,2,4),true,(8803/50000)⟩, ⟨areaIndex (0,1,3),true,(35877/200000)⟩,
   ⟨areaIndex (2,4,9),true,(428851/1000000)⟩, ⟨areaIndex (2,4,7),true,(64651/200000)⟩, ⟨areaIndex (2,3,8),false,(536153/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(25997/62500)⟩, ⟨areaIndex (0,4,7),false,(290549/500000)⟩, ⟨areaIndex (2,7,8),true,(27451/200000)⟩,
   ⟨areaIndex (3,4,8),true,(160783/1000000)⟩, ⟨areaIndex (2,8,9),false,(8291/15625)⟩, ⟨areaIndex (0,3,8),false,(256627/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 5,[1, 224, 231, 225, 195],⟨areaIndex (1,2,3),true,(27793/250000)⟩⟩, .regular ⟨.polynomial 7,[241, 14, 238, 226, 205],⟨areaIndex (2,3,7),true,(31539/250000)⟩⟩,
   .regular ⟨.polynomial 50,[242, 216, 40, 226, 7],⟨areaIndex (0,3,9),true,(9943/50000)⟩⟩, .regular ⟨.polynomial 9,[228, 219, 1, 12, 8],⟨areaIndex (3,4,7),true,(158211/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[243, 13, 242, 226, 37],⟨areaIndex (0,4,8),true,(37647/250000)⟩⟩, .regular ⟨.polynomial 11,[244, 218, 240, 9, 12],⟨areaIndex (2,4,5),true,(10711/50000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 167, 241, 10, 219],⟨areaIndex (0,2,4),false,(264791/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 16, 237, 229, 40],⟨areaIndex (1,4,8),true,(59779/500000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 169, 236, 12, 221],⟨areaIndex (1,2,4),false,(252433/500000)⟩⟩, .regular ⟨.polynomial 37,[234, 220, 231, 5, 34],⟨areaIndex (3,4,8),true,(161433/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 221, 232, 223, 35],⟨areaIndex (4,5,8),true,(9343/100000)⟩⟩, .regular ⟨.polynomial 54,[15, 219, 60, 222, 29],⟨areaIndex (2,7,8),true,(34407/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(34407/250000)⟩, ⟨areaIndex (4,5,8),true,(9343/100000)⟩, ⟨areaIndex (3,4,8),true,(161433/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(252433/500000)⟩, ⟨areaIndex (1,4,8),true,(59779/500000)⟩, ⟨areaIndex (0,2,4),false,(264791/500000)⟩,
   ⟨areaIndex (2,4,5),true,(10711/50000)⟩, ⟨areaIndex (0,4,8),true,(37647/250000)⟩, ⟨areaIndex (3,4,7),true,(158211/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(9943/50000)⟩, ⟨areaIndex (2,3,7),true,(31539/250000)⟩, ⟨areaIndex (1,2,3),true,(27793/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[6, 249, 225, 252, 16, 18, 216],⟨areaIndex (2,5,7),true,(273299/1000000)⟩⟩, .regular ⟨.polynomial 16,[235, 10, 222, 253, 16, 51, 217],⟨areaIndex (2,8,9),true,(243091/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 18, 231, 253, 251, 8, 47],⟨areaIndex (0,5,7),true,(235277/1000000)⟩⟩, .regular ⟨.polynomial 40,[254, 223, 250, 3, 203, 226, 176],⟨areaIndex (0,7,8),true,(11681/62500)⟩⟩,
   .regular ⟨.polynomial 41,[255, 223, 19, 0, 16, 227, 217],⟨areaIndex (2,7,8),true,(17969/125000)⟩⟩, .regular ⟨.polynomial 42,[18, 225, 245, 0, 51, 228, 178],⟨areaIndex (1,7,8),true,(149989/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 56, 23],⟨areaIndex (0,2,3),false,(591873/1000000)⟩⟩, .regular ⟨.polynomial 44,[223, 256, 15],⟨areaIndex (0,4,7),false,(288833/500000)⟩⟩,
   .regular ⟨.polynomial 23,[257, 5, 237],⟨areaIndex (0,3,5),true,(421277/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 5, 237],⟨areaIndex (0,3,7),false,(116679/500000)⟩⟩,
   .regular ⟨.polynomial 24,[259, 6, 238],⟨areaIndex (0,3,8),true,(11653/31250)⟩⟩, .regular ⟨.polynomial 25,[18, 7, 234],⟨areaIndex (0,4,7),true,(107621/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(107621/250000)⟩, ⟨areaIndex (0,3,8),true,(11653/31250)⟩, ⟨areaIndex (0,3,7),false,(116679/500000)⟩,
   ⟨areaIndex (0,3,5),true,(421277/1000000)⟩, ⟨areaIndex (0,4,7),false,(288833/500000)⟩, ⟨areaIndex (0,2,3),false,(591873/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(149989/1000000)⟩, ⟨areaIndex (2,7,8),true,(17969/125000)⟩, ⟨areaIndex (0,7,8),true,(11681/62500)⟩,
   ⟨areaIndex (0,5,7),true,(235277/1000000)⟩, ⟨areaIndex (2,8,9),true,(243091/1000000)⟩, ⟨areaIndex (2,5,7),true,(273299/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[16, 6, 235],⟨areaIndex (1,4,7),true,(362547/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 12, 242],⟨areaIndex (2,3,5),true,(98491/200000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 9, 242],⟨areaIndex (2,3,8),true,(90727/250000)⟩⟩, .regular ⟨.polynomial 28,[249, 10, 238],⟨areaIndex (2,4,7),true,(41219/125000)⟩⟩,
   .regular ⟨.polynomial 29,[250, 14, 237],⟨areaIndex (2,4,9),true,(429091/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 240, 237],⟨areaIndex (4,5,7),true,(27943/100000)⟩⟩,
   .support 45 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [31, 191] ⟨areaIndex (1,2,5),true,(30849/250000)⟩, .regular ⟨.polynomial 58,[5],⟨areaIndex (3,4,5),false,(101509/200000)⟩⟩,
   .regular ⟨.polynomial 30,[26],⟨areaIndex (2,3,4),false,(39289/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[237, 29, 9, 270, 35, 263],⟨areaIndex (1,3,7),true,(114029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[238, 30, 10, 271, 277, 234],⟨areaIndex (1,4,7),false,(117093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[239, 31, 11, 272, 275, 260],⟨areaIndex (2,3,7),true,(127227/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(127227/1000000)⟩, ⟨areaIndex (1,4,7),false,(117093/200000)⟩, ⟨areaIndex (1,3,7),true,(114029/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(39289/50000)⟩, ⟨areaIndex (3,4,5),false,(101509/200000)⟩, ⟨areaIndex (1,2,5),true,(30849/250000)⟩,
   ⟨areaIndex (4,5,7),true,(27943/100000)⟩, ⟨areaIndex (2,4,9),true,(429091/1000000)⟩, ⟨areaIndex (2,4,7),true,(41219/125000)⟩,
   ⟨areaIndex (2,3,8),true,(90727/250000)⟩, ⟨areaIndex (2,3,5),true,(98491/200000)⟩, ⟨areaIndex (1,4,7),true,(362547/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[240, 26, 31, 13, 36, 260, 7],⟨areaIndex (2,8,9),true,(25271/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[48, 253, 21, 274, 243, 61],⟨areaIndex (0,1,7),false,(84809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[49, 254, 22, 275, 19, 50],⟨areaIndex (0,2,7),false,(454637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[50, 255, 23, 276, 278, 6, 61],⟨areaIndex (2,4,7),false,(476587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[20, 251, 24, 35, 245, 2],⟨areaIndex (0,1,8),false,(67081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[21, 252, 25, 36, 34, 2],⟨areaIndex (0,2,8),false,(424787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[22, 253, 26, 37, 281, 2],⟨areaIndex (2,4,8),false,(191183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[60, 259, 25, 9, 288, 24, 1],⟨areaIndex (0,2,7),false,(448831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[9, 255, 26, 36, 289, 37, 0],⟨areaIndex (0,2,8),false,(103549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[12, 41, 17, 9, 233, 24, 280],⟨areaIndex (0,5,7),true,(120001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 42, 18, 10, 15, 275, 274],⟨areaIndex (1,5,7),true,(34237/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 43, 19, 11, 208, 15],⟨areaIndex (4,5,7),false,(96197/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(96197/250000)⟩, ⟨areaIndex (1,5,7),true,(34237/125000)⟩, ⟨areaIndex (0,5,7),true,(120001/500000)⟩,
   ⟨areaIndex (0,2,8),false,(103549/250000)⟩, ⟨areaIndex (0,2,7),false,(448831/1000000)⟩, ⟨areaIndex (2,4,8),false,(191183/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(424787/1000000)⟩, ⟨areaIndex (0,1,8),false,(67081/250000)⟩, ⟨areaIndex (2,4,7),false,(476587/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(454637/1000000)⟩, ⟨areaIndex (0,1,7),false,(84809/250000)⟩, ⟨areaIndex (2,8,9),true,(25271/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 38, 270, 21, 47, 248],⟨areaIndex (1,3,8),false,(142117/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 39, 271, 22, 50, 279],⟨areaIndex (1,4,8),true,(7521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[17, 40, 272, 23, 17],⟨areaIndex (2,3,8),false,(531347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 267, 34, 15, 32, 6],⟨areaIndex (0,2,7),false,(55717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[1, 268, 35, 16, 248, 62],⟨areaIndex (2,7,9),false,(405451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[2, 269, 36, 17, 278, 43],⟨areaIndex (3,4,7),true,(80061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[14, 265, 37, 276, 47, 2],⟨areaIndex (0,2,8),false,(10247/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[15, 266, 38, 277, 295, 259, 33],⟨areaIndex (0,3,8),false,(500461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[16, 267, 39, 278, 251, 3],⟨areaIndex (2,8,9),false,(261451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[17, 268, 40, 279, 282, 3],⟨areaIndex (3,4,8),true,(166671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[18, 269, 41, 280, 52, 28],⟨areaIndex (4,5,8),true,(96329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[11, 267, 270, 0, 294, 39],⟨areaIndex (0,4,8),false,(55191/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(55191/200000)⟩, ⟨areaIndex (4,5,8),true,(96329/1000000)⟩, ⟨areaIndex (3,4,8),true,(166671/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(261451/500000)⟩, ⟨areaIndex (0,3,8),false,(500461/1000000)⟩, ⟨areaIndex (0,2,8),false,(10247/25000)⟩,
   ⟨areaIndex (3,4,7),true,(80061/500000)⟩, ⟨areaIndex (2,7,9),false,(405451/1000000)⟩, ⟨areaIndex (0,2,7),false,(55717/125000)⟩,
   ⟨areaIndex (2,3,8),false,(531347/1000000)⟩, ⟨areaIndex (1,4,8),true,(7521/62500)⟩, ⟨areaIndex (1,3,8),false,(142117/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[12, 268, 271, 1, 288, 25],⟨areaIndex (1,4,8),false,(136059/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[13, 269, 272, 2, 36, 14],⟨areaIndex (1,7,8),true,(76911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[14, 270, 273, 3, 34, 49],⟨areaIndex (2,7,8),true,(18219/125000)⟩⟩, .regular ⟨.polynomial 0,[267, 300, 9],⟨areaIndex (0,4,7),false,(115151/200000)⟩⟩,
   .regular ⟨.polynomial 1,[301, 18, 281],⟨areaIndex (0,3,5),true,(213001/500000)⟩⟩, .regular ⟨.polynomial 59,[15, 3, 276],⟨areaIndex (1,4,7),true,(183579/500000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 288, 8],⟨areaIndex (2,3,8),false,(526109/1000000)⟩⟩, .regular ⟨.polynomial 33,[289, 4, 278],⟨areaIndex (2,4,7),true,(41469/125000)⟩⟩,
   .regular ⟨.polynomial 2,[290, 31, 277],⟨areaIndex (2,4,9),true,(43871/100000)⟩⟩, .regular ⟨.polynomial 60,[10, 280, 277],⟨areaIndex (4,5,7),true,(282329/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[315, 308, 313, 310, 63],⟨areaIndex (0,1,3),true,(9159/50000)⟩⟩, .regular ⟨.polynomial 61,[316, 6, 313, 311, 277],⟨areaIndex (0,2,5),true,(27991/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(27991/200000)⟩, ⟨areaIndex (0,1,3),true,(9159/50000)⟩, ⟨areaIndex (4,5,7),true,(282329/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(43871/100000)⟩, ⟨areaIndex (2,4,7),true,(41469/125000)⟩, ⟨areaIndex (2,3,8),false,(526109/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(183579/500000)⟩, ⟨areaIndex (0,3,5),true,(213001/500000)⟩, ⟨areaIndex (0,4,7),false,(115151/200000)⟩,
   ⟨areaIndex (2,7,8),true,(18219/125000)⟩, ⟨areaIndex (1,7,8),true,(76911/500000)⟩, ⟨areaIndex (1,4,8),false,(136059/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[317, 3, 311, 303, 63],⟨areaIndex (0,2,9),true,(143153/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 19, 310, 303, 277],⟨areaIndex (1,3,7),true,(14397/125000)⟩⟩,
   .regular ⟨.polynomial 7,[314, 20, 311, 299, 278],⟨areaIndex (2,3,7),true,(127823/1000000)⟩⟩, .regular ⟨.polynomial 9,[300, 291, 0, 17, 8],⟨areaIndex (3,4,7),true,(40793/250000)⟩⟩,
   .regular ⟨.polynomial 10,[315, 18, 314, 298, 43],⟨areaIndex (0,4,8),true,(481/3125)⟩⟩, .regular ⟨.polynomial 11,[316, 7, 312, 9, 13],⟨areaIndex (2,4,5),true,(219537/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 239, 313, 10, 8],⟨areaIndex (0,2,4),false,(128687/250000)⟩⟩, .regular ⟨.polynomial 13,[80, 21, 309, 301, 46],⟨areaIndex (1,4,8),true,(121509/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 241, 308, 12, 10],⟨areaIndex (1,2,4),false,(243513/500000)⟩⟩, .regular ⟨.polynomial 37,[306, 292, 303, 5, 41],⟨areaIndex (3,4,8),true,(83633/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 293, 304, 12, 42],⟨areaIndex (4,5,8),true,(24483/250000)⟩⟩, .regular ⟨.polynomial 62,[17, 291, 36, 294, 35],⟨areaIndex (1,7,8),true,(154937/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(154937/1000000)⟩, ⟨areaIndex (4,5,8),true,(24483/250000)⟩, ⟨areaIndex (3,4,8),true,(83633/500000)⟩,
   ⟨areaIndex (1,2,4),false,(243513/500000)⟩, ⟨areaIndex (1,4,8),true,(121509/1000000)⟩, ⟨areaIndex (0,2,4),false,(128687/250000)⟩,
   ⟨areaIndex (2,4,5),true,(219537/1000000)⟩, ⟨areaIndex (0,4,8),true,(481/3125)⟩, ⟨areaIndex (3,4,7),true,(40793/250000)⟩,
   ⟨areaIndex (2,3,7),true,(127823/1000000)⟩, ⟨areaIndex (1,3,7),true,(14397/125000)⟩, ⟨areaIndex (0,2,9),true,(143153/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[16, 292, 71, 295, 36],⟨areaIndex (2,7,8),true,(29247/200000)⟩⟩, .regular ⟨.polynomial 38,[7, 322, 15, 325, 17, 20, 289],⟨areaIndex (2,5,7),true,(14161/50000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 18, 303, 325, 323, 8, 53],⟨areaIndex (0,5,7),true,(61473/250000)⟩⟩, .regular ⟨.polynomial 40,[326, 295, 322, 2, 15, 298, 248],⟨areaIndex (0,7,8),true,(189833/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[327, 295, 19, 0, 15, 299, 289],⟨areaIndex (2,7,8),true,(148067/1000000)⟩⟩, .regular ⟨.polynomial 52,[34, 66, 22],⟨areaIndex (0,2,3),false,(563093/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[327, 3, 307],⟨areaIndex (0,3,5),true,(107973/250000)⟩⟩, .regular ⟨.polynomial 24,[35, 3, 307],⟨areaIndex (0,3,7),false,(54407/250000)⟩⟩,
   .regular ⟨.polynomial 24,[329, 4, 308],⟨areaIndex (0,3,8),true,(375833/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 5, 304],⟨areaIndex (0,4,7),true,(436753/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 47, 311],⟨areaIndex (1,3,5),true,(60259/125000)⟩⟩, .regular ⟨.polynomial 55,[15, 11, 306],⟨areaIndex (1,4,7),true,(184723/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(184723/500000)⟩, ⟨areaIndex (1,3,5),true,(60259/125000)⟩, ⟨areaIndex (0,4,7),true,(436753/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(375833/1000000)⟩, ⟨areaIndex (0,3,7),false,(54407/250000)⟩, ⟨areaIndex (0,3,5),true,(107973/250000)⟩,
   ⟨areaIndex (0,2,3),false,(563093/1000000)⟩, ⟨areaIndex (2,7,8),true,(148067/1000000)⟩, ⟨areaIndex (0,7,8),true,(189833/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(61473/250000)⟩, ⟨areaIndex (2,5,7),true,(14161/50000)⟩, ⟨areaIndex (2,7,8),true,(29247/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[21, 10, 313],⟨areaIndex (2,3,5),true,(504043/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 8, 313],⟨areaIndex (2,3,8),true,(36889/100000)⟩⟩,
   .regular ⟨.polynomial 28,[320, 9, 309],⟨areaIndex (2,4,7),true,(334067/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 310, 307],⟨areaIndex (4,5,7),true,(70983/250000)⟩⟩,
   .regular ⟨.polynomial 58,[3],⟨areaIndex (3,4,5),false,(495957/1000000)⟩⟩, .regular ⟨.polynomial 30,[23],⟨areaIndex (2,3,4),false,(780463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[306, 26, 8, 339, 31, 332],⟨areaIndex (1,3,7),true,(2317/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[307, 27, 9, 340, 343, 328],⟨areaIndex (2,3,7),true,(5151/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[308, 22, 27, 11, 31, 328, 35],⟨areaIndex (2,8,9),true,(129937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[49, 321, 17, 342, 311, 64],⟨areaIndex (0,1,7),false,(335707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[50, 322, 18, 343, 16, 51],⟨areaIndex (0,2,7),false,(429983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[51, 323, 19, 344, 311, 47],⟨areaIndex (0,4,7),false,(572099/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(572099/1000000)⟩, ⟨areaIndex (0,2,7),false,(429983/1000000)⟩, ⟨areaIndex (0,1,7),false,(335707/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(129937/500000)⟩, ⟨areaIndex (2,3,7),true,(5151/40000)⟩, ⟨areaIndex (1,3,7),true,(2317/20000)⟩,
   ⟨areaIndex (2,3,4),false,(780463/1000000)⟩, ⟨areaIndex (3,4,5),false,(495957/1000000)⟩, ⟨areaIndex (4,5,7),true,(70983/250000)⟩,
   ⟨areaIndex (2,4,7),true,(334067/1000000)⟩, ⟨areaIndex (2,3,8),true,(36889/100000)⟩, ⟨areaIndex (2,3,5),true,(504043/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[52, 324, 20, 345, 351, 308, 47],⟨areaIndex (1,4,7),false,(576693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[53, 325, 21, 346, 348, 7, 66],⟨areaIndex (2,4,7),false,(463037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[2, 321, 22, 33, 315, 4],⟨areaIndex (0,1,8),false,(265591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[3, 322, 23, 34, 32, 4],⟨areaIndex (0,2,8),false,(204133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[63, 328, 28, 9, 357, 22, 0],⟨areaIndex (0,2,7),false,(212103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[4, 324, 29, 33, 358, 34, 0],⟨areaIndex (0,2,8),false,(397663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[12, 38, 15, 10, 42, 23, 349],⟨areaIndex (0,5,7),true,(1983/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 39, 16, 11, 84, 20, 343],⟨areaIndex (1,5,7),true,(277277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 40, 17, 12, 277, 15],⟨areaIndex (4,5,7),false,(374411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 35, 339, 19, 116, 317],⟨areaIndex (1,3,8),false,(559017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 36, 340, 20, 119, 348],⟨areaIndex (1,4,8),true,(122471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[17, 37, 341, 21, 17],⟨areaIndex (2,3,8),false,(520197/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(520197/1000000)⟩, ⟨areaIndex (1,4,8),true,(122471/1000000)⟩, ⟨areaIndex (1,3,8),false,(559017/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(374411/1000000)⟩, ⟨areaIndex (1,5,7),true,(277277/1000000)⟩, ⟨areaIndex (0,5,7),true,(1983/8000)⟩,
   ⟨areaIndex (0,2,8),false,(397663/1000000)⟩, ⟨areaIndex (0,2,7),false,(212103/500000)⟩, ⟨areaIndex (0,2,8),false,(204133/500000)⟩,
   ⟨areaIndex (0,1,8),false,(265591/1000000)⟩, ⟨areaIndex (2,4,7),false,(463037/1000000)⟩, ⟨areaIndex (1,4,7),false,(576693/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 336, 31, 16, 30, 6],⟨areaIndex (0,2,7),false,(13171/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[1, 337, 32, 17, 120, 3],⟨areaIndex (1,3,7),false,(140043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[2, 338, 33, 18, 318, 65],⟨areaIndex (2,7,9),false,(198817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[3, 339, 34, 19, 348, 41],⟨areaIndex (3,4,7),true,(82739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[14, 335, 35, 346, 45, 3],⟨areaIndex (0,2,8),false,(98157/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[15, 336, 36, 347, 365, 329, 33],⟨areaIndex (0,3,8),false,(487691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[16, 337, 37, 348, 365, 32],⟨areaIndex (0,4,8),true,(38923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[17, 338, 38, 349, 126, 327, 5],⟨areaIndex (1,3,8),false,(111423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[18, 339, 39, 350, 323, 5],⟨areaIndex (2,8,9),false,(257667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[19, 340, 40, 351, 354, 5],⟨areaIndex (3,4,8),true,(10789/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[20, 341, 41, 352, 52, 30],⟨areaIndex (4,5,8),true,(316/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[14, 339, 342, 0, 366, 23],⟨areaIndex (0,4,8),false,(33099/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(33099/125000)⟩, ⟨areaIndex (4,5,8),true,(316/3125)⟩, ⟨areaIndex (3,4,8),true,(10789/62500)⟩,
   ⟨areaIndex (2,8,9),false,(257667/500000)⟩, ⟨areaIndex (1,3,8),false,(111423/200000)⟩, ⟨areaIndex (0,4,8),true,(38923/250000)⟩,
   ⟨areaIndex (0,3,8),false,(487691/1000000)⟩, ⟨areaIndex (0,2,8),false,(98157/250000)⟩, ⟨areaIndex (3,4,7),true,(82739/500000)⟩,
   ⟨areaIndex (2,7,9),false,(198817/500000)⟩, ⟨areaIndex (1,3,7),false,(140043/500000)⟩, ⟨areaIndex (0,2,7),false,(13171/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[15, 340, 343, 1, 360, 23],⟨areaIndex (1,4,8),false,(259019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[16, 341, 344, 2, 37, 17],⟨areaIndex (1,7,8),true,(160639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[17, 342, 345, 3, 56, 24],⟨areaIndex (2,4,8),false,(178479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[18, 343, 346, 4, 36, 49],⟨areaIndex (2,7,8),true,(9583/62500)⟩⟩,
   .regular ⟨.polynomial 0,[340, 373, 12],⟨areaIndex (0,4,7),false,(570399/1000000)⟩⟩, .regular ⟨.polynomial 46,[44, 10, 7],⟨areaIndex (0,3,4),true,(704149/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[375, 23, 355],⟨areaIndex (0,3,5),true,(3471/8000)⟩⟩, .regular ⟨.polynomial 59,[20, 5, 350],⟨areaIndex (1,4,7),true,(37611/100000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 362, 10],⟨areaIndex (2,3,8),false,(514839/1000000)⟩⟩, .regular ⟨.polynomial 33,[363, 5, 352],⟨areaIndex (2,4,7),true,(5302/15625)⟩⟩,
   .regular ⟨.polynomial 2,[364, 37, 351],⟨areaIndex (2,4,9),true,(222937/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 354, 351],⟨areaIndex (4,5,7),true,(3589/12500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3589/12500)⟩, ⟨areaIndex (2,4,9),true,(222937/500000)⟩, ⟨areaIndex (2,4,7),true,(5302/15625)⟩,
   ⟨areaIndex (2,3,8),false,(514839/1000000)⟩, ⟨areaIndex (1,4,7),true,(37611/100000)⟩, ⟨areaIndex (0,3,5),true,(3471/8000)⟩,
   ⟨areaIndex (0,3,4),true,(704149/1000000)⟩, ⟨areaIndex (0,4,7),false,(570399/1000000)⟩, ⟨areaIndex (2,7,8),true,(9583/62500)⟩,
   ⟨areaIndex (2,4,8),false,(178479/1000000)⟩, ⟨areaIndex (1,7,8),true,(160639/1000000)⟩, ⟨areaIndex (1,4,8),false,(259019/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[389, 6, 387, 384, 65],⟨areaIndex (0,1,3),true,(47573/250000)⟩⟩, .regular ⟨.polynomial 61,[390, 6, 387, 385, 351],⟨areaIndex (0,2,5),true,(35391/250000)⟩⟩,
   .regular ⟨.polynomial 64,[391, 371, 385, 145, 56],⟨areaIndex (1,2,4),true,(45359/250000)⟩⟩, .regular ⟨.polynomial 48,[392, 4, 386, 378, 66],⟨areaIndex (0,2,9),true,(29953/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 372, 379, 373, 343],⟨areaIndex (1,2,3),true,(111859/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 25, 386, 379, 353],⟨areaIndex (1,3,7),true,(5889/50000)⟩⟩,
   .regular ⟨.polynomial 7,[390, 26, 387, 375, 354],⟨areaIndex (2,3,7),true,(64747/500000)⟩⟩, .regular ⟨.polynomial 9,[376, 367, 0, 21, 10],⟨areaIndex (3,4,7),true,(84391/500000)⟩⟩,
   .regular ⟨.polynomial 10,[391, 22, 14, 374, 50],⟨areaIndex (0,4,8),true,(158759/1000000)⟩⟩, .regular ⟨.polynomial 11,[392, 9, 388, 11, 16],⟨areaIndex (2,4,5),true,(225677/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 315, 389, 12, 10],⟨areaIndex (0,2,4),false,(124499/250000)⟩⟩, .regular ⟨.polynomial 13,[8, 25, 385, 377, 53],⟨areaIndex (1,4,8),true,(124869/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(124869/1000000)⟩, ⟨areaIndex (0,2,4),false,(124499/250000)⟩, ⟨areaIndex (2,4,5),true,(225677/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(158759/1000000)⟩, ⟨areaIndex (3,4,7),true,(84391/500000)⟩, ⟨areaIndex (2,3,7),true,(64747/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5889/50000)⟩, ⟨areaIndex (1,2,3),true,(111859/1000000)⟩, ⟨areaIndex (0,2,9),true,(29953/200000)⟩,
   ⟨areaIndex (1,2,4),true,(45359/250000)⟩, ⟨areaIndex (0,2,5),true,(35391/250000)⟩, ⟨areaIndex (0,1,3),true,(47573/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[47, 317, 384, 14, 12],⟨areaIndex (1,2,4),false,(233119/500000)⟩⟩, .regular ⟨.polynomial 37,[382, 368, 379, 5, 47],⟨areaIndex (3,4,8),true,(173287/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 369, 380, 14, 48],⟨areaIndex (4,5,8),true,(51497/500000)⟩⟩, .regular ⟨.polynomial 62,[19, 367, 43, 370, 42],⟨areaIndex (1,7,8),true,(81147/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 368, 74, 371, 43],⟨areaIndex (2,7,8),true,(77317/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 398, 17, 401, 19, 22, 365],⟨areaIndex (2,5,7),true,(292521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 20, 379, 401, 399, 8, 60],⟨areaIndex (0,5,7),true,(255857/1000000)⟩⟩, .regular ⟨.polynomial 40,[402, 371, 398, 2, 17, 374, 324],⟨areaIndex (0,7,8),true,(1543/8000)⟩⟩,
   .regular ⟨.polynomial 65,[53, 71, 36],⟨areaIndex (0,1,3),false,(446873/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 72, 24],⟨areaIndex (0,2,3),false,(265817/500000)⟩⟩,
   .regular ⟨.polynomial 23,[403, 3, 383],⟨areaIndex (0,3,5),true,(441857/1000000)⟩⟩, .regular ⟨.polynomial 24,[404, 3, 383],⟨areaIndex (0,3,8),true,(3031/8000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3031/8000)⟩, ⟨areaIndex (0,3,5),true,(441857/1000000)⟩, ⟨areaIndex (0,2,3),false,(265817/500000)⟩,
   ⟨areaIndex (0,1,3),false,(446873/1000000)⟩, ⟨areaIndex (0,7,8),true,(1543/8000)⟩, ⟨areaIndex (0,5,7),true,(255857/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(292521/1000000)⟩, ⟨areaIndex (2,7,8),true,(77317/500000)⟩, ⟨areaIndex (1,7,8),true,(81147/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51497/500000)⟩, ⟨areaIndex (3,4,8),true,(173287/1000000)⟩, ⟨areaIndex (1,2,4),false,(233119/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[15, 4, 379],⟨areaIndex (0,4,7),true,(222317/500000)⟩⟩, .regular ⟨.polynomial 63,[19, 53, 386],⟨areaIndex (1,3,5),true,(488057/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 10, 381],⟨areaIndex (1,4,7),true,(380163/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 9, 388],⟨areaIndex (2,3,5),true,(103003/200000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 11, 388],⟨areaIndex (2,3,8),true,(47141/125000)⟩⟩, .regular ⟨.polynomial 28,[395, 12, 384],⟨areaIndex (2,4,7),true,(170317/500000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 385, 382],⟨areaIndex (4,5,7),true,(144497/500000)⟩⟩, .support 45 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [28, 336] ⟨areaIndex (1,2,5),true,(31791/250000)⟩,
   .support 66 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [1, 67] ⟨areaIndex (1,4,5),true,(394/3125)⟩, .regular ⟨.polynomial 58,[5],⟨areaIndex (3,4,5),false,(96997/200000)⟩⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (2,3,4),false,(774323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[383, 27, 10, 416, 34, 409],⟨areaIndex (1,3,7),true,(59269/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(59269/500000)⟩, ⟨areaIndex (2,3,4),false,(774323/1000000)⟩, ⟨areaIndex (3,4,5),false,(96997/200000)⟩,
   ⟨areaIndex (1,4,5),true,(394/3125)⟩, ⟨areaIndex (1,2,5),true,(31791/250000)⟩, ⟨areaIndex (4,5,7),true,(144497/500000)⟩,
   ⟨areaIndex (2,4,7),true,(170317/500000)⟩, ⟨areaIndex (2,3,8),true,(47141/125000)⟩, ⟨areaIndex (2,3,5),true,(103003/200000)⟩,
   ⟨areaIndex (1,4,7),true,(380163/1000000)⟩, ⟨areaIndex (1,3,5),true,(488057/1000000)⟩, ⟨areaIndex (0,4,7),true,(222317/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[384, 28, 11, 417, 420, 405],⟨areaIndex (2,3,7),true,(5221/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[385, 23, 28, 13, 33, 405, 38],⟨areaIndex (2,8,9),true,(66541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[56, 398, 18, 419, 17, 71],⟨areaIndex (0,1,7),false,(20443/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[57, 399, 19, 420, 17, 58],⟨areaIndex (0,2,7),false,(403747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[58, 400, 20, 421, 388, 52],⟨areaIndex (0,4,7),false,(563247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[59, 401, 21, 422, 428, 385, 52],⟨areaIndex (1,4,7),false,(283199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[60, 402, 22, 423, 425, 7, 51],⟨areaIndex (2,4,7),false,(56063/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[2, 398, 23, 34, 392, 4],⟨areaIndex (0,1,8),false,(259991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[3, 399, 24, 35, 33, 4],⟨areaIndex (0,2,8),false,(77841/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[61, 405, 29, 9, 434, 23, 0],⟨areaIndex (0,2,7),false,(397059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[4, 401, 30, 34, 435, 35, 0],⟨areaIndex (0,2,8),false,(75741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[12, 39, 17, 10, 45, 24, 426],⟨areaIndex (0,5,7),true,(64263/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(64263/250000)⟩, ⟨areaIndex (0,2,8),false,(75741/200000)⟩, ⟨areaIndex (0,2,7),false,(397059/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(77841/200000)⟩, ⟨areaIndex (0,1,8),false,(259991/1000000)⟩, ⟨areaIndex (2,4,7),false,(56063/125000)⟩,
   ⟨areaIndex (1,4,7),false,(283199/500000)⟩, ⟨areaIndex (0,4,7),false,(563247/1000000)⟩, ⟨areaIndex (0,2,7),false,(403747/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(20443/62500)⟩, ⟨areaIndex (2,8,9),true,(66541/250000)⟩, ⟨areaIndex (2,3,7),true,(5221/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 40, 18, 11, 16, 22, 15],⟨areaIndex (1,5,7),true,(142777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 41, 19, 12, 354, 15],⟨areaIndex (4,5,7),false,(364219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[15, 36, 416, 21, 434, 398],⟨areaIndex (0,3,8),false,(121489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[16, 37, 417, 22, 46, 395],⟨areaIndex (1,3,8),false,(274349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[17, 38, 418, 23, 49, 426],⟨areaIndex (1,4,8),true,(25203/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[18, 39, 419, 24, 18],⟨areaIndex (2,3,8),false,(127009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 414, 37, 17, 32, 7],⟨areaIndex (0,2,7),false,(24689/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[1, 415, 38, 18, 439, 4],⟨areaIndex (0,3,7),false,(100873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[2, 416, 39, 19, 51, 4],⟨areaIndex (1,3,7),false,(8149/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[3, 417, 40, 20, 397, 72],⟨areaIndex (2,7,9),false,(389313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[4, 418, 41, 21, 427, 44],⟨areaIndex (3,4,7),true,(171563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[16, 414, 42, 425, 48, 4],⟨areaIndex (0,2,8),false,(186691/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(186691/500000)⟩, ⟨areaIndex (3,4,7),true,(171563/1000000)⟩, ⟨areaIndex (2,7,9),false,(389313/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(8149/31250)⟩, ⟨areaIndex (0,3,7),false,(100873/500000)⟩, ⟨areaIndex (0,2,7),false,(24689/62500)⟩,
   ⟨areaIndex (2,3,8),false,(127009/250000)⟩, ⟨areaIndex (1,4,8),true,(25203/200000)⟩, ⟨areaIndex (1,3,8),false,(274349/500000)⟩,
   ⟨areaIndex (0,3,8),false,(121489/250000)⟩, ⟨areaIndex (4,5,7),false,(364219/1000000)⟩, ⟨areaIndex (1,5,7),true,(142777/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[17, 415, 43, 426, 444, 408, 4],⟨areaIndex (0,3,8),false,(236671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[18, 416, 44, 427, 444, 36],⟨areaIndex (0,4,8),true,(162371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[19, 417, 45, 428, 57, 406, 5],⟨areaIndex (1,3,8),false,(135671/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[20, 418, 46, 429, 402, 5],⟨areaIndex (2,8,9),false,(506723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[21, 419, 47, 430, 433, 5],⟨areaIndex (3,4,8),true,(179479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[22, 420, 48, 431, 55, 34],⟨areaIndex (4,5,8),true,(667/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[16, 418, 421, 0, 445, 25],⟨areaIndex (0,4,8),false,(251861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[17, 419, 422, 1, 34, 25],⟨areaIndex (1,4,8),false,(61239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[18, 420, 423, 2, 41, 19],⟨areaIndex (1,7,8),true,(2656/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[19, 421, 424, 3, 59, 26],⟨areaIndex (2,4,8),false,(161837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[20, 422, 425, 4, 40, 52],⟨areaIndex (2,7,8),true,(16167/100000)⟩⟩, .regular ⟨.polynomial 46,[47, 9, 6],⟨areaIndex (0,3,4),true,(28829/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(28829/40000)⟩, ⟨areaIndex (2,7,8),true,(16167/100000)⟩, ⟨areaIndex (2,4,8),false,(161837/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2656/15625)⟩, ⟨areaIndex (1,4,8),false,(61239/250000)⟩, ⟨areaIndex (0,4,8),false,(251861/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(667/6250)⟩, ⟨areaIndex (3,4,8),true,(179479/1000000)⟩, ⟨areaIndex (2,8,9),false,(506723/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(135671/250000)⟩, ⟨areaIndex (0,4,8),true,(162371/1000000)⟩, ⟨areaIndex (0,3,8),false,(236671/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 1,[453, 24, 433],⟨areaIndex (0,3,5),true,(110763/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 4, 428],⟨areaIndex (1,4,7),true,(388999/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 440, 9],⟨areaIndex (2,3,8),false,(125461/250000)⟩⟩, .regular ⟨.polynomial 33,[441, 4, 430],⟨areaIndex (2,4,7),true,(34767/100000)⟩⟩,
   .regular ⟨.polynomial 2,[442, 38, 429],⟨areaIndex (2,4,9),true,(113041/250000)⟩⟩, .regular ⟨.polynomial 60,[11, 432, 429],⟨areaIndex (4,5,7),true,(3659/12500)⟩⟩,
   .regular ⟨.polynomial 47,[467, 6, 465, 462, 67],⟨areaIndex (0,1,3),true,(199789/1000000)⟩⟩, .regular ⟨.polynomial 61,[468, 6, 465, 463, 58],⟨areaIndex (0,2,5),true,(146023/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[469, 449, 463, 75, 58],⟨areaIndex (1,2,4),true,(192609/1000000)⟩⟩, .regular ⟨.polynomial 48,[470, 4, 464, 456, 68],⟨areaIndex (0,2,9),true,(157697/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 450, 457, 451, 421],⟨areaIndex (1,2,3),true,(56643/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 24, 464, 457, 431],⟨areaIndex (1,3,7),true,(60571/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(60571/500000)⟩, ⟨areaIndex (1,2,3),true,(56643/500000)⟩, ⟨areaIndex (0,2,9),true,(157697/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(192609/1000000)⟩, ⟨areaIndex (0,2,5),true,(146023/1000000)⟩, ⟨areaIndex (0,1,3),true,(199789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3659/12500)⟩, ⟨areaIndex (2,4,9),true,(113041/250000)⟩, ⟨areaIndex (2,4,7),true,(34767/100000)⟩,
   ⟨areaIndex (2,3,8),false,(125461/250000)⟩, ⟨areaIndex (1,4,7),true,(388999/1000000)⟩, ⟨areaIndex (0,3,5),true,(110763/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 7,[468, 25, 465, 453, 432],⟨areaIndex (2,3,7),true,(131393/1000000)⟩⟩, .regular ⟨.polynomial 50,[469, 443, 61, 453, 10],⟨areaIndex (0,3,9),true,(213981/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 446, 467, 21, 25],⟨areaIndex (3,4,7),true,(176867/1000000)⟩⟩, .regular ⟨.polynomial 68,[474, 9, 466, 13, 46],⟨areaIndex (1,4,5),true,(32369/250000)⟩⟩,
   .regular ⟨.polynomial 10,[471, 23, 16, 454, 53],⟨areaIndex (0,4,8),true,(33001/200000)⟩⟩, .regular ⟨.polynomial 11,[472, 11, 468, 13, 48],⟨areaIndex (2,4,5),true,(58321/250000)⟩⟩,
   .regular ⟨.polynomial 11,[49, 395, 469, 14, 12],⟨areaIndex (0,2,4),false,(478343/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 26, 465, 457, 56],⟨areaIndex (1,4,8),true,(26011/200000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 397, 4, 16, 14],⟨areaIndex (1,2,4),false,(438313/1000000)⟩⟩, .regular ⟨.polynomial 37,[462, 448, 459, 6, 50],⟨areaIndex (3,4,8),true,(180579/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 449, 460, 16, 51],⟨areaIndex (4,5,8),true,(10907/100000)⟩⟩, .regular ⟨.polynomial 62,[21, 447, 46, 450, 45],⟨areaIndex (1,7,8),true,(2153/12500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2153/12500)⟩, ⟨areaIndex (4,5,8),true,(10907/100000)⟩, ⟨areaIndex (3,4,8),true,(180579/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(438313/1000000)⟩, ⟨areaIndex (1,4,8),true,(26011/200000)⟩, ⟨areaIndex (0,2,4),false,(478343/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(58321/250000)⟩, ⟨areaIndex (0,4,8),true,(33001/200000)⟩, ⟨areaIndex (1,4,5),true,(32369/250000)⟩,
   ⟨areaIndex (3,4,7),true,(176867/1000000)⟩, ⟨areaIndex (0,3,9),true,(213981/1000000)⟩, ⟨areaIndex (2,3,7),true,(131393/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 54,[20, 448, 78, 451, 46],⟨areaIndex (2,7,8),true,(81733/500000)⟩⟩, .regular ⟨.polynomial 69,[9, 478, 19, 18, 23, 24, 445],⟨areaIndex (1,5,7),true,(293011/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 479, 20, 482, 22, 25, 446],⟨areaIndex (2,5,7),true,(303337/1000000)⟩⟩, .regular ⟨.polynomial 18,[26, 23, 460, 482, 480, 9, 64],⟨areaIndex (0,5,7),true,(133797/500000)⟩⟩,
   .regular ⟨.polynomial 70,[76, 23, 458, 483, 14, 466, 65],⟨areaIndex (0,8,9),true,(184441/500000)⟩⟩, .regular ⟨.polynomial 40,[484, 453, 480, 4, 21, 456, 406],⟨areaIndex (0,7,8),true,(98457/500000)⟩⟩,
   .regular ⟨.polynomial 65,[58, 78, 39],⟨areaIndex (0,1,3),false,(2119/5000)⟩⟩, .regular ⟨.polynomial 52,[43, 79, 28],⟨areaIndex (0,2,3),false,(496351/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 15, 10],⟨areaIndex (0,3,4),true,(724459/1000000)⟩⟩, .regular ⟨.polynomial 23,[486, 5, 466],⟨areaIndex (0,3,5),true,(226797/500000)⟩⟩,
   .regular ⟨.polynomial 24,[487, 4, 466],⟨areaIndex (0,3,8),true,(191457/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 5, 462],⟨areaIndex (0,4,7),true,(454919/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(454919/1000000)⟩, ⟨areaIndex (0,3,8),true,(191457/500000)⟩, ⟨areaIndex (0,3,5),true,(226797/500000)⟩,
   ⟨areaIndex (0,3,4),true,(724459/1000000)⟩, ⟨areaIndex (0,2,3),false,(496351/1000000)⟩, ⟨areaIndex (0,1,3),false,(2119/5000)⟩,
   ⟨areaIndex (0,7,8),true,(98457/500000)⟩, ⟨areaIndex (0,8,9),true,(184441/500000)⟩, ⟨areaIndex (0,5,7),true,(133797/500000)⟩,
   ⟨areaIndex (2,5,7),true,(303337/1000000)⟩, ⟨areaIndex (1,5,7),true,(293011/1000000)⟩, ⟨areaIndex (2,7,8),true,(81733/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[24, 10, 469],⟨areaIndex (1,3,5),true,(507153/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 13, 469],⟨areaIndex (1,3,8),true,(193191/500000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 14, 465],⟨areaIndex (1,4,7),true,(79059/200000)⟩⟩, .regular ⟨.polynomial 56,[26, 12, 472],⟨areaIndex (2,3,5),true,(52773/100000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 15, 472],⟨areaIndex (2,3,8),true,(387859/1000000)⟩⟩, .regular ⟨.polynomial 71,[418, 70, 35],⟨areaIndex (2,5,7),false,(57723/125000)⟩⟩,
   .regular ⟨.polynomial 28,[480, 17, 469],⟨areaIndex (2,4,7),true,(174733/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 470, 467],⟨areaIndex (4,5,7),true,(29507/100000)⟩⟩,
   .support 72 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (1023/1000)⟩ [26, 23] ⟨areaIndex (1,4,5),true,(133331/1000000)⟩, .support 45 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [36, 422] ⟨areaIndex (1,2,5),true,(26999/200000)⟩,
   .support 73 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 4] ⟨areaIndex (0,2,5),true,(146801/1000000)⟩, .regular ⟨.polynomial 58,[7],⟨areaIndex (3,4,5),false,(47227/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(47227/100000)⟩, ⟨areaIndex (0,2,5),true,(146801/1000000)⟩, ⟨areaIndex (1,2,5),true,(26999/200000)⟩,
   ⟨areaIndex (1,4,5),true,(133331/1000000)⟩, ⟨areaIndex (4,5,7),true,(29507/100000)⟩, ⟨areaIndex (2,4,7),true,(174733/500000)⟩,
   ⟨areaIndex (2,5,7),false,(57723/125000)⟩, ⟨areaIndex (2,3,8),true,(387859/1000000)⟩, ⟨areaIndex (2,3,5),true,(52773/100000)⟩,
   ⟨areaIndex (1,4,7),true,(79059/200000)⟩, ⟨areaIndex (1,3,8),true,(193191/500000)⟩, ⟨areaIndex (1,3,5),true,(507153/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(191679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[469, 34, 13, 502, 42, 495],⟨areaIndex (1,3,7),true,(122421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[470, 35, 14, 503, 506, 491],⟨areaIndex (2,3,7),true,(133047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[471, 36, 15, 504, 41, 491, 46],⟨areaIndex (2,7,9),true,(147103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[63, 484, 22, 505, 21, 80],⟨areaIndex (0,1,7),false,(6167/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[64, 485, 23, 506, 473, 58],⟨areaIndex (0,4,7),false,(276327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[65, 486, 24, 507, 513, 470, 58],⟨areaIndex (1,4,7),false,(554297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[66, 487, 25, 508, 510, 6, 57],⟨areaIndex (2,4,7),false,(21537/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[67, 488, 26, 509, 23, 34],⟨areaIndex (3,4,7),true,(177817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[3, 484, 27, 40, 478, 4],⟨areaIndex (0,1,8),false,(124759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[474, 36, 38, 20, 519, 26, 39],⟨areaIndex (0,2,8),false,(36669/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[68, 491, 35, 9, 520, 27, 0],⟨areaIndex (0,2,7),false,(73221/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(73221/200000)⟩, ⟨areaIndex (0,2,8),false,(36669/100000)⟩, ⟨areaIndex (0,1,8),false,(124759/500000)⟩,
   ⟨areaIndex (3,4,7),true,(177817/1000000)⟩, ⟨areaIndex (2,4,7),false,(21537/50000)⟩, ⟨areaIndex (1,4,7),false,(554297/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(276327/500000)⟩, ⟨areaIndex (0,1,7),false,(6167/20000)⟩, ⟨areaIndex (2,7,9),true,(147103/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(133047/1000000)⟩, ⟨areaIndex (1,3,7),true,(122421/1000000)⟩, ⟨areaIndex (2,3,4),false,(191679/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[5, 487, 36, 40, 521, 41, 0],⟨areaIndex (0,2,8),false,(356149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[12, 4, 18, 10, 14, 27, 512],⟨areaIndex (0,5,7),true,(134917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 5, 19, 11, 16, 25, 17],⟨areaIndex (1,5,7),true,(304103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 6, 20, 12, 440, 15],⟨areaIndex (4,5,7),false,(351757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[15, 42, 502, 23, 520, 484],⟨areaIndex (0,3,8),false,(472211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[16, 43, 503, 24, 54, 481],⟨areaIndex (1,3,8),false,(2143/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[17, 44, 504, 25, 57, 512],⟨areaIndex (1,4,8),true,(65811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[18, 45, 505, 26, 18],⟨areaIndex (2,3,8),false,(493137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, true⟩,[0, 500, 43, 17, 36, 7],⟨areaIndex (0,2,7),false,(364919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[1, 501, 44, 18, 525, 4],⟨areaIndex (0,3,7),false,(177859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[2, 502, 45, 19, 59, 4],⟨areaIndex (1,3,7),false,(117879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[3, 503, 46, 20, 483, 79],⟨areaIndex (2,7,9),false,(94877/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(94877/250000)⟩, ⟨areaIndex (1,3,7),false,(117879/500000)⟩, ⟨areaIndex (0,3,7),false,(177859/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(364919/1000000)⟩, ⟨areaIndex (2,3,8),false,(493137/1000000)⟩, ⟨areaIndex (1,4,8),true,(65811/500000)⟩,
   ⟨areaIndex (1,3,8),false,(2143/4000)⟩, ⟨areaIndex (0,3,8),false,(472211/1000000)⟩, ⟨areaIndex (4,5,7),false,(351757/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(304103/1000000)⟩, ⟨areaIndex (0,5,7),true,(134917/500000)⟩, ⟨areaIndex (0,2,8),false,(356149/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[4, 504, 47, 21, 513, 50],⟨areaIndex (3,4,7),true,(449/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[17, 500, 48, 511, 54, 4],⟨areaIndex (0,2,8),false,(350577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[18, 501, 49, 512, 530, 494, 4],⟨areaIndex (0,3,8),false,(226761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[19, 502, 50, 513, 530, 39],⟨areaIndex (0,4,8),true,(21411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[20, 503, 51, 514, 65, 492, 5],⟨areaIndex (1,3,8),false,(261647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,7, true⟩,[21, 504, 52, 515, 21],⟨areaIndex (2,7,8),false,(12237/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[22, 505, 53, 516, 519, 5],⟨areaIndex (3,4,8),true,(23577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[23, 506, 54, 517, 61, 35],⟨areaIndex (4,5,8),true,(4563/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[16, 504, 507, 0, 35, 25],⟨areaIndex (1,4,8),false,(225949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[17, 505, 508, 1, 42, 18],⟨areaIndex (1,7,8),true,(184911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[18, 506, 509, 2, 64, 26],⟨areaIndex (2,4,8),false,(141299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[19, 507, 510, 3, 40, 56],⟨areaIndex (2,7,8),true,(10787/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10787/62500)⟩, ⟨areaIndex (2,4,8),false,(141299/1000000)⟩, ⟨areaIndex (1,7,8),true,(184911/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(225949/1000000)⟩, ⟨areaIndex (4,5,8),true,(4563/40000)⟩, ⟨areaIndex (3,4,8),true,(23577/125000)⟩,
   ⟨areaIndex (2,7,8),false,(12237/50000)⟩, ⟨areaIndex (1,3,8),false,(261647/500000)⟩, ⟨areaIndex (0,4,8),true,(21411/125000)⟩,
   ⟨areaIndex (0,3,8),false,(226761/500000)⟩, ⟨areaIndex (0,2,8),false,(350577/1000000)⟩, ⟨areaIndex (3,4,7),true,(449/2500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[49, 8, 5],⟨areaIndex (0,3,4),true,(371409/500000)⟩⟩, .regular ⟨.polynomial 1,[538, 23, 518],⟨areaIndex (0,3,5),true,(227917/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 539, 518],⟨areaIndex (0,7,8),false,(133761/500000)⟩⟩, .regular ⟨.polynomial 74,[11, 57, 514],⟨areaIndex (0,4,7),true,(230601/500000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 59, 513],⟨areaIndex (0,4,9),true,(63317/100000)⟩⟩, .regular ⟨.polynomial 76,[39, 7, 521],⟨areaIndex (1,3,8),true,(100083/250000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 8, 517],⟨areaIndex (1,4,7),true,(409533/1000000)⟩⟩, .regular ⟨.polynomial 32,[42, 529, 12],⟨areaIndex (2,3,8),false,(4851/10000)⟩⟩,
   .regular ⟨.polynomial 77,[41, 8, 524],⟨areaIndex (2,3,8),true,(398639/1000000)⟩⟩, .regular ⟨.polynomial 33,[531, 9, 520],⟨areaIndex (2,4,7),true,(5603/15625)⟩⟩,
   .regular ⟨.polynomial 60,[14, 521, 518],⟨areaIndex (4,5,7),true,(12003/40000)⟩⟩, .regular ⟨.polynomial 47,[556, 10, 554, 551, 76],⟨areaIndex (0,1,3),true,(212293/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(212293/1000000)⟩, ⟨areaIndex (4,5,7),true,(12003/40000)⟩, ⟨areaIndex (2,4,7),true,(5603/15625)⟩,
   ⟨areaIndex (2,3,8),true,(398639/1000000)⟩, ⟨areaIndex (2,3,8),false,(4851/10000)⟩, ⟨areaIndex (1,4,7),true,(409533/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(100083/250000)⟩, ⟨areaIndex (0,4,9),true,(63317/100000)⟩, ⟨areaIndex (0,4,7),true,(230601/500000)⟩,
   ⟨areaIndex (0,7,8),false,(133761/500000)⟩, ⟨areaIndex (0,3,5),true,(227917/500000)⟩, ⟨areaIndex (0,3,4),true,(371409/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 61,[557, 10, 554, 552, 65],⟨areaIndex (0,2,5),true,(78389/500000)⟩⟩, .regular ⟨.polynomial 78,[558, 8, 556, 87, 78],⟨areaIndex (0,1,9),true,(164491/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[559, 539, 553, 87, 66],⟨areaIndex (1,2,4),true,(103637/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 539, 546, 540, 510],⟨areaIndex (1,2,3),true,(2879/25000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 541, 15, 0, 516],⟨areaIndex (0,2,3),true,(66577/250000)⟩⟩, .regular ⟨.polynomial 6,[5, 28, 554, 547, 521],⟨areaIndex (1,3,7),true,(125789/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[1, 534, 555, 9, 27],⟨areaIndex (2,3,7),true,(27271/200000)⟩⟩, .regular ⟨.polynomial 68,[562, 8, 554, 12, 49],⟨areaIndex (1,4,5),true,(34271/250000)⟩⟩,
   .regular ⟨.polynomial 10,[559, 25, 19, 542, 55],⟨areaIndex (0,4,8),true,(34671/200000)⟩⟩, .regular ⟨.polynomial 11,[560, 10, 556, 11, 51],⟨areaIndex (2,4,5),true,(122049/500000)⟩⟩,
   .regular ⟨.polynomial 11,[52, 483, 557, 12, 11],⟨areaIndex (0,2,4),false,(452431/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 484, 562, 12, 13],⟨areaIndex (0,4,5),false,(94201/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(94201/500000)⟩, ⟨areaIndex (0,2,4),false,(452431/1000000)⟩, ⟨areaIndex (2,4,5),true,(122049/500000)⟩,
   ⟨areaIndex (0,4,8),true,(34671/200000)⟩, ⟨areaIndex (1,4,5),true,(34271/250000)⟩, ⟨areaIndex (2,3,7),true,(27271/200000)⟩,
   ⟨areaIndex (1,3,7),true,(125789/1000000)⟩, ⟨areaIndex (0,2,3),true,(66577/250000)⟩, ⟨areaIndex (1,2,3),true,(2879/25000)⟩,
   ⟨areaIndex (1,2,4),true,(103637/500000)⟩, ⟨areaIndex (0,1,9),true,(164491/1000000)⟩, ⟨areaIndex (0,2,5),true,(78389/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 13,[9, 29, 554, 546, 59],⟨areaIndex (1,4,8),true,(137249/1000000)⟩⟩, .regular ⟨.polynomial 53,[3, 536, 547, 14, 53],⟨areaIndex (4,5,8),true,(117491/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[563, 537, 22, 542, 23],⟨areaIndex (3,4,7),true,(192659/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 535, 48, 538, 47],⟨areaIndex (1,7,8),true,(47169/250000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 535, 60, 544, 34],⟨areaIndex (3,7,9),true,(1683/15625)⟩⟩, .regular ⟨.polynomial 54,[19, 537, 86, 540, 49],⟨areaIndex (2,7,8),true,(35001/200000)⟩⟩,
   .regular ⟨.polynomial 83,[79, 541, 9, 546, 27],⟨areaIndex (3,4,8),true,(96689/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 568, 20, 19, 24, 29, 535],⟨areaIndex (1,5,7),true,(63491/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 569, 21, 15, 22, 30, 536],⟨areaIndex (2,5,7),true,(321003/1000000)⟩⟩, .regular ⟨.polynomial 18,[31, 23, 550, 572, 570, 11, 68],⟨areaIndex (0,5,7),true,(5677/20000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 544, 558, 27, 565, 7, 62],⟨areaIndex (1,3,9),true,(154881/1000000)⟩⟩, .regular ⟨.polynomial 39,[580, 544, 566, 14, 21, 557, 38],⟨areaIndex (0,2,9),true,(35467/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(35467/200000)⟩, ⟨areaIndex (1,3,9),true,(154881/1000000)⟩, ⟨areaIndex (0,5,7),true,(5677/20000)⟩,
   ⟨areaIndex (2,5,7),true,(321003/1000000)⟩, ⟨areaIndex (1,5,7),true,(63491/200000)⟩, ⟨areaIndex (3,4,8),true,(96689/500000)⟩,
   ⟨areaIndex (2,7,8),true,(35001/200000)⟩, ⟨areaIndex (3,7,9),true,(1683/15625)⟩, ⟨areaIndex (1,7,8),true,(47169/250000)⟩,
   ⟨areaIndex (3,4,7),true,(192659/1000000)⟩, ⟨areaIndex (4,5,8),true,(117491/1000000)⟩, ⟨areaIndex (1,4,8),true,(137249/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 85,[19, 543, 560, 90, 0, 552, 42],⟨areaIndex (0,3,9),true,(15213/62500)⟩⟩, .regular ⟨.polynomial 40,[576, 545, 572, 7, 24, 548, 498],⟨areaIndex (0,7,8),true,(20369/100000)⟩⟩,
   .regular ⟨.polynomial 65,[64, 87, 45],⟨areaIndex (0,1,3),false,(194949/500000)⟩⟩, .regular ⟨.polynomial 52,[49, 88, 31],⟨areaIndex (0,2,3),false,(452763/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[544, 577, 13],⟨areaIndex (0,4,7),false,(271609/500000)⟩⟩, .regular ⟨.polynomial 22,[90, 20, 10],⟨areaIndex (0,3,4),true,(749647/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[579, 8, 559],⟨areaIndex (0,3,5),true,(9397/20000)⟩⟩, .regular ⟨.polynomial 24,[580, 5, 559],⟨areaIndex (0,3,8),true,(38969/100000)⟩⟩,
   .regular ⟨.polynomial 86,[20, 3, 33],⟨areaIndex (0,5,7),false,(86309/200000)⟩⟩, .regular ⟨.polynomial 25,[24, 7, 556],⟨areaIndex (0,4,7),true,(94009/200000)⟩⟩,
   .regular ⟨.polynomial 87,[40, 21, 15],⟨areaIndex (1,3,4),true,(730959/1000000)⟩⟩, .regular ⟨.polynomial 63,[29, 15, 564],⟨areaIndex (1,3,5),true,(134061/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(134061/250000)⟩, ⟨areaIndex (1,3,4),true,(730959/1000000)⟩, ⟨areaIndex (0,4,7),true,(94009/200000)⟩,
   ⟨areaIndex (0,5,7),false,(86309/200000)⟩, ⟨areaIndex (0,3,8),true,(38969/100000)⟩, ⟨areaIndex (0,3,5),true,(9397/20000)⟩,
   ⟨areaIndex (0,3,4),true,(749647/1000000)⟩, ⟨areaIndex (0,4,7),false,(271609/500000)⟩, ⟨areaIndex (0,2,3),false,(452763/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(194949/500000)⟩, ⟨areaIndex (0,7,8),true,(20369/100000)⟩, ⟨areaIndex (0,3,9),true,(15213/62500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 55,[23, 20, 559],⟨areaIndex (1,4,7),true,(16757/40000)⟩⟩, .regular ⟨.polynomial 56,[30, 16, 566],⟨areaIndex (2,3,5),true,(275179/500000)⟩⟩,
   .regular ⟨.polynomial 27,[31, 20, 566],⟨areaIndex (2,3,8),true,(10109/25000)⟩⟩, .regular ⟨.polynomial 71,[512, 79, 40],⟨areaIndex (2,5,7),false,(87333/200000)⟩⟩,
   .regular ⟨.polynomial 28,[574, 22, 563],⟨areaIndex (2,4,7),true,(72201/200000)⟩⟩, .regular ⟨.polynomial 88,[81, 65, 563],⟨areaIndex (2,4,9),false,(11207/15625)⟩⟩,
   .regular ⟨.polynomial 89,[570, 25, 561],⟨areaIndex (3,8,9),true,(18357/62500)⟩⟩, .regular ⟨.polynomial 57,[29, 566, 563],⟨areaIndex (4,5,7),true,(303491/1000000)⟩⟩,
   .support 73 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [22, 4] ⟨areaIndex (0,2,5),true,(162689/1000000)⟩, .regular ⟨.polynomial 58,[7],⟨areaIndex (3,4,5),false,(224821/500000)⟩⟩,
   .regular ⟨.polynomial 30,[36],⟨areaIndex (2,3,4),false,(377951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[563, 32, 13, 596, 604, 43, 44],⟨areaIndex (1,2,7),true,(29597/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29597/250000)⟩, ⟨areaIndex (2,3,4),false,(377951/500000)⟩, ⟨areaIndex (3,4,5),false,(224821/500000)⟩,
   ⟨areaIndex (0,2,5),true,(162689/1000000)⟩, ⟨areaIndex (4,5,7),true,(303491/1000000)⟩, ⟨areaIndex (3,8,9),true,(18357/62500)⟩,
   ⟨areaIndex (2,4,9),false,(11207/15625)⟩, ⟨areaIndex (2,4,7),true,(72201/200000)⟩, ⟨areaIndex (2,5,7),false,(87333/200000)⟩,
   ⟨areaIndex (2,3,8),true,(10109/25000)⟩, ⟨areaIndex (2,3,5),true,(275179/500000)⟩, ⟨areaIndex (1,4,7),true,(16757/40000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[564, 33, 14, 597, 48, 13],⟨areaIndex (1,3,7),true,(131357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[565, 34, 15, 598, 44, 586],⟨areaIndex (2,3,7),true,(27953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[71, 578, 24, 599, 605, 562, 65],⟨areaIndex (1,4,7),false,(67051/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[72, 579, 25, 600, 602, 4, 64],⟨areaIndex (2,4,7),false,(202733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[73, 580, 26, 601, 22, 33],⟨areaIndex (3,4,7),true,(96689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[74, 581, 27, 602, 28, 10],⟨areaIndex (3,7,9),true,(55071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 1, 13, 4, 9, 23, 601],⟨areaIndex (0,5,7),true,(72701/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[8, 2, 14, 5, 8],⟨areaIndex (2,3,7),false,(201519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 3, 15, 6, 529, 10],⟨areaIndex (4,5,7),false,(329757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 38, 591, 18, 52, 573],⟨areaIndex (0,3,8),false,(111681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 39, 592, 19, 54, 570],⟨areaIndex (1,3,8),false,(5137/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 40, 593, 20, 12],⟨areaIndex (2,3,8),false,(117381/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(117381/250000)⟩, ⟨areaIndex (1,3,8),false,(5137/10000)⟩, ⟨areaIndex (0,3,8),false,(111681/250000)⟩,
   ⟨areaIndex (4,5,7),false,(329757/1000000)⟩, ⟨areaIndex (2,3,7),false,(201519/1000000)⟩, ⟨areaIndex (0,5,7),true,(72701/250000)⟩,
   ⟨areaIndex (3,7,9),true,(55071/500000)⟩, ⟨areaIndex (3,4,7),true,(96689/500000)⟩, ⟨areaIndex (2,4,7),false,(202733/500000)⟩,
   ⟨areaIndex (1,4,7),false,(67051/125000)⟩, ⟨areaIndex (2,3,7),true,(27953/200000)⟩, ⟨areaIndex (1,3,7),true,(131357/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[0, 588, 42, 10, 55, 2],⟨areaIndex (0,3,7),false,(27797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[1, 589, 43, 11, 57, 2],⟨areaIndex (1,3,7),false,(19767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, false⟩,[2, 590, 44, 12, 599, 43],⟨areaIndex (3,4,7),true,(97513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[11, 586, 45, 597, 58, 579, 2],⟨areaIndex (0,3,8),false,(209721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[12, 587, 46, 598, 615, 30],⟨areaIndex (0,4,8),true,(37087/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[13, 588, 47, 599, 61, 577, 3],⟨areaIndex (1,3,8),false,(492239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,4, true⟩,[14, 589, 48, 600, 63, 29],⟨areaIndex (1,4,8),true,(35907/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,3, true⟩,[15, 590, 49, 601, 20, 11],⟨areaIndex (2,3,8),false,(56921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[16, 591, 50, 602, 605, 5],⟨areaIndex (3,4,8),true,(25489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[17, 592, 51, 603, 59, 25],⟨areaIndex (4,5,8),true,(62799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[575, 592, 16, 7, 65, 621, 46],⟨areaIndex (0,2,7),true,(216229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[14, 591, 594, 1, 37, 16],⟨areaIndex (0,7,8),true,(214579/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(214579/1000000)⟩, ⟨areaIndex (0,2,7),true,(216229/1000000)⟩, ⟨areaIndex (4,5,8),true,(62799/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25489/125000)⟩, ⟨areaIndex (2,3,8),false,(56921/125000)⟩, ⟨areaIndex (1,4,8),true,(35907/250000)⟩,
   ⟨areaIndex (1,3,8),false,(492239/1000000)⟩, ⟨areaIndex (0,4,8),true,(37087/200000)⟩, ⟨areaIndex (0,3,8),false,(209721/500000)⟩,
   ⟨areaIndex (3,4,7),true,(97513/500000)⟩, ⟨areaIndex (1,3,7),false,(19767/100000)⟩, ⟨areaIndex (0,3,7),false,(27797/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[15, 592, 595, 2, 37, 36, 23],⟨areaIndex (1,3,8),true,(51831/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[16, 593, 596, 3, 610, 35, 23],⟨areaIndex (2,3,8),true,(411871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[17, 594, 597, 4, 33, 53],⟨areaIndex (2,7,8),true,(192343/1000000)⟩⟩, .regular ⟨.polynomial 46,[43, 10, 6],⟨areaIndex (0,3,4),true,(779037/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[625, 4, 604],⟨areaIndex (0,3,8),true,(400579/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 626, 605],⟨areaIndex (0,7,8),false,(116721/500000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 6, 601],⟨areaIndex (0,4,7),true,(246507/500000)⟩⟩, .regular ⟨.polynomial 90,[6, 12, 10],⟨areaIndex (1,3,4),true,(190547/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 614, 11],⟨areaIndex (2,3,4),true,(708783/1000000)⟩⟩, .regular ⟨.polynomial 77,[31, 6, 609],⟨areaIndex (2,3,8),true,(106277/250000)⟩⟩,
   .regular ⟨.polynomial 77,[14, 7, 610],⟨areaIndex (2,3,7),false,(6801/40000)⟩⟩, .regular ⟨.polynomial 33,[617, 8, 606],⟨areaIndex (2,4,7),true,(378343/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(378343/1000000)⟩, ⟨areaIndex (2,3,7),false,(6801/40000)⟩, ⟨areaIndex (2,3,8),true,(106277/250000)⟩,
   ⟨areaIndex (2,3,4),true,(708783/1000000)⟩, ⟨areaIndex (1,3,4),true,(190547/250000)⟩, ⟨areaIndex (0,4,7),true,(246507/500000)⟩,
   ⟨areaIndex (0,7,8),false,(116721/500000)⟩, ⟨areaIndex (0,3,8),true,(400579/1000000)⟩, ⟨areaIndex (0,3,4),true,(779037/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(192343/1000000)⟩, ⟨areaIndex (2,3,8),true,(411871/1000000)⟩, ⟨areaIndex (1,3,8),true,(51831/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 47,[641, 8, 639, 79, 73],⟨areaIndex (0,1,3),true,(46807/200000)⟩⟩, .regular ⟨.polynomial 91,[642, 6, 640, 14, 74],⟨areaIndex (0,1,7),true,(2521/15625)⟩⟩,
   .regular ⟨.polynomial 92,[640, 7, 0, 633, 53],⟨areaIndex (0,1,4),true,(141017/1000000)⟩⟩, .regular ⟨.polynomial 4,[644, 7, 0, 83, 60],⟨areaIndex (1,2,4),true,(4469/20000)⟩⟩,
   .regular ⟨.polynomial 93,[0, 65, 631, 8, 599],⟨areaIndex (1,2,3),true,(120637/1000000)⟩⟩, .regular ⟨.polynomial 64,[646, 8, 640, 0, 61],⟨areaIndex (1,2,4),true,(235759/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 626, 633, 9, 48],⟨areaIndex (1,2,3),true,(122471/1000000)⟩⟩, .regular ⟨.polynomial 94,[6, 9, 14, 0, 25],⟨areaIndex (0,2,3),true,(301783/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[608, 9, 641, 11, 0],⟨areaIndex (3,4,7),false,(124283/500000)⟩⟩, .regular ⟨.polynomial 95,[7, 9, 14, 45, 42],⟨areaIndex (0,2,7),true,(22261/100000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 622, 643, 19, 11],⟨areaIndex (0,7,8),true,(22697/100000)⟩⟩, .regular ⟨.polynomial 96,[17, 12, 1, 623, 644],⟨areaIndex (2,7,8),false,(8167/40000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(8167/40000)⟩, ⟨areaIndex (0,7,8),true,(22697/100000)⟩, ⟨areaIndex (0,2,7),true,(22261/100000)⟩,
   ⟨areaIndex (3,4,7),false,(124283/500000)⟩, ⟨areaIndex (0,2,3),true,(301783/1000000)⟩, ⟨areaIndex (1,2,3),true,(122471/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(235759/1000000)⟩, ⟨areaIndex (1,2,3),true,(120637/1000000)⟩, ⟨areaIndex (1,2,4),true,(4469/20000)⟩,
   ⟨areaIndex (0,1,4),true,(141017/1000000)⟩, ⟨areaIndex (0,1,7),true,(2521/15625)⟩, ⟨areaIndex (0,1,3),true,(46807/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 97,[2, 619, 1, 12, 0],⟨areaIndex (0,4,7),true,(521979/1000000)⟩⟩, .regular ⟨.polynomial 81,[646, 620, 0, 625, 4],⟨areaIndex (0,7,8),true,(230091/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[20, 5, 647, 621, 1],⟨areaIndex (3,7,8),false,(23649/250000)⟩⟩, .regular ⟨.polynomial 98,[648, 619, 1, 628, 0],⟨areaIndex (0,5,7),true,(317639/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[3, 620, 0, 623, 43],⟨areaIndex (0,7,8),true,(236793/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(236793/1000000)⟩, ⟨areaIndex (0,5,7),true,(317639/1000000)⟩, ⟨areaIndex (3,7,8),false,(23649/250000)⟩,
   ⟨areaIndex (0,7,8),true,(230091/1000000)⟩, ⟨areaIndex (0,4,7),true,(521979/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  exact false_of_endpoints (l := 0) (u := 23)
    (index := areaIndex (0,7,8)) (low := (236793/1000000))
    (high := (116721/500000)) hb51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmmStage1
