module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308579/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((462923/1000000),(788577/1000000)), ((64577/250000),(117717/200000)), ((21133/200000),(278599/500000)), ((42643/100000),(223627/250000)), ((770287/1000000),(1)), ((119863/1000000),(265693/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(23571760559/62500000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(808500309/1000000000)⟩,
   ⟨areaIndex (3,4,9),false,(161356206177/500000000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(150674551677/500000000000)⟩, ⟨areaIndex (1,4,9),false,(832999510431/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(271184137951/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(140616118537/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(415672777243/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(8133944681/62500000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(308579/500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(167000489569/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (23571760559/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (808500309/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (161356206177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (150674551677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (832999510431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (271184137951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (140616118537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (415672777243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (8133944681/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (308579/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (167000489569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 4 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 1 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 2 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 4 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,4,5,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,7,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 30, 20],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 17],⟨areaIndex (4,5,7),false,(7957/12500)⟩⟩,
   .regular ⟨.polynomial 2,[3, 22, 17],⟨areaIndex (4,8,9),false,(7957/12500)⟩⟩, .regular ⟨.polynomial 3,[36, 32, 35, 33, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 23, 35, 25, 9],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 38, 55, 51, 13],⟨areaIndex (0,2,5),true,(114399/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 23, 2, 26, 4],⟨areaIndex (2,5,8),true,(29191/250000)⟩⟩, .regular ⟨.polynomial 7,[27, 23, 26, 24, 5],⟨areaIndex (5,8,9),true,(57489/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 22, 3, 25, 8],⟨areaIndex (4,7,8),true,(23527/250000)⟩⟩, .regular ⟨.polynomial 9,[53, 28, 47, 40, 16],⟨areaIndex (2,5,9),true,(107757/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 24, 5, 2, 7],⟨areaIndex (5,7,9),true,(119931/1000000)⟩⟩, .regular ⟨.polynomial 11,[32, 62, 0, 63, 6, 5, 12],⟨areaIndex (0,2,7),true,(67901/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(67901/500000)⟩, ⟨areaIndex (5,7,9),true,(119931/1000000)⟩, ⟨areaIndex (2,5,9),true,(107757/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23527/250000)⟩, ⟨areaIndex (5,8,9),true,(57489/500000)⟩, ⟨areaIndex (2,5,8),true,(29191/250000)⟩,
   ⟨areaIndex (0,2,5),true,(114399/1000000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(7957/12500)⟩, ⟨areaIndex (4,5,7),false,(7957/12500)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 53, 44, 69, 0, 55, 22],⟨areaIndex (0,4,7),true,(17193/125000)⟩⟩, .regular ⟨.polynomial 13,[70, 45, 54, 65, 67, 50, 22],⟨areaIndex (0,3,7),true,(13587/125000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 46, 53, 51, 55, 47, 23],⟨areaIndex (3,5,7),true,(44323/250000)⟩⟩, .regular ⟨.polynomial 15,[32, 46, 29, 48, 7, 47, 14],⟨areaIndex (5,7,9),true,(30149/250000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 0, 41, 54, 57, 35, 18],⟨areaIndex (1,4,7),true,(135333/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 31, 7, 8, 48, 34, 18],⟨areaIndex (2,7,8),true,(101307/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 2, 68, 46, 12, 13, 23],⟨areaIndex (0,7,9),true,(15897/125000)⟩⟩, .regular ⟨.polynomial 19,[52, 33, 40, 46, 51, 11, 16],⟨areaIndex (2,5,7),true,(158951/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 1, 42],⟨areaIndex (0,3,9),true,(41109/125000)⟩⟩, .regular ⟨.polynomial 21,[66, 4, 53],⟨areaIndex (1,2,4),true,(321333/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 4, 13],⟨areaIndex (2,4,8),true,(57683/200000)⟩⟩, .regular ⟨.polynomial 23,[27, 46, 42],⟨areaIndex (3,5,9),true,(393061/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(393061/1000000)⟩, ⟨areaIndex (2,4,8),true,(57683/200000)⟩, ⟨areaIndex (1,2,4),true,(321333/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(41109/125000)⟩, ⟨areaIndex (2,5,7),true,(158951/1000000)⟩, ⟨areaIndex (0,7,9),true,(15897/125000)⟩,
   ⟨areaIndex (2,7,8),true,(101307/1000000)⟩, ⟨areaIndex (1,4,7),true,(135333/1000000)⟩, ⟨areaIndex (5,7,9),true,(30149/250000)⟩,
   ⟨areaIndex (3,5,7),true,(44323/250000)⟩, ⟨areaIndex (0,3,7),true,(13587/125000)⟩, ⟨areaIndex (0,4,7),true,(17193/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44, 15, 41],⟨areaIndex (4,5,7),true,(70027/250000)⟩⟩, .regular ⟨.polynomial 25,[26, 20, 9],⟨areaIndex (4,5,7),false,(14983/25000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 21, 40],⟨areaIndex (4,8,9),true,(36219/125000)⟩⟩, .regular ⟨.polynomial 27,[74],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[78],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 29,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[43, 62, 17, 18, 9, 64, 53],⟨areaIndex (3,7,9),true,(58941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[43, 0, 12, 17, 80, 55, 4],⟨areaIndex (4,7,8),true,(120169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 52, 80, 81, 18, 57, 17],⟨areaIndex (3,7,8),true,(13123/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[3, 18, 13, 68, 91, 90, 88],⟨areaIndex (0,1,7),true,(106713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 9, 14, 66, 68, 57, 10],⟨areaIndex (3,7,9),true,(62327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[40, 10, 15, 67, 66, 54],⟨areaIndex (4,7,9),true,(102761/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(102761/1000000)⟩, ⟨areaIndex (3,7,9),true,(62327/500000)⟩, ⟨areaIndex (0,1,7),true,(106713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13123/125000)⟩, ⟨areaIndex (4,7,8),true,(120169/1000000)⟩, ⟨areaIndex (3,7,9),true,(58941/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(36219/125000)⟩, ⟨areaIndex (4,5,7),false,(14983/25000)⟩, ⟨areaIndex (4,5,7),true,(70027/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[41, 56, 29, 13, 42, 39, 38],⟨areaIndex (3,8,9),false,(345329/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 51, 2, 4, 73, 30, 27],⟨areaIndex (2,5,7),true,(176481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 55, 6, 58, 94, 93, 4],⟨areaIndex (0,1,8),true,(106611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[13, 56, 7, 59, 72, 1],⟨areaIndex (2,5,8),true,(135077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[14, 57, 8, 60, 59, 24],⟨areaIndex (5,8,9),true,(25281/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[42, 25, 5, 16, 19, 13, 85],⟨areaIndex (1,2,7),true,(9357/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[43, 1, 15, 62, 47, 73],⟨areaIndex (2,4,8),false,(158979/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[44, 2, 16, 63, 44],⟨areaIndex (4,8,9),false,(120631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,1, false⟩,[0, 58, 8, 12, 100, 5, 97],⟨areaIndex (0,1,7),true,(106729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 59, 9, 13, 78, 5, 35],⟨areaIndex (2,5,7),true,(202803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[2, 60, 10, 14, 65, 5],⟨areaIndex (5,7,9),true,(128543/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 64],⟨areaIndex (2,4,5),true,(701157/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701157/1000000)⟩, ⟨areaIndex (5,7,9),true,(128543/1000000)⟩, ⟨areaIndex (2,5,7),true,(202803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(106729/1000000)⟩, ⟨areaIndex (4,8,9),false,(120631/200000)⟩, ⟨areaIndex (2,4,8),false,(158979/250000)⟩,
   ⟨areaIndex (1,2,7),true,(9357/62500)⟩, ⟨areaIndex (5,8,9),true,(25281/200000)⟩, ⟨areaIndex (2,5,8),true,(135077/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(106611/1000000)⟩, ⟨areaIndex (2,5,7),true,(176481/1000000)⟩, ⟨areaIndex (3,8,9),false,(345329/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[6, 89, 83],⟨areaIndex (1,2,3),true,(10491/31250)⟩⟩, .regular ⟨.polynomial 32,[54, 81, 3],⟨areaIndex (4,5,7),false,(292887/500000)⟩⟩,
   .regular ⟨.polynomial 33,[70, 18, 67],⟨areaIndex (4,5,7),true,(306169/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 85, 95, 87, 61],⟨areaIndex (2,5,9),true,(118603/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[84, 71, 83, 1, 57],⟨areaIndex (4,7,9),true,(10551/100000)⟩⟩, .regular ⟨.polynomial 35,[25, 2, 93, 7, 58],⟨areaIndex (1,5,7),true,(192519/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 73, 94, 2, 59],⟨areaIndex (1,5,9),true,(137779/500000)⟩⟩, .regular ⟨.polynomial 7,[75, 8, 74, 72, 5],⟨areaIndex (5,8,9),true,(13059/100000)⟩⟩,
   .regular ⟨.polynomial 37,[90, 75, 4, 79, 58],⟨areaIndex (2,4,9),true,(93471/1000000)⟩⟩, .regular ⟨.polynomial 13,[114, 89, 98, 109, 12, 94, 66],⟨areaIndex (0,3,7),true,(110791/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[100, 90, 4, 95, 99, 10, 67],⟨areaIndex (3,5,7),true,(23259/125000)⟩⟩, .regular ⟨.polynomial 15,[76, 2, 73, 11, 3, 91, 16],⟨areaIndex (5,7,9),true,(135309/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(135309/1000000)⟩, ⟨areaIndex (3,5,7),true,(23259/125000)⟩, ⟨areaIndex (0,3,7),true,(110791/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93471/1000000)⟩, ⟨areaIndex (5,8,9),true,(13059/100000)⟩, ⟨areaIndex (1,5,9),true,(137779/500000)⟩,
   ⟨areaIndex (1,5,7),true,(192519/1000000)⟩, ⟨areaIndex (4,7,9),true,(10551/100000)⟩, ⟨areaIndex (2,5,9),true,(118603/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(306169/1000000)⟩, ⟨areaIndex (4,5,7),false,(292887/500000)⟩, ⟨areaIndex (1,2,3),true,(10491/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[103, 0, 85, 5, 101, 79, 62],⟨areaIndex (1,4,7),true,(69401/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 75, 9, 29, 4, 78, 62],⟨areaIndex (2,7,8),true,(3349/31250)⟩⟩,
   .regular ⟨.polynomial 18,[114, 2, 112, 90, 33, 9, 67],⟨areaIndex (0,7,9),true,(39387/250000)⟩⟩, .regular ⟨.polynomial 38,[4, 28, 3],⟨areaIndex (3,5,9),true,(89207/200000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 11, 4],⟨areaIndex (4,5,7),false,(581741/1000000)⟩⟩, .regular ⟨.polynomial 26,[33, 12, 79],⟨areaIndex (4,8,9),true,(318679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(10491/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[79, 32, 4, 9, 116, 91, 1],⟨areaIndex (4,7,8),true,(31191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[73, 17, 22, 100, 102, 91, 4],⟨areaIndex (3,7,9),true,(65121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[74, 18, 23, 101, 12, 88],⟨areaIndex (4,7,9),true,(52837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[72, 10, 1, 11, 21, 3, 114],⟨areaIndex (1,2,7),true,(86359/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 88, 3, 91, 23, 25],⟨areaIndex (2,5,8),true,(144511/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(144511/1000000)⟩, ⟨areaIndex (1,2,7),true,(86359/500000)⟩, ⟨areaIndex (4,7,9),true,(52837/500000)⟩,
   ⟨areaIndex (3,7,9),true,(65121/500000)⟩, ⟨areaIndex (4,7,8),true,(31191/250000)⟩, ⟨areaIndex (1,2,5),true,(10491/31250)⟩,
   ⟨areaIndex (4,8,9),true,(318679/1000000)⟩, ⟨areaIndex (4,5,7),false,(581741/1000000)⟩, ⟨areaIndex (3,5,9),true,(89207/200000)⟩,
   ⟨areaIndex (0,7,9),true,(39387/250000)⟩, ⟨areaIndex (2,7,8),true,(3349/31250)⟩, ⟨areaIndex (1,4,7),true,(69401/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[7, 89, 4, 92, 91, 12],⟨areaIndex (5,8,9),true,(132577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[74, 0, 7, 93, 78, 16],⟨areaIndex (2,4,8),false,(9832/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[75, 1, 8, 94, 75],⟨areaIndex (4,8,9),false,(596983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 89, 5, 7, 27, 3, 23],⟨areaIndex (2,5,7),true,(213941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 93],⟨areaIndex (2,4,5),true,(353509/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 118, 112],⟨areaIndex (1,2,3),true,(179359/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 17, 110],⟨areaIndex (1,2,4),true,(10113/25000)⟩⟩, .regular ⟨.polynomial 32,[84, 111, 3],⟨areaIndex (4,5,7),false,(143659/250000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 18, 12],⟨areaIndex (2,4,8),true,(81233/250000)⟩⟩, .regular ⟨.polynomial 33,[101, 13, 98],⟨areaIndex (4,5,7),true,(77691/250000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 116, 126, 118, 92],⟨areaIndex (2,5,9),true,(126203/1000000)⟩⟩, .regular ⟨.polynomial 41,[139, 2, 132, 4, 96],⟨areaIndex (1,4,8),true,(104227/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(104227/1000000)⟩, ⟨areaIndex (2,5,9),true,(126203/1000000)⟩, ⟨areaIndex (4,5,7),true,(77691/250000)⟩,
   ⟨areaIndex (2,4,8),true,(81233/250000)⟩, ⟨areaIndex (4,5,7),false,(143659/250000)⟩, ⟨areaIndex (1,2,4),true,(10113/25000)⟩,
   ⟨areaIndex (1,2,3),true,(179359/500000)⟩, ⟨areaIndex (2,4,5),true,(353509/500000)⟩, ⟨areaIndex (2,5,7),true,(213941/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(596983/1000000)⟩, ⟨areaIndex (2,4,8),false,(9832/15625)⟩, ⟨areaIndex (5,8,9),true,(132577/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[116, 103, 27, 2, 89],⟨areaIndex (4,7,9),true,(106161/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 3, 125, 9, 90],⟨areaIndex (1,5,7),true,(13701/62500)⟩⟩,
   .regular ⟨.polynomial 6,[9, 103, 10, 106, 6],⟨areaIndex (2,5,8),true,(149049/1000000)⟩⟩, .regular ⟨.polynomial 7,[107, 27, 106, 104, 7],⟨areaIndex (5,8,9),true,(16777/125000)⟩⟩,
   .regular ⟨.polynomial 37,[122, 107, 5, 111, 90],⟨areaIndex (2,4,9),true,(47173/500000)⟩⟩, .regular ⟨.polynomial 14,[131, 121, 3, 126, 130, 12, 98],⟨areaIndex (3,5,7),true,(190849/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 1, 104, 13, 2, 122, 16],⟨areaIndex (5,7,9),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 42,[134, 15, 116, 24, 132, 14, 61],⟨areaIndex (1,4,7),true,(145361/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 106, 9, 24, 3, 109, 93],⟨areaIndex (2,7,8),true,(21949/200000)⟩⟩, .regular ⟨.polynomial 22,[125, 0, 25],⟨areaIndex (2,4,8),true,(327509/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 25, 3],⟨areaIndex (3,5,9),true,(91873/200000)⟩⟩, .regular ⟨.polynomial 26,[27, 10, 109],⟨areaIndex (4,8,9),true,(12957/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(12957/40000)⟩, ⟨areaIndex (3,5,9),true,(91873/200000)⟩, ⟨areaIndex (2,4,8),true,(327509/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21949/200000)⟩, ⟨areaIndex (1,4,7),true,(145361/1000000)⟩, ⟨areaIndex (5,7,9),true,(69137/500000)⟩,
   ⟨areaIndex (3,5,7),true,(190849/1000000)⟩, ⟨areaIndex (2,4,9),true,(47173/500000)⟩, ⟨areaIndex (5,8,9),true,(16777/125000)⟩,
   ⟨areaIndex (2,5,8),true,(149049/1000000)⟩, ⟨areaIndex (1,5,7),true,(13701/62500)⟩, ⟨areaIndex (4,7,9),true,(106161/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[18],⟨areaIndex (1,2,5),true,(179359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[107, 132, 138, 26, 13, 3, 121],⟨areaIndex (4,7,8),true,(12593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[103, 16, 22, 130, 132, 121, 3],⟨areaIndex (3,7,9),true,(2057/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[104, 17, 23, 131, 10, 118],⟨areaIndex (4,7,9),true,(106469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 9, 1, 10, 22, 3, 144],⟨areaIndex (1,2,7),true,(181711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[21, 118, 3, 121, 120, 10],⟨areaIndex (5,8,9),true,(16837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[103, 0, 6, 122, 107, 13],⟨areaIndex (2,4,8),false,(313439/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[104, 1, 7, 123, 104],⟨areaIndex (4,8,9),false,(37179/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 118, 4, 6, 27, 17, 21],⟨areaIndex (2,5,7),true,(44219/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 122],⟨areaIndex (2,4,5),true,(141919/200000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 14, 138],⟨areaIndex (1,2,4),true,(52509/125000)⟩⟩, .regular ⟨.polynomial 32,[112, 139, 2],⟨areaIndex (4,5,7),false,(283741/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(283741/500000)⟩, ⟨areaIndex (1,2,4),true,(52509/125000)⟩, ⟨areaIndex (2,4,5),true,(141919/200000)⟩,
   ⟨areaIndex (2,5,7),true,(44219/200000)⟩, ⟨areaIndex (4,8,9),false,(37179/62500)⟩, ⟨areaIndex (2,4,8),false,(313439/500000)⟩,
   ⟨areaIndex (5,8,9),true,(16837/125000)⟩, ⟨areaIndex (1,2,7),true,(181711/1000000)⟩, ⟨areaIndex (4,7,9),true,(106469/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2057/15625)⟩, ⟨areaIndex (4,7,8),true,(12593/100000)⟩, ⟨areaIndex (1,2,5),true,(179359/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[140, 15, 10],⟨areaIndex (2,4,8),true,(13147/40000)⟩⟩, .regular ⟨.polynomial 33,[129, 11, 126],⟨areaIndex (4,5,7),true,(31193/100000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 144, 154, 146, 120],⟨areaIndex (2,5,9),true,(25857/200000)⟩⟩, .regular ⟨.polynomial 43,[148, 6, 147, 143, 116],⟨areaIndex (2,3,7),true,(46817/500000)⟩⟩,
   .regular ⟨.polynomial 41,[168, 3, 161, 5, 125],⟨areaIndex (1,4,8),true,(6661/62500)⟩⟩, .regular ⟨.polynomial 4,[145, 132, 24, 3, 118],⟨areaIndex (4,7,9),true,(53297/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 4, 154, 9, 119],⟨areaIndex (1,5,7),true,(115587/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 132, 10, 135, 7],⟨areaIndex (2,5,8),true,(152523/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[136, 25, 135, 133, 8],⟨areaIndex (5,8,9),true,(68197/500000)⟩⟩, .regular ⟨.polynomial 37,[151, 136, 6, 140, 119],⟨areaIndex (2,4,9),true,(947/10000)⟩⟩,
   .regular ⟨.polynomial 14,[160, 150, 3, 155, 159, 12, 127],⟨areaIndex (3,5,7),true,(192983/1000000)⟩⟩, .regular ⟨.polynomial 15,[136, 1, 133, 13, 2, 151, 16],⟨areaIndex (5,7,9),true,(27911/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(27911/200000)⟩, ⟨areaIndex (3,5,7),true,(192983/1000000)⟩, ⟨areaIndex (2,4,9),true,(947/10000)⟩,
   ⟨areaIndex (5,8,9),true,(68197/500000)⟩, ⟨areaIndex (2,5,8),true,(152523/1000000)⟩, ⟨areaIndex (1,5,7),true,(115587/500000)⟩,
   ⟨areaIndex (4,7,9),true,(53297/500000)⟩, ⟨areaIndex (1,4,8),true,(6661/62500)⟩, ⟨areaIndex (2,3,7),true,(46817/500000)⟩,
   ⟨areaIndex (2,5,9),true,(25857/200000)⟩, ⟨areaIndex (4,5,7),true,(31193/100000)⟩, ⟨areaIndex (2,4,8),true,(13147/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[163, 15, 145, 23, 161, 14, 90],⟨areaIndex (1,4,7),true,(14927/100000)⟩⟩, .regular ⟨.polynomial 17,[15, 135, 10, 23, 3, 138, 122],⟨areaIndex (2,7,8),true,(110727/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 163, 10],⟨areaIndex (1,2,3),true,(73669/200000)⟩⟩, .regular ⟨.polynomial 22,[155, 1, 25],⟨areaIndex (2,4,8),true,(329657/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(232093/500000)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 139],⟨areaIndex (4,8,9),true,(81381/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(73669/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[137, 15, 168, 26, 14, 3, 151],⟨areaIndex (4,7,8),true,(25309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[133, 18, 23, 160, 162, 151, 3],⟨areaIndex (3,7,9),true,(132157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[134, 19, 24, 161, 11, 148],⟨areaIndex (4,7,9),true,(106719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[132, 10, 1, 11, 7, 3, 174],⟨areaIndex (1,2,7),true,(92767/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 148, 3, 151, 150, 11],⟨areaIndex (5,8,9),true,(34151/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(34151/250000)⟩, ⟨areaIndex (1,2,7),true,(92767/500000)⟩, ⟨areaIndex (4,7,9),true,(106719/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132157/1000000)⟩, ⟨areaIndex (4,7,8),true,(25309/200000)⟩, ⟨areaIndex (1,2,5),true,(73669/200000)⟩,
   ⟨areaIndex (4,8,9),true,(81381/250000)⟩, ⟨areaIndex (3,5,9),true,(232093/500000)⟩, ⟨areaIndex (2,4,8),true,(329657/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(73669/200000)⟩, ⟨areaIndex (2,7,8),true,(110727/1000000)⟩, ⟨areaIndex (1,4,7),true,(14927/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[133, 0, 6, 152, 137, 14],⟨areaIndex (2,4,8),false,(624793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[134, 1, 7, 153, 134],⟨areaIndex (4,8,9),false,(148239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 148, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(224483/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 152],⟨areaIndex (2,4,5),true,(710577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 168],⟨areaIndex (1,2,4),true,(106951/250000)⟩⟩, .regular ⟨.polynomial 32,[142, 169, 2],⟨areaIndex (4,5,7),false,(282047/500000)⟩⟩,
   .regular ⟨.polynomial 40,[170, 16, 10],⟨areaIndex (2,4,8),true,(10321/31250)⟩⟩, .regular ⟨.polynomial 33,[159, 11, 156],⟨areaIndex (4,5,7),true,(62509/200000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 174, 184, 176, 150],⟨areaIndex (2,5,9),true,(8161/62500)⟩⟩, .regular ⟨.polynomial 43,[178, 6, 177, 173, 146],⟨areaIndex (2,3,7),true,(9409/100000)⟩⟩,
   .regular ⟨.polynomial 41,[198, 3, 191, 5, 155],⟨areaIndex (1,4,8),true,(53847/500000)⟩⟩, .regular ⟨.polynomial 4,[175, 162, 25, 3, 148],⟨areaIndex (4,7,9),true,(21357/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21357/200000)⟩, ⟨areaIndex (1,4,8),true,(53847/500000)⟩, ⟨areaIndex (2,3,7),true,(9409/100000)⟩,
   ⟨areaIndex (2,5,9),true,(8161/62500)⟩, ⟨areaIndex (4,5,7),true,(62509/200000)⟩, ⟨areaIndex (2,4,8),true,(10321/31250)⟩,
   ⟨areaIndex (4,5,7),false,(282047/500000)⟩, ⟨areaIndex (1,2,4),true,(106951/250000)⟩, ⟨areaIndex (2,4,5),true,(710577/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(224483/1000000)⟩, ⟨areaIndex (4,8,9),false,(148239/250000)⟩, ⟨areaIndex (2,4,8),false,(624793/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[17, 4, 184, 9, 149],⟨areaIndex (1,5,7),true,(47287/200000)⟩⟩, .regular ⟨.polynomial 6,[9, 162, 10, 165, 7],⟨areaIndex (2,5,8),true,(154159/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[166, 26, 165, 163, 8],⟨areaIndex (5,8,9),true,(8589/62500)⟩⟩, .regular ⟨.polynomial 37,[181, 166, 6, 170, 149],⟨areaIndex (2,4,9),true,(94849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[190, 180, 3, 185, 189, 12, 157],⟨areaIndex (3,5,7),true,(12119/62500)⟩⟩, .regular ⟨.polynomial 15,[166, 1, 163, 13, 2, 181, 16],⟨areaIndex (5,7,9),true,(70171/500000)⟩⟩,
   .regular ⟨.polynomial 42,[193, 15, 175, 23, 191, 14, 120],⟨areaIndex (1,4,7),true,(75483/500000)⟩⟩, .regular ⟨.polynomial 17,[15, 165, 10, 23, 3, 168, 152],⟨areaIndex (2,7,8),true,(2223/20000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 193, 10],⟨areaIndex (1,2,3),true,(23289/62500)⟩⟩, .regular ⟨.polynomial 22,[185, 1, 25],⟨areaIndex (2,4,8),true,(66139/200000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(466403/1000000)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 169],⟨areaIndex (4,8,9),true,(32633/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(32633/100000)⟩, ⟨areaIndex (3,5,9),true,(466403/1000000)⟩, ⟨areaIndex (2,4,8),true,(66139/200000)⟩,
   ⟨areaIndex (1,2,3),true,(23289/62500)⟩, ⟨areaIndex (2,7,8),true,(2223/20000)⟩, ⟨areaIndex (1,4,7),true,(75483/500000)⟩,
   ⟨areaIndex (5,7,9),true,(70171/500000)⟩, ⟨areaIndex (3,5,7),true,(12119/62500)⟩, ⟨areaIndex (2,4,9),true,(94849/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(8589/62500)⟩, ⟨areaIndex (2,5,8),true,(154159/1000000)⟩, ⟨areaIndex (1,5,7),true,(47287/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(23289/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[167, 15, 198, 26, 14, 3, 181],⟨areaIndex (4,7,8),true,(31711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[163, 18, 23, 190, 192, 181, 3],⟨areaIndex (3,7,9),true,(132391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[164, 19, 24, 191, 11, 178],⟨areaIndex (4,7,9),true,(53419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[162, 10, 1, 11, 7, 3, 204],⟨areaIndex (1,2,7),true,(93663/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 178, 3, 181, 180, 11],⟨areaIndex (5,8,9),true,(68777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[163, 0, 6, 182, 167, 14],⟨areaIndex (2,4,8),false,(311879/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[164, 1, 7, 183, 164],⟨areaIndex (4,8,9),false,(296003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 178, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(112973/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 182],⟨areaIndex (2,4,5),true,(711/1000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 198],⟨areaIndex (1,2,4),true,(107823/250000)⟩⟩, .regular ⟨.polynomial 32,[172, 199, 2],⟨areaIndex (4,5,7),false,(562631/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(562631/1000000)⟩, ⟨areaIndex (1,2,4),true,(107823/250000)⟩, ⟨areaIndex (2,4,5),true,(711/1000)⟩,
   ⟨areaIndex (2,5,7),true,(112973/500000)⟩, ⟨areaIndex (4,8,9),false,(296003/500000)⟩, ⟨areaIndex (2,4,8),false,(311879/500000)⟩,
   ⟨areaIndex (5,8,9),true,(68777/500000)⟩, ⟨areaIndex (1,2,7),true,(93663/500000)⟩, ⟨areaIndex (4,7,9),true,(53419/500000)⟩,
   ⟨areaIndex (3,7,9),true,(132391/1000000)⟩, ⟨areaIndex (4,7,8),true,(31711/250000)⟩, ⟨areaIndex (1,2,5),true,(23289/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[200, 16, 10],⟨areaIndex (2,4,8),true,(165497/500000)⟩⟩, .regular ⟨.polynomial 33,[189, 11, 186],⟨areaIndex (4,5,7),true,(78211/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 204, 214, 206, 180],⟨areaIndex (2,5,9),true,(131149/1000000)⟩⟩, .regular ⟨.polynomial 43,[208, 6, 207, 203, 176],⟨areaIndex (2,3,7),true,(47143/500000)⟩⟩,
   .regular ⟨.polynomial 41,[228, 3, 221, 5, 185],⟨areaIndex (1,4,8),true,(108199/1000000)⟩⟩, .regular ⟨.polynomial 4,[205, 192, 25, 3, 178],⟨areaIndex (4,7,9),true,(10687/100000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 4, 214, 9, 179],⟨areaIndex (1,5,7),true,(14923/62500)⟩⟩, .regular ⟨.polynomial 6,[9, 192, 10, 195, 7],⟨areaIndex (2,5,8),true,(19359/125000)⟩⟩,
   .regular ⟨.polynomial 7,[196, 26, 195, 193, 8],⟨areaIndex (5,8,9),true,(17239/125000)⟩⟩, .regular ⟨.polynomial 37,[211, 196, 6, 200, 179],⟨areaIndex (2,4,9),true,(18983/200000)⟩⟩,
   .regular ⟨.polynomial 14,[220, 210, 3, 215, 219, 12, 187],⟨areaIndex (3,5,7),true,(19431/100000)⟩⟩, .regular ⟨.polynomial 15,[196, 1, 193, 13, 2, 211, 16],⟨areaIndex (5,7,9),true,(140721/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(140721/1000000)⟩, ⟨areaIndex (3,5,7),true,(19431/100000)⟩, ⟨areaIndex (2,4,9),true,(18983/200000)⟩,
   ⟨areaIndex (5,8,9),true,(17239/125000)⟩, ⟨areaIndex (2,5,8),true,(19359/125000)⟩, ⟨areaIndex (1,5,7),true,(14923/62500)⟩,
   ⟨areaIndex (4,7,9),true,(10687/100000)⟩, ⟨areaIndex (1,4,8),true,(108199/1000000)⟩, ⟨areaIndex (2,3,7),true,(47143/500000)⟩,
   ⟨areaIndex (2,5,9),true,(131149/1000000)⟩, ⟨areaIndex (4,5,7),true,(78211/250000)⟩, ⟨areaIndex (2,4,8),true,(165497/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[223, 15, 205, 23, 221, 14, 150],⟨areaIndex (1,4,7),true,(151711/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 195, 10, 23, 3, 198, 182],⟨areaIndex (2,7,8),true,(55671/500000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 223, 10],⟨areaIndex (1,2,3),true,(93653/250000)⟩⟩, .regular ⟨.polynomial 22,[215, 1, 25],⟨areaIndex (2,4,8),true,(165593/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(233711/500000)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 199],⟨areaIndex (4,8,9),true,(163357/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(93653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[197, 15, 228, 26, 14, 3, 211],⟨areaIndex (4,7,8),true,(126983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[193, 18, 23, 220, 222, 211, 3],⟨areaIndex (3,7,9),true,(66249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[194, 19, 24, 221, 11, 208],⟨areaIndex (4,7,9),true,(53447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[192, 10, 1, 11, 7, 3, 234],⟨areaIndex (1,2,7),true,(94083/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 208, 3, 211, 210, 11],⟨areaIndex (5,8,9),true,(5519/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(5519/40000)⟩, ⟨areaIndex (1,2,7),true,(94083/500000)⟩, ⟨areaIndex (4,7,9),true,(53447/500000)⟩,
   ⟨areaIndex (3,7,9),true,(66249/500000)⟩, ⟨areaIndex (4,7,8),true,(126983/1000000)⟩, ⟨areaIndex (1,2,5),true,(93653/250000)⟩,
   ⟨areaIndex (4,8,9),true,(163357/500000)⟩, ⟨areaIndex (3,5,9),true,(233711/500000)⟩, ⟨areaIndex (2,4,8),true,(165593/500000)⟩,
   ⟨areaIndex (1,2,3),true,(93653/250000)⟩, ⟨areaIndex (2,7,8),true,(55671/500000)⟩, ⟨areaIndex (1,4,7),true,(151711/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[193, 0, 6, 212, 197, 14],⟨areaIndex (2,4,8),false,(623299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[194, 1, 7, 213, 194],⟨areaIndex (4,8,9),false,(118317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 208, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(22659/100000)⟩⟩, .regular ⟨.polynomial 30,[13, 212],⟨areaIndex (2,4,5),true,(88899/125000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 228],⟨areaIndex (1,2,4),true,(432877/1000000)⟩⟩, .regular ⟨.polynomial 32,[202, 229, 2],⟨areaIndex (4,5,7),false,(561987/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 16, 10],⟨areaIndex (2,4,8),true,(13253/40000)⟩⟩, .regular ⟨.polynomial 33,[219, 11, 216],⟨areaIndex (4,5,7),true,(312983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 234, 244, 236, 210],⟨areaIndex (2,5,9),true,(26283/200000)⟩⟩, .regular ⟨.polynomial 43,[238, 6, 237, 233, 206],⟨areaIndex (2,3,7),true,(94373/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[258, 3, 251, 5, 215],⟨areaIndex (1,4,8),true,(108429/1000000)⟩⟩, .regular ⟨.polynomial 4,[235, 222, 25, 3, 208],⟨areaIndex (4,7,9),true,(106909/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(106909/1000000)⟩, ⟨areaIndex (1,4,8),true,(108429/1000000)⟩, ⟨areaIndex (2,3,7),true,(94373/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(26283/200000)⟩, ⟨areaIndex (4,5,7),true,(312983/1000000)⟩, ⟨areaIndex (2,4,8),true,(13253/40000)⟩,
   ⟨areaIndex (4,5,7),false,(561987/1000000)⟩, ⟨areaIndex (1,2,4),true,(432877/1000000)⟩, ⟨areaIndex (2,4,5),true,(88899/125000)⟩,
   ⟨areaIndex (2,5,7),true,(22659/100000)⟩, ⟨areaIndex (4,8,9),false,(118317/200000)⟩, ⟨areaIndex (2,4,8),false,(623299/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[17, 4, 244, 9, 209],⟨areaIndex (1,5,7),true,(59959/250000)⟩⟩, .regular ⟨.polynomial 6,[9, 222, 10, 225, 7],⟨areaIndex (2,5,8),true,(38797/250000)⟩⟩,
   .regular ⟨.polynomial 7,[226, 26, 225, 223, 8],⟨areaIndex (5,8,9),true,(138133/1000000)⟩⟩, .regular ⟨.polynomial 37,[241, 226, 6, 230, 209],⟨areaIndex (2,4,9),true,(18989/200000)⟩⟩,
   .regular ⟨.polynomial 14,[250, 240, 3, 245, 249, 12, 217],⟨areaIndex (3,5,7),true,(3039/15625)⟩⟩, .regular ⟨.polynomial 15,[226, 1, 223, 13, 2, 241, 16],⟨areaIndex (5,7,9),true,(14089/100000)⟩⟩,
   .regular ⟨.polynomial 42,[253, 15, 235, 23, 251, 14, 180],⟨areaIndex (1,4,7),true,(152051/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 225, 10, 23, 3, 228, 212],⟨areaIndex (2,7,8),true,(11143/100000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 253, 10],⟨areaIndex (1,2,3),true,(375539/1000000)⟩⟩, .regular ⟨.polynomial 22,[245, 1, 25],⟨areaIndex (2,4,8),true,(331413/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(116971/250000)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 229],⟨areaIndex (4,8,9),true,(81723/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(81723/250000)⟩, ⟨areaIndex (3,5,9),true,(116971/250000)⟩, ⟨areaIndex (2,4,8),true,(331413/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(375539/1000000)⟩, ⟨areaIndex (2,7,8),true,(11143/100000)⟩, ⟨areaIndex (1,4,7),true,(152051/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14089/100000)⟩, ⟨areaIndex (3,5,7),true,(3039/15625)⟩, ⟨areaIndex (2,4,9),true,(18989/200000)⟩,
   ⟨areaIndex (5,8,9),true,(138133/1000000)⟩, ⟨areaIndex (2,5,8),true,(38797/250000)⟩, ⟨areaIndex (1,5,7),true,(59959/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(375539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[227, 15, 258, 26, 14, 3, 241],⟨areaIndex (4,7,8),true,(63523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[223, 18, 23, 250, 252, 241, 3],⟨areaIndex (3,7,9),true,(132547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[224, 19, 24, 251, 11, 238],⟨areaIndex (4,7,9),true,(106919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[222, 10, 1, 11, 7, 3, 264],⟨areaIndex (1,2,7),true,(37711/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 238, 3, 241, 240, 11],⟨areaIndex (5,8,9),true,(138161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[223, 0, 6, 242, 227, 14],⟨areaIndex (2,4,8),false,(623097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[224, 1, 7, 243, 224],⟨areaIndex (4,8,9),false,(591399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 238, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(45377/200000)⟩⟩, .regular ⟨.polynomial 30,[13, 242],⟨areaIndex (2,4,5),true,(8891/12500)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 258],⟨areaIndex (1,2,4),true,(216803/500000)⟩⟩, .regular ⟨.polynomial 32,[232, 259, 2],⟨areaIndex (4,5,7),false,(140423/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(140423/250000)⟩, ⟨areaIndex (1,2,4),true,(216803/500000)⟩, ⟨areaIndex (2,4,5),true,(8891/12500)⟩,
   ⟨areaIndex (2,5,7),true,(45377/200000)⟩, ⟨areaIndex (4,8,9),false,(591399/1000000)⟩, ⟨areaIndex (2,4,8),false,(623097/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(138161/1000000)⟩, ⟨areaIndex (1,2,7),true,(37711/200000)⟩, ⟨areaIndex (4,7,9),true,(106919/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132547/1000000)⟩, ⟨areaIndex (4,7,8),true,(63523/500000)⟩, ⟨areaIndex (1,2,5),true,(375539/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[260, 16, 10],⟨areaIndex (2,4,8),true,(82869/250000)⟩⟩, .regular ⟨.polynomial 33,[249, 11, 246],⟨areaIndex (4,5,7),true,(156523/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 264, 274, 266, 240],⟨areaIndex (2,5,9),true,(6577/50000)⟩⟩, .regular ⟨.polynomial 43,[268, 6, 267, 263, 236],⟨areaIndex (2,3,7),true,(23603/250000)⟩⟩,
   .regular ⟨.polynomial 41,[288, 3, 281, 5, 245],⟨areaIndex (1,4,8),true,(21707/200000)⟩⟩, .regular ⟨.polynomial 4,[265, 252, 25, 3, 238],⟨areaIndex (4,7,9),true,(53463/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 4, 274, 9, 239],⟨areaIndex (1,5,7),true,(240331/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 252, 10, 255, 7],⟨areaIndex (2,5,8),true,(155333/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[256, 26, 255, 253, 8],⟨areaIndex (5,8,9),true,(138233/1000000)⟩⟩, .regular ⟨.polynomial 37,[271, 256, 6, 260, 239],⟨areaIndex (2,4,9),true,(1187/12500)⟩⟩,
   .regular ⟨.polynomial 14,[280, 270, 3, 275, 279, 12, 247],⟨areaIndex (3,5,7),true,(97291/500000)⟩⟩, .regular ⟨.polynomial 15,[256, 1, 253, 13, 2, 271, 16],⟨areaIndex (5,7,9),true,(70483/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(70483/500000)⟩, ⟨areaIndex (3,5,7),true,(97291/500000)⟩, ⟨areaIndex (2,4,9),true,(1187/12500)⟩,
   ⟨areaIndex (5,8,9),true,(138233/1000000)⟩, ⟨areaIndex (2,5,8),true,(155333/1000000)⟩, ⟨areaIndex (1,5,7),true,(240331/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(53463/500000)⟩, ⟨areaIndex (1,4,8),true,(21707/200000)⟩, ⟨areaIndex (2,3,7),true,(23603/250000)⟩,
   ⟨areaIndex (2,5,9),true,(6577/50000)⟩, ⟨areaIndex (4,5,7),true,(156523/500000)⟩, ⟨areaIndex (2,4,8),true,(82869/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[283, 15, 265, 23, 281, 14, 210],⟨areaIndex (1,4,7),true,(9513/62500)⟩⟩, .regular ⟨.polynomial 17,[15, 255, 10, 23, 3, 258, 242],⟨areaIndex (2,7,8),true,(111471/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 283, 10],⟨areaIndex (1,2,3),true,(375967/1000000)⟩⟩, .regular ⟨.polynomial 22,[275, 1, 25],⟨areaIndex (2,4,8),true,(331517/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(93619/200000)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 259],⟨areaIndex (4,8,9),true,(81743/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(375967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[257, 15, 288, 26, 14, 3, 271],⟨areaIndex (4,7,8),true,(31769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[253, 18, 23, 280, 282, 271, 3],⟨areaIndex (3,7,9),true,(132569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[254, 19, 24, 281, 11, 268],⟨areaIndex (4,7,9),true,(26733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[252, 10, 1, 11, 7, 3, 294],⟨areaIndex (1,2,7),true,(94367/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 268, 3, 271, 270, 11],⟨areaIndex (5,8,9),true,(69123/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(69123/500000)⟩, ⟨areaIndex (1,2,7),true,(94367/500000)⟩, ⟨areaIndex (4,7,9),true,(26733/250000)⟩,
   ⟨areaIndex (3,7,9),true,(132569/1000000)⟩, ⟨areaIndex (4,7,8),true,(31769/250000)⟩, ⟨areaIndex (1,2,5),true,(375967/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(81743/250000)⟩, ⟨areaIndex (3,5,9),true,(93619/200000)⟩, ⟨areaIndex (2,4,8),true,(331517/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(375967/1000000)⟩, ⟨areaIndex (2,7,8),true,(111471/1000000)⟩, ⟨areaIndex (1,4,7),true,(9513/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[253, 0, 6, 272, 257, 14],⟨areaIndex (2,4,8),false,(155751/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[254, 1, 7, 273, 254],⟨areaIndex (4,8,9),false,(295657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 268, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(113511/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 272],⟨areaIndex (2,4,5),true,(711321/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 288],⟨areaIndex (1,2,4),true,(216971/500000)⟩⟩, .regular ⟨.polynomial 32,[262, 289, 2],⟨areaIndex (4,5,7),false,(112311/200000)⟩⟩,
   .regular ⟨.polynomial 40,[290, 16, 10],⟨areaIndex (2,4,8),true,(331547/1000000)⟩⟩, .regular ⟨.polynomial 33,[279, 11, 276],⟨areaIndex (4,5,7),true,(78269/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 294, 304, 296, 270],⟨areaIndex (2,5,9),true,(131597/1000000)⟩⟩, .regular ⟨.polynomial 43,[298, 6, 297, 293, 266],⟨areaIndex (2,3,7),true,(94431/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[318, 3, 311, 5, 275],⟨areaIndex (1,4,8),true,(108583/1000000)⟩⟩, .regular ⟨.polynomial 4,[295, 282, 25, 3, 268],⟨areaIndex (4,7,9),true,(21387/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21387/200000)⟩, ⟨areaIndex (1,4,8),true,(108583/1000000)⟩, ⟨areaIndex (2,3,7),true,(94431/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(131597/1000000)⟩, ⟨areaIndex (4,5,7),true,(78269/250000)⟩, ⟨areaIndex (2,4,8),true,(331547/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(112311/200000)⟩, ⟨areaIndex (1,2,4),true,(216971/500000)⟩, ⟨areaIndex (2,4,5),true,(711321/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(113511/500000)⟩, ⟨areaIndex (4,8,9),false,(295657/500000)⟩, ⟨areaIndex (2,4,8),false,(155751/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[17, 4, 304, 9, 269],⟨areaIndex (1,5,7),true,(240561/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 282, 10, 285, 7],⟨areaIndex (2,5,8),true,(777/5000)⟩⟩,
   .regular ⟨.polynomial 7,[286, 26, 285, 283, 8],⟨areaIndex (5,8,9),true,(3457/25000)⟩⟩, .regular ⟨.polynomial 37,[301, 286, 6, 290, 269],⟨areaIndex (2,4,9),true,(47483/500000)⟩⟩,
   .regular ⟨.polynomial 14,[310, 300, 3, 305, 309, 12, 277],⟨areaIndex (3,5,7),true,(97311/500000)⟩⟩, .regular ⟨.polynomial 15,[286, 1, 283, 13, 2, 301, 16],⟨areaIndex (5,7,9),true,(141001/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[313, 15, 295, 23, 311, 14, 240],⟨areaIndex (1,4,7),true,(3807/25000)⟩⟩, .regular ⟨.polynomial 17,[15, 285, 10, 23, 3, 288, 272],⟨areaIndex (2,7,8),true,(11149/100000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 313, 10],⟨areaIndex (1,2,3),true,(75233/200000)⟩⟩, .regular ⟨.polynomial 22,[305, 1, 25],⟨areaIndex (2,4,8),true,(165783/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 25, 4],⟨areaIndex (3,5,9),true,(14631/31250)⟩⟩, .regular ⟨.polynomial 26,[27, 11, 289],⟨areaIndex (4,8,9),true,(327011/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(327011/1000000)⟩, ⟨areaIndex (3,5,9),true,(14631/31250)⟩, ⟨areaIndex (2,4,8),true,(165783/500000)⟩,
   ⟨areaIndex (1,2,3),true,(75233/200000)⟩, ⟨areaIndex (2,7,8),true,(11149/100000)⟩, ⟨areaIndex (1,4,7),true,(3807/25000)⟩,
   ⟨areaIndex (5,7,9),true,(141001/1000000)⟩, ⟨areaIndex (3,5,7),true,(97311/500000)⟩, ⟨areaIndex (2,4,9),true,(47483/500000)⟩,
   ⟨areaIndex (5,8,9),true,(3457/25000)⟩, ⟨areaIndex (2,5,8),true,(777/5000)⟩, ⟨areaIndex (1,5,7),true,(240561/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(75233/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[287, 15, 318, 26, 14, 3, 301],⟨areaIndex (4,7,8),true,(127089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[283, 18, 23, 310, 312, 301, 3],⟨areaIndex (3,7,9),true,(6629/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[284, 19, 24, 311, 11, 298],⟨areaIndex (4,7,9),true,(106937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[282, 10, 1, 11, 7, 3, 324],⟨areaIndex (1,2,7),true,(188817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 298, 3, 301, 300, 11],⟨areaIndex (5,8,9),true,(27657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[283, 0, 6, 302, 287, 14],⟨areaIndex (2,4,8),false,(622961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[284, 1, 7, 303, 284],⟨areaIndex (4,8,9),false,(23651/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 298, 4, 6, 28, 18, 23],⟨areaIndex (2,5,7),true,(45417/200000)⟩⟩, .regular ⟨.polynomial 30,[13, 302],⟨areaIndex (2,4,5),true,(35567/50000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 318],⟨areaIndex (1,2,4),true,(434097/1000000)⟩⟩, .regular ⟨.polynomial 32,[292, 319, 2],⟨areaIndex (4,5,7),false,(140373/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(140373/250000)⟩, ⟨areaIndex (1,2,4),true,(434097/1000000)⟩, ⟨areaIndex (2,4,5),true,(35567/50000)⟩,
   ⟨areaIndex (2,5,7),true,(45417/200000)⟩, ⟨areaIndex (4,8,9),false,(23651/40000)⟩, ⟨areaIndex (2,4,8),false,(622961/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(27657/200000)⟩, ⟨areaIndex (1,2,7),true,(188817/1000000)⟩, ⟨areaIndex (4,7,9),true,(106937/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6629/50000)⟩, ⟨areaIndex (4,7,8),true,(127089/1000000)⟩, ⟨areaIndex (1,2,5),true,(75233/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[320, 16, 10],⟨areaIndex (2,4,8),true,(331579/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 323, 333, 325, 299],⟨areaIndex (2,5,9),true,(131623/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[327, 5, 326, 322, 295],⟨areaIndex (2,3,7),true,(94439/1000000)⟩⟩, .regular ⟨.polynomial 41,[347, 2, 340, 4, 304],⟨areaIndex (1,4,8),true,(54303/500000)⟩⟩,
   .regular ⟨.polynomial 7,[312, 22, 311, 309, 4],⟨areaIndex (5,8,9),true,(138301/1000000)⟩⟩, .regular ⟨.polynomial 37,[327, 312, 3, 316, 295],⟨areaIndex (2,4,9),true,(94969/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[311, 0, 308, 8, 1, 326, 11],⟨areaIndex (5,7,9),true,(70509/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 309, 5, 17, 1, 312, 296],⟨areaIndex (2,7,8),true,(55749/500000)⟩⟩,
   .regular ⟨.polynomial 22,[328, 0, 18],⟨areaIndex (2,4,8),true,(331587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[307, 6, 338, 16, 5, 0, 321],⟨areaIndex (4,7,8),true,(25419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[10, 315, 0, 318, 317, 3],⟨areaIndex (5,8,9),true,(2161/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2161/15625)⟩, ⟨areaIndex (4,7,8),true,(25419/200000)⟩, ⟨areaIndex (2,4,8),true,(331587/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(55749/500000)⟩, ⟨areaIndex (5,7,9),true,(70509/500000)⟩, ⟨areaIndex (2,4,9),true,(94969/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(138301/1000000)⟩, ⟨areaIndex (1,4,8),true,(54303/500000)⟩, ⟨areaIndex (2,3,7),true,(94439/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(131623/1000000)⟩, ⟨areaIndex (2,4,8),true,(331579/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(331587/1000000)⟩, ⟨areaIndex (5,7,9),true,(70509/500000)⟩,
   ⟨areaIndex (5,8,9),true,(2161/15625)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpStage1
