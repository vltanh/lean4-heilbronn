module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7507/62500),(182493/500000)), ((107327/1000000),(69629/200000)), ((733829/1000000),(881577/1000000)), ((789267/1000000),(907/1000)), ((24013/125000),(25139/62500)), ((410159/500000),(986219/1000000)), ((120437/1000000),(528787/1000000)), ((26639/125000),(18651/25000)), ((369231/500000),(433051/500000)), ((493909/1000000),(166693/250000)), ((52933/200000),(70073/125000)), ((9553/20000),(781271/1000000)), ((874097/1000000),(1)), ((7507/62500),(111511/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,6,7) false, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,8) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(9444714381/20000000000)⟩, ⟨areaIndex (3,7,9),false,(12862569609/62500000000)⟩, ⟨areaIndex (3,5,9),false,(796861909757/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(244177552873/500000000000)⟩, ⟨areaIndex (2,3,7),false,(52191611389/250000000000)⟩, ⟨areaIndex (2,3,5),false,(928085800449/1000000000000)⟩,
   ⟨areaIndex (1,5,7),false,(819880960169/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(87804208953/125000000000)⟩, ⟨areaIndex (1,3,5),false,(977716662387/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(3054320243/4000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(27333/50000)⟩,
   ⟨areaIndex (0,4,9),false,(54993/62500)⟩, ⟨areaIndex (0,3,9),false,(98361/125000)⟩, ⟨areaIndex (0,3,5),false,(866107/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(146488031561/250000000000)⟩, ⟨areaIndex (0,2,5),false,(763540010739/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(421406538039/500000000000)⟩,
   ⟨areaIndex (0,1,7),false,(210590195771/500000000000)⟩, ⟨areaIndex (0,1,3),false,(55368546403/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(792944152573/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(496760504251/1000000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(29579017811/62500000000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(161901549921/200000000000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(47623199689/250000000000)⟩, ⟨areaIndex (1,2,5),true,(39547940939/125000000000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(99501083801/250000000000)⟩, ⟨areaIndex (0,5,7),true,(42030672423/125000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(86887034101/250000000000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(113833/250000)⟩, ⟨areaIndex (0,3,4),true,(13031342527/31250000000)⟩,
   ⟨areaIndex (0,2,9),true,(201480237/1953125000)⟩, ⟨areaIndex (0,2,7),true,(363001226457/1000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (9444714381/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (12862569609/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (796861909757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (244177552873/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (52191611389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (928085800449/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (819880960169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (87804208953/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (977716662387/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (3054320243/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (27333/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54993/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (98361/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (866107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (146488031561/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (763540010739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (421406538039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (210590195771/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (55368546403/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (792944152573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (496760504251/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (29579017811/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (161901549921/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602805347/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (47623199689/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (39547940939/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (99501083801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (42030672423/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (86887034101/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (113833/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13031342527/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (201480237/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (363001226457/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,6,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,4,6,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 5 6 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 3 2 6 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 3 5 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 0 2 6 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 5 0 3 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 3 5 6 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 5 2 4 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 8 0 2 3 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 2 3 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,1,5,7)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,6,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,6,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,7,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (5,7,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,9) 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,6) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,6) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (5,6,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (5,7,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,6,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 3 2 7 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 6 3 5 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 2 3 5 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,6,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,5,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,6,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,4,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 47, 39],⟨areaIndex (1,2,3),true,(94123/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 22],⟨areaIndex (3,5,7),false,(212431/500000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 63, 76, 68, 19],⟨areaIndex (0,1,9),true,(13841/125000)⟩⟩, .regular ⟨.polynomial 3,[73, 59, 71, 66, 18],⟨areaIndex (0,3,6),true,(124909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 58, 70, 0, 17],⟨areaIndex (0,2,6),true,(24599/250000)⟩⟩, .regular ⟨.polynomial 5,[68, 59, 66, 61, 16],⟨areaIndex (0,3,6),true,(133887/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 60, 65, 62, 17],⟨areaIndex (0,4,6),true,(22149/125000)⟩⟩, .regular ⟨.polynomial 7,[65, 61, 64, 63, 18],⟨areaIndex (0,5,6),true,(124913/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 55, 79, 57, 14],⟨areaIndex (0,1,3),true,(286019/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 47, 79, 60, 19],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 48, 0, 52, 27],⟨areaIndex (2,4,9),true,(138739/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 49, 62, 52, 21],⟨areaIndex (2,5,9),true,(9291/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9291/62500)⟩, ⟨areaIndex (2,4,9),true,(138739/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,1,3),true,(286019/1000000)⟩, ⟨areaIndex (0,5,6),true,(124913/1000000)⟩, ⟨areaIndex (0,4,6),true,(22149/125000)⟩,
   ⟨areaIndex (0,3,6),true,(133887/1000000)⟩, ⟨areaIndex (0,2,6),true,(24599/250000)⟩, ⟨areaIndex (0,3,6),true,(124909/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(13841/125000)⟩, ⟨areaIndex (3,5,7),false,(212431/500000)⟩, ⟨areaIndex (1,2,3),true,(94123/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 51, 82, 59, 22],⟨areaIndex (0,3,7),true,(2052/15625)⟩⟩, .regular ⟨.polynomial 13,[63, 52, 60, 55, 23],⟨areaIndex (3,4,7),true,(36837/250000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 53, 61, 55, 24],⟨areaIndex (3,5,7),true,(214737/1000000)⟩⟩, .regular ⟨.polynomial 15,[88, 0, 79, 60, 23],⟨areaIndex (0,5,7),true,(85907/250000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 36, 73, 38, 16],⟨areaIndex (0,5,8),true,(146053/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 37, 61, 39, 17],⟨areaIndex (1,5,8),true,(1839/8000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 39, 6, 3, 20],⟨areaIndex (2,5,7),true,(317687/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 39, 49, 41, 19],⟨areaIndex (3,5,8),true,(89481/500000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 1, 65, 59, 18],⟨areaIndex (1,2,7),true,(55363/250000)⟩⟩, .regular ⟨.polynomial 21,[18, 59, 82, 72, 28],⟨areaIndex (0,2,9),true,(106543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 52, 66, 60, 29],⟨areaIndex (2,5,9),true,(77271/500000)⟩⟩, .regular ⟨.polynomial 23,[59, 84, 57, 87, 0, 17, 40],⟨areaIndex (5,6,9),true,(37843/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(37843/250000)⟩, ⟨areaIndex (2,5,9),true,(77271/500000)⟩, ⟨areaIndex (0,2,9),true,(106543/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(55363/250000)⟩, ⟨areaIndex (3,5,8),true,(89481/500000)⟩, ⟨areaIndex (2,5,7),true,(317687/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1839/8000)⟩, ⟨areaIndex (0,5,8),true,(146053/1000000)⟩, ⟨areaIndex (0,5,7),true,(85907/250000)⟩,
   ⟨areaIndex (3,5,7),true,(214737/1000000)⟩, ⟨areaIndex (3,4,7),true,(36837/250000)⟩, ⟨areaIndex (0,3,7),true,(2052/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[59, 85, 56, 18, 58, 86, 41],⟨areaIndex (6,8,9),true,(20323/200000)⟩⟩, .regular ⟨.polynomial 25,[47, 86, 45, 12, 46, 87, 39],⟨areaIndex (7,8,9),true,(118579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 73, 82, 25, 93, 74, 45],⟨areaIndex (2,6,7),true,(2199/15625)⟩⟩, .regular ⟨.polynomial 27,[14, 9, 55, 100, 89, 72, 35],⟨areaIndex (0,7,8),true,(13217/125000)⟩⟩,
   .regular ⟨.polynomial 28,[52, 66, 49, 68, 4, 67, 33],⟨areaIndex (6,7,9),true,(63499/500000)⟩⟩, .regular ⟨.polynomial 29,[66, 59, 61, 60, 18, 9, 34],⟨areaIndex (4,8,9),true,(21123/200000)⟩⟩,
   .regular ⟨.polynomial 30,[100, 50, 68, 13, 8, 10, 43],⟨areaIndex (2,5,8),true,(61757/500000)⟩⟩, .regular ⟨.polynomial 31,[101, 5, 69, 3, 9, 59, 44],⟨areaIndex (2,7,8),true,(12967/100000)⟩⟩,
   .regular ⟨.polynomial 32,[105, 50, 77],⟨areaIndex (0,5,7),true,(365819/1000000)⟩⟩, .regular ⟨.polynomial 33,[89, 87, 4],⟨areaIndex (0,7,9),true,(156499/500000)⟩⟩,
   .regular ⟨.polynomial 34,[89, 88, 9],⟨areaIndex (0,8,9),true,(57523/200000)⟩⟩, .regular ⟨.polynomial 35,[14, 82, 74],⟨areaIndex (1,2,3),true,(101863/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(101863/250000)⟩, ⟨areaIndex (0,8,9),true,(57523/200000)⟩, ⟨areaIndex (0,7,9),true,(156499/500000)⟩,
   ⟨areaIndex (0,5,7),true,(365819/1000000)⟩, ⟨areaIndex (2,7,8),true,(12967/100000)⟩, ⟨areaIndex (2,5,8),true,(61757/500000)⟩,
   ⟨areaIndex (4,8,9),true,(21123/200000)⟩, ⟨areaIndex (6,7,9),true,(63499/500000)⟩, ⟨areaIndex (0,7,8),true,(13217/125000)⟩,
   ⟨areaIndex (2,6,7),true,(2199/15625)⟩, ⟨areaIndex (7,8,9),true,(118579/1000000)⟩, ⟨areaIndex (6,8,9),true,(20323/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[75, 9, 65],⟨areaIndex (2,3,6),true,(20421/62500)⟩⟩, .regular ⟨.polynomial 37,[6, 5, 59],⟨areaIndex (2,5,7),true,(43273/125000)⟩⟩,
   .regular ⟨.polynomial 38,[66, 65, 12],⟨areaIndex (3,8,9),true,(304579/1000000)⟩⟩, .regular ⟨.polynomial 39,[65, 9, 59],⟨areaIndex (4,5,9),true,(58323/200000)⟩⟩,
   .regular ⟨.polynomial 40,[62, 60, 14],⟨areaIndex (5,7,9),true,(304579/1000000)⟩⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [112, 52] ⟨areaIndex (0,1,9),true,(12991/100000)⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(101863/250000)⟩⟩, .regular ⟨.polynomial 43,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[62, 87, 100, 116, 109, 94, 30],⟨areaIndex (3,4,6),true,(153729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[61, 81, 37, 40, 104, 34, 5],⟨areaIndex (4,6,9),true,(226071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,9, true⟩,[62, 82, 38, 41, 12, 79, 5],⟨areaIndex (6,7,9),true,(147061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[61, 27, 30, 109, 118, 94, 92],⟨areaIndex (1,7,8),true,(97983/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(97983/500000)⟩, ⟨areaIndex (6,7,9),true,(147061/1000000)⟩, ⟨areaIndex (4,6,9),true,(226071/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(153729/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101863/250000)⟩,
   ⟨areaIndex (0,1,9),true,(12991/100000)⟩, ⟨areaIndex (5,7,9),true,(304579/1000000)⟩, ⟨areaIndex (4,5,9),true,(58323/200000)⟩,
   ⟨areaIndex (3,8,9),true,(304579/1000000)⟩, ⟨areaIndex (2,5,7),true,(43273/125000)⟩, ⟨areaIndex (2,3,6),true,(20421/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[62, 28, 31, 110, 104, 77, 72],⟨areaIndex (6,7,8),true,(28243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[61, 3, 103, 42, 63, 80, 51],⟨areaIndex (3,5,6),false,(75079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,0,3, true⟩,[61, 3, 104, 106, 37, 111],⟨areaIndex (0,3,6),true,(17551/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,2,3, true⟩,[62, 4, 105, 107, 68, 55, 89],⟨areaIndex (2,3,6),false,(575743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[63, 5, 106, 108, 114, 80, 13],⟨areaIndex (3,6,8),true,(64497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,3,9, false⟩,[64, 6, 107, 109, 66, 54],⟨areaIndex (3,6,9),false,(554163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[64, 93, 101, 33, 12, 32, 67],⟨areaIndex (0,7,9),false,(544307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[65, 94, 102, 34, 64, 63],⟨areaIndex (1,5,7),false,(409001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[0, 80, 99, 102, 107, 33, 89],⟨areaIndex (2,6,9),true,(24999/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 79, 9, 39, 108, 34, 90],⟨areaIndex (2,8,9),true,(107743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[14, 43, 20, 97, 96, 88],⟨areaIndex (3,7,9),true,(46589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[7, 88, 32, 98, 15, 95],⟨areaIndex (2,5,7),false,(299481/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(299481/500000)⟩, ⟨areaIndex (3,7,9),true,(46589/500000)⟩, ⟨areaIndex (2,8,9),true,(107743/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(24999/250000)⟩, ⟨areaIndex (1,5,7),false,(409001/500000)⟩, ⟨areaIndex (0,7,9),false,(544307/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(554163/1000000)⟩, ⟨areaIndex (3,6,8),true,(64497/500000)⟩, ⟨areaIndex (2,3,6),false,(575743/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(17551/125000)⟩, ⟨areaIndex (3,5,6),false,(75079/100000)⟩, ⟨areaIndex (6,7,8),true,(28243/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[63, 86, 29, 97, 93, 85, 19],⟨areaIndex (7,8,9),true,(33323/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 83, 29, 30, 77, 76],⟨areaIndex (0,2,8),false,(304183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 84, 30, 31, 104, 93, 48],⟨areaIndex (3,4,8),true,(83449/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[13, 86, 10, 43, 110, 108, 106],⟨areaIndex (1,7,8),true,(98129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[66, 23, 5, 49, 28, 21, 115],⟨areaIndex (1,2,7),true,(6249/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[67, 24, 6, 50, 28, 101, 8],⟨areaIndex (2,6,7),true,(5757/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[68, 86, 27, 46, 29, 102, 9],⟨areaIndex (2,6,8),true,(2437/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,3, true⟩,[13, 20, 8, 96, 16, 128],⟨areaIndex (0,3,7),true,(35019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[14, 21, 9, 97, 130, 123, 33],⟨areaIndex (0,7,8),true,(6283/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[69, 8, 89, 91, 36, 126],⟨areaIndex (0,5,8),true,(150423/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[83, 19, 124],⟨areaIndex (3,6,9),false,(13837/25000)⟩⟩, .regular ⟨.polynomial 45,[1, 2, 93],⟨areaIndex (0,5,7),true,(369083/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(369083/1000000)⟩, ⟨areaIndex (3,6,9),false,(13837/25000)⟩, ⟨areaIndex (0,5,8),true,(150423/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6283/50000)⟩, ⟨areaIndex (0,3,7),true,(35019/250000)⟩, ⟨areaIndex (2,6,8),true,(2437/20000)⟩,
   ⟨areaIndex (2,6,7),true,(5757/31250)⟩, ⟨areaIndex (1,2,7),true,(6249/25000)⟩, ⟨areaIndex (1,7,8),true,(98129/500000)⟩,
   ⟨areaIndex (3,4,8),true,(83449/500000)⟩, ⟨areaIndex (0,2,8),false,(304183/500000)⟩, ⟨areaIndex (7,8,9),true,(33323/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[7, 119, 111],⟨areaIndex (1,2,3),true,(10899/25000)⟩⟩, .regular ⟨.polynomial 46,[112, 7, 102],⟨areaIndex (2,3,6),true,(23139/62500)⟩⟩,
   .regular ⟨.polynomial 47,[54, 21, 97],⟨areaIndex (3,5,6),true,(100239/250000)⟩⟩, .regular ⟨.polynomial 48,[103, 16, 14],⟨areaIndex (3,8,9),true,(31947/100000)⟩⟩,
   .regular ⟨.polynomial 49,[99, 98, 27],⟨areaIndex (5,6,7),true,(74743/250000)⟩⟩, .regular ⟨.polynomial 50,[99, 97, 16],⟨areaIndex (5,7,9),true,(79823/250000)⟩⟩,
   .regular ⟨.polynomial 4,[148, 132, 56, 27, 91],⟨areaIndex (0,2,6),true,(12629/125000)⟩⟩, .regular ⟨.polynomial 5,[11, 133, 140, 135, 24],⟨areaIndex (0,3,6),true,(142509/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[140, 134, 139, 136, 25],⟨areaIndex (0,4,6),true,(88979/500000)⟩⟩, .regular ⟨.polynomial 10,[150, 119, 59, 123, 98],⟨areaIndex (2,4,9),true,(8711/62500)⟩⟩,
   .regular ⟨.polynomial 11,[39, 120, 133, 123, 92],⟨areaIndex (2,5,9),true,(8043/50000)⟩⟩, .regular ⟨.polynomial 51,[3, 24, 144, 112, 12],⟨areaIndex (0,3,7),true,(70301/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(70301/500000)⟩, ⟨areaIndex (2,5,9),true,(8043/50000)⟩, ⟨areaIndex (2,4,9),true,(8711/62500)⟩,
   ⟨areaIndex (0,4,6),true,(88979/500000)⟩, ⟨areaIndex (0,3,6),true,(142509/1000000)⟩, ⟨areaIndex (0,2,6),true,(12629/125000)⟩,
   ⟨areaIndex (5,7,9),true,(79823/250000)⟩, ⟨areaIndex (5,6,7),true,(74743/250000)⟩, ⟨areaIndex (3,8,9),true,(31947/100000)⟩,
   ⟨areaIndex (3,5,6),true,(100239/250000)⟩, ⟨areaIndex (2,3,6),true,(23139/62500)⟩, ⟨areaIndex (1,2,3),true,(10899/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[12, 104, 141, 106, 84],⟨areaIndex (0,5,8),true,(75533/500000)⟩⟩, .regular ⟨.polynomial 52,[126, 105, 2, 65, 87],⟨areaIndex (2,5,8),true,(128669/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 124, 147, 137, 93],⟨areaIndex (0,2,9),true,(109083/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 148, 29, 7, 30, 149, 104],⟨areaIndex (6,8,9),true,(129587/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 158, 30, 4, 121, 150, 101],⟨areaIndex (2,7,8),true,(739/5000)⟩⟩, .regular ⟨.polynomial 54,[74, 32, 11, 15, 30, 125, 91],⟨areaIndex (2,6,7),true,(37233/200000)⟩⟩,
   .regular ⟨.polynomial 55,[120, 127, 7, 27, 128, 116, 46],⟨areaIndex (4,8,9),true,(22059/200000)⟩⟩, .regular ⟨.polynomial 56,[18, 13, 140, 124, 48, 32, 47],⟨areaIndex (1,7,9),true,(278333/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 125, 128, 33, 18, 14, 48],⟨areaIndex (6,7,9),true,(45249/250000)⟩⟩, .regular ⟨.polynomial 58,[13, 106, 147],⟨areaIndex (3,6,9),false,(551379/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 25, 116],⟨areaIndex (0,5,7),true,(184863/500000)⟩⟩, .regular ⟨.polynomial 33,[151, 149, 2],⟨areaIndex (0,7,9),true,(91749/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(91749/250000)⟩, ⟨areaIndex (0,5,7),true,(184863/500000)⟩, ⟨areaIndex (3,6,9),false,(551379/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(45249/250000)⟩, ⟨areaIndex (1,7,9),true,(278333/1000000)⟩, ⟨areaIndex (4,8,9),true,(22059/200000)⟩,
   ⟨areaIndex (2,6,7),true,(37233/200000)⟩, ⟨areaIndex (2,7,8),true,(739/5000)⟩, ⟨areaIndex (6,8,9),true,(129587/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(109083/1000000)⟩, ⟨areaIndex (2,5,8),true,(128669/1000000)⟩, ⟨areaIndex (0,5,8),true,(75533/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[151, 150, 8],⟨areaIndex (0,8,9),true,(315587/1000000)⟩⟩, .regular ⟨.polynomial 60,[142, 5, 97],⟨areaIndex (1,5,9),true,(500097/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[137, 8, 127],⟨areaIndex (2,3,6),true,(74433/200000)⟩⟩, .regular ⟨.polynomial 61,[128, 40, 6],⟨areaIndex (3,6,9),true,(183587/500000)⟩⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [171, 45] ⟨areaIndex (0,1,9),true,(16319/125000)⟩, .regular ⟨.polynomial 42,[28],⟨areaIndex (1,2,5),true,(10899/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[40, 35, 157, 23, 161, 20, 11],⟨areaIndex (4,6,9),true,(231651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[117, 83, 18, 165, 159, 132, 26],⟨areaIndex (6,7,8),true,(28779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[117, 4, 158, 24, 121, 142],⟨areaIndex (2,3,6),false,(143431/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[118, 46, 9, 21, 180, 32, 156],⟨areaIndex (1,2,7),true,(31619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[118, 3, 160, 25, 120, 137, 108],⟨areaIndex (3,5,6),false,(75073/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,0,3, true⟩,[52, 14, 161, 163, 23, 168],⟨areaIndex (0,3,6),true,(142599/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(142599/1000000)⟩, ⟨areaIndex (3,5,6),false,(75073/100000)⟩, ⟨areaIndex (1,2,7),true,(31619/125000)⟩,
   ⟨areaIndex (2,3,6),false,(143431/250000)⟩, ⟨areaIndex (6,7,8),true,(28779/250000)⟩, ⟨areaIndex (4,6,9),true,(231651/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10899/25000)⟩, ⟨areaIndex (0,1,9),true,(16319/125000)⟩, ⟨areaIndex (3,6,9),true,(183587/500000)⟩,
   ⟨areaIndex (2,3,6),true,(74433/200000)⟩, ⟨areaIndex (1,5,9),true,(500097/1000000)⟩, ⟨areaIndex (0,8,9),true,(315587/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[53, 15, 162, 164, 170, 136, 32],⟨areaIndex (3,6,8),true,(65847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[119, 148, 156, 3, 8, 22, 122],⟨areaIndex (0,7,9),false,(543881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[54, 33, 153, 156, 161, 27, 143],⟨areaIndex (2,6,9),true,(20143/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[55, 133, 47, 93, 162, 28, 144],⟨areaIndex (2,8,9),true,(109281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[7, 141, 22, 151, 68, 148],⟨areaIndex (2,5,7),false,(298939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[116, 139, 27, 150, 146, 138, 35],⟨areaIndex (7,8,9),true,(136093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 136, 25, 28, 130, 129],⟨areaIndex (0,2,8),false,(606553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 137, 26, 29, 157, 146, 101],⟨areaIndex (3,4,8),true,(167501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[9, 139, 7, 96, 163, 161, 159],⟨areaIndex (1,7,8),true,(49607/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[119, 39, 58, 102, 44, 15, 168],⟨areaIndex (1,2,7),true,(135261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[120, 40, 59, 103, 19, 154, 7],⟨areaIndex (2,6,7),true,(25867/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[121, 139, 43, 99, 20, 155, 8],⟨areaIndex (2,6,8),true,(127313/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(127313/1000000)⟩, ⟨areaIndex (2,6,7),true,(25867/125000)⟩, ⟨areaIndex (1,2,7),true,(135261/500000)⟩,
   ⟨areaIndex (1,7,8),true,(49607/250000)⟩, ⟨areaIndex (3,4,8),true,(167501/1000000)⟩, ⟨areaIndex (0,2,8),false,(606553/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(136093/1000000)⟩, ⟨areaIndex (2,5,7),false,(298939/500000)⟩, ⟨areaIndex (2,8,9),true,(109281/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(20143/200000)⟩, ⟨areaIndex (0,7,9),false,(543881/1000000)⟩, ⟨areaIndex (3,6,8),true,(65847/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,3, true⟩,[26, 27, 61, 149, 12, 181],⟨areaIndex (0,3,7),true,(141153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[27, 28, 62, 150, 183, 176, 24],⟨areaIndex (0,7,8),true,(130543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[122, 8, 142, 144, 27, 179],⟨areaIndex (0,5,8),true,(151193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[123, 9, 143, 145, 168, 25],⟨areaIndex (1,5,8),true,(5879/25000)⟩⟩,
   .regular ⟨.polynomial 44,[137, 16, 178],⟨areaIndex (3,6,9),false,(551289/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 3, 147],⟨areaIndex (0,5,7),true,(23421/62500)⟩⟩,
   .regular ⟨.polynomial 0,[8, 173, 165],⟨areaIndex (1,2,3),true,(228261/500000)⟩⟩, .regular ⟨.polynomial 46,[166, 8, 156],⟨areaIndex (2,3,6),true,(49117/125000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 19, 151],⟨areaIndex (3,5,6),true,(50457/125000)⟩⟩, .regular ⟨.polynomial 48,[157, 70, 15],⟨areaIndex (3,8,9),true,(322271/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[153, 152, 26],⟨areaIndex (5,6,7),true,(75279/250000)⟩⟩, .regular ⟨.polynomial 50,[153, 151, 17],⟨areaIndex (5,7,9),true,(322093/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(322093/1000000)⟩, ⟨areaIndex (5,6,7),true,(75279/250000)⟩, ⟨areaIndex (3,8,9),true,(322271/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(50457/125000)⟩, ⟨areaIndex (2,3,6),true,(49117/125000)⟩, ⟨areaIndex (1,2,3),true,(228261/500000)⟩,
   ⟨areaIndex (0,5,7),true,(23421/62500)⟩, ⟨areaIndex (3,6,9),false,(551289/1000000)⟩, ⟨areaIndex (1,5,8),true,(5879/25000)⟩,
   ⟨areaIndex (0,5,8),true,(151193/1000000)⟩, ⟨areaIndex (0,7,8),true,(130543/1000000)⟩, ⟨areaIndex (0,3,7),true,(141153/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[202, 186, 45, 24, 145],⟨areaIndex (0,2,6),true,(101789/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 187, 194, 189, 23],⟨areaIndex (0,3,6),true,(28561/200000)⟩⟩,
   .regular ⟨.polynomial 6,[194, 188, 193, 190, 24],⟨areaIndex (0,4,6),true,(178097/1000000)⟩⟩, .regular ⟨.polynomial 10,[204, 173, 48, 177, 152],⟨areaIndex (2,4,9),true,(140873/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 174, 187, 177, 146],⟨areaIndex (2,5,9),true,(4117/25000)⟩⟩, .regular ⟨.polynomial 51,[3, 78, 198, 166, 12],⟨areaIndex (0,3,7),true,(141211/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 158, 195, 160, 138],⟨areaIndex (0,5,8),true,(7609/50000)⟩⟩, .regular ⟨.polynomial 52,[180, 159, 2, 119, 141],⟨areaIndex (2,5,8),true,(129527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 178, 201, 191, 147],⟨areaIndex (0,2,9),true,(6823/62500)⟩⟩, .regular ⟨.polynomial 24,[21, 202, 29, 7, 30, 203, 158],⟨areaIndex (6,8,9),true,(134463/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 212, 30, 4, 175, 204, 155],⟨areaIndex (2,7,8),true,(15063/100000)⟩⟩, .regular ⟨.polynomial 55,[173, 180, 6, 27, 181, 169, 99],⟨areaIndex (4,8,9),true,(27777/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(27777/250000)⟩, ⟨areaIndex (2,7,8),true,(15063/100000)⟩, ⟨areaIndex (6,8,9),true,(134463/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6823/62500)⟩, ⟨areaIndex (2,5,8),true,(129527/1000000)⟩, ⟨areaIndex (0,5,8),true,(7609/50000)⟩,
   ⟨areaIndex (0,3,7),true,(141211/1000000)⟩, ⟨areaIndex (2,5,9),true,(4117/25000)⟩, ⟨areaIndex (2,4,9),true,(140873/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(178097/1000000)⟩, ⟨areaIndex (0,3,6),true,(28561/200000)⟩, ⟨areaIndex (0,2,6),true,(101789/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[17, 12, 193, 177, 42, 85, 100],⟨areaIndex (1,7,9),true,(28991/100000)⟩⟩, .regular ⟨.polynomial 57,[16, 178, 181, 86, 17, 13, 101],⟨areaIndex (6,7,9),true,(95241/500000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 159, 200],⟨areaIndex (3,6,9),false,(551083/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 25, 169],⟨areaIndex (0,5,7),true,(375723/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[203, 202, 6],⟨areaIndex (0,8,9),true,(320463/1000000)⟩⟩, .regular ⟨.polynomial 60,[194, 4, 149],⟨areaIndex (1,5,9),true,(255837/500000)⟩⟩,
   .regular ⟨.polynomial 61,[179, 91, 4],⟨areaIndex (3,6,9),true,(18833/50000)⟩⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [222, 41] ⟨areaIndex (0,1,9),true,(32667/250000)⟩,
   .regular ⟨.polynomial 42,[25],⟨areaIndex (1,2,5),true,(228261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[38, 33, 208, 20, 212, 17, 9],⟨areaIndex (4,6,9),true,(119009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[168, 134, 15, 216, 210, 183, 23],⟨areaIndex (6,7,8),true,(57673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[168, 4, 209, 21, 172, 193],⟨areaIndex (2,3,6),false,(143343/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(143343/250000)⟩, ⟨areaIndex (6,7,8),true,(57673/500000)⟩, ⟨areaIndex (4,6,9),true,(119009/500000)⟩,
   ⟨areaIndex (1,2,5),true,(228261/500000)⟩, ⟨areaIndex (0,1,9),true,(32667/250000)⟩, ⟨areaIndex (3,6,9),true,(18833/50000)⟩,
   ⟨areaIndex (1,5,9),true,(255837/500000)⟩, ⟨areaIndex (0,8,9),true,(320463/1000000)⟩, ⟨areaIndex (0,5,7),true,(375723/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(551083/1000000)⟩, ⟨areaIndex (6,7,9),true,(95241/500000)⟩, ⟨areaIndex (1,7,9),true,(28991/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[168, 2, 210, 21, 170, 187, 158],⟨areaIndex (3,5,6),false,(750719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,0,3, true⟩,[47, 11, 211, 213, 19, 218],⟨areaIndex (0,3,6),true,(28563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[48, 12, 212, 214, 220, 186, 28],⟨areaIndex (3,6,8),true,(132203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[169, 198, 206, 41, 7, 18, 172],⟨areaIndex (0,7,9),false,(271927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[104, 29, 203, 206, 211, 23, 193],⟨areaIndex (2,6,9),true,(101149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[105, 183, 44, 37, 212, 24, 194],⟨areaIndex (2,8,9),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[6, 191, 43, 201, 231, 227, 27],⟨areaIndex (0,4,7),true,(347999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[7, 192, 44, 202, 119, 199],⟨areaIndex (2,5,7),false,(74711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[167, 190, 24, 201, 197, 189, 32],⟨areaIndex (7,8,9),true,(136627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 187, 22, 25, 181, 180],⟨areaIndex (0,2,8),false,(75781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 188, 23, 26, 208, 197, 152],⟨areaIndex (3,4,8),true,(83801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[10, 190, 8, 147, 214, 212, 210],⟨areaIndex (1,7,8),true,(198837/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(198837/1000000)⟩, ⟨areaIndex (3,4,8),true,(83801/500000)⟩, ⟨areaIndex (0,2,8),false,(75781/125000)⟩,
   ⟨areaIndex (7,8,9),true,(136627/1000000)⟩, ⟨areaIndex (2,5,7),false,(74711/125000)⟩, ⟨areaIndex (0,4,7),true,(347999/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(110387/1000000)⟩, ⟨areaIndex (2,6,9),true,(101149/1000000)⟩, ⟨areaIndex (0,7,9),false,(271927/500000)⟩,
   ⟨areaIndex (3,6,8),true,(132203/1000000)⟩, ⟨areaIndex (0,3,6),true,(28563/200000)⟩, ⟨areaIndex (3,5,6),false,(750719/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[170, 36, 109, 153, 41, 15, 219],⟨areaIndex (1,2,7),true,(282443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[171, 37, 110, 154, 41, 205, 8],⟨areaIndex (2,6,7),true,(21643/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[172, 190, 40, 150, 42, 206, 9],⟨areaIndex (2,6,8),true,(25967/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,3, true⟩,[24, 25, 112, 200, 13, 232],⟨areaIndex (0,3,7),true,(28253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[25, 26, 113, 201, 234, 227, 23],⟨areaIndex (0,7,8),true,(65693/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[173, 8, 193, 195, 25, 230],⟨areaIndex (0,5,8),true,(76187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[174, 9, 194, 196, 219, 24],⟨areaIndex (1,5,8),true,(742/3125)⟩⟩, .regular ⟨.polynomial 44,[188, 17, 229],⟨areaIndex (3,6,9),false,(551073/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 3, 198],⟨areaIndex (0,5,7),true,(9419/25000)⟩⟩, .regular ⟨.polynomial 0,[8, 224, 216],⟨areaIndex (1,2,3),true,(468443/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[217, 8, 207],⟨areaIndex (2,3,6),true,(40243/100000)⟩⟩, .regular ⟨.polynomial 47,[159, 20, 202],⟨areaIndex (3,5,6),true,(80833/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(80833/200000)⟩, ⟨areaIndex (2,3,6),true,(40243/100000)⟩, ⟨areaIndex (1,2,3),true,(468443/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(9419/25000)⟩, ⟨areaIndex (3,6,9),false,(551073/1000000)⟩, ⟨areaIndex (1,5,8),true,(742/3125)⟩,
   ⟨areaIndex (0,5,8),true,(76187/500000)⟩, ⟨areaIndex (0,7,8),true,(65693/500000)⟩, ⟨areaIndex (0,3,7),true,(28253/200000)⟩,
   ⟨areaIndex (2,6,8),true,(25967/200000)⟩, ⟨areaIndex (2,6,7),true,(21643/100000)⟩, ⟨areaIndex (1,2,7),true,(282443/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[208, 121, 15],⟨areaIndex (3,8,9),true,(64561/200000)⟩⟩, .regular ⟨.polynomial 49,[204, 203, 26],⟨areaIndex (5,6,7),true,(150673/500000)⟩⟩,
   .regular ⟨.polynomial 50,[204, 202, 17],⟨areaIndex (5,7,9),true,(322627/1000000)⟩⟩, .regular ⟨.polynomial 4,[253, 237, 42, 25, 196],⟨areaIndex (0,2,6),true,(20367/200000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 238, 245, 240, 24],⟨areaIndex (0,3,6),true,(142831/1000000)⟩⟩, .regular ⟨.polynomial 6,[22, 239, 244, 241, 25],⟨areaIndex (0,4,6),true,(178183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[255, 224, 45, 228, 203],⟨areaIndex (2,4,9),true,(140923/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 225, 238, 228, 197],⟨areaIndex (2,5,9),true,(33487/200000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 129, 249, 217, 12],⟨areaIndex (0,3,7),true,(141271/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 209, 246, 211, 189],⟨areaIndex (0,5,8),true,(76289/500000)⟩⟩,
   .regular ⟨.polynomial 52,[231, 210, 2, 170, 192],⟨areaIndex (2,5,8),true,(26029/200000)⟩⟩, .regular ⟨.polynomial 21,[39, 229, 252, 242, 198],⟨areaIndex (0,2,9),true,(109183/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(109183/1000000)⟩, ⟨areaIndex (2,5,8),true,(26029/200000)⟩, ⟨areaIndex (0,5,8),true,(76289/500000)⟩,
   ⟨areaIndex (0,3,7),true,(141271/1000000)⟩, ⟨areaIndex (2,5,9),true,(33487/200000)⟩, ⟨areaIndex (2,4,9),true,(140923/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(178183/1000000)⟩, ⟨areaIndex (0,3,6),true,(142831/1000000)⟩, ⟨areaIndex (0,2,6),true,(20367/200000)⟩,
   ⟨areaIndex (5,7,9),true,(322627/1000000)⟩, ⟨areaIndex (5,6,7),true,(150673/500000)⟩, ⟨areaIndex (3,8,9),true,(64561/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[21, 253, 30, 7, 31, 254, 209],⟨areaIndex (6,8,9),true,(68389/500000)⟩⟩, .regular ⟨.polynomial 53,[28, 263, 31, 4, 226, 255, 206],⟨areaIndex (2,7,8),true,(37827/250000)⟩⟩,
   .regular ⟨.polynomial 55,[224, 231, 6, 27, 232, 220, 150],⟨areaIndex (4,8,9),true,(22327/200000)⟩⟩, .regular ⟨.polynomial 56,[17, 12, 244, 228, 42, 136, 151],⟨areaIndex (1,7,9),true,(296531/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 229, 232, 137, 17, 13, 152],⟨areaIndex (6,7,9),true,(97071/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 210, 251],⟨areaIndex (3,6,9),false,(551057/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 25, 220],⟨areaIndex (0,5,7),true,(94241/250000)⟩⟩, .regular ⟨.polynomial 34,[254, 253, 6],⟨areaIndex (0,8,9),true,(161389/500000)⟩⟩,
   .regular ⟨.polynomial 60,[245, 4, 200],⟨areaIndex (1,5,9),true,(103659/200000)⟩⟩, .regular ⟨.polynomial 61,[230, 142, 4],⟨areaIndex (3,6,9),true,(2377/6250)⟩⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [273, 42] ⟨areaIndex (0,1,9),true,(32669/250000)⟩, .regular ⟨.polynomial 42,[25],⟨areaIndex (1,2,5),true,(468443/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(468443/1000000)⟩, ⟨areaIndex (0,1,9),true,(32669/250000)⟩, ⟨areaIndex (3,6,9),true,(2377/6250)⟩,
   ⟨areaIndex (1,5,9),true,(103659/200000)⟩, ⟨areaIndex (0,8,9),true,(161389/500000)⟩, ⟨areaIndex (0,5,7),true,(94241/250000)⟩,
   ⟨areaIndex (3,6,9),false,(551057/1000000)⟩, ⟨areaIndex (6,7,9),true,(97071/500000)⟩, ⟨areaIndex (1,7,9),true,(296531/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(22327/200000)⟩, ⟨areaIndex (2,7,8),true,(37827/250000)⟩, ⟨areaIndex (6,8,9),true,(68389/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[38, 33, 259, 20, 263, 17, 9],⟨areaIndex (4,6,9),true,(15053/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[219, 185, 15, 267, 261, 234, 23],⟨areaIndex (6,7,8),true,(115371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[219, 4, 260, 21, 276, 14],⟨areaIndex (0,2,6),true,(1273/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[220, 5, 261, 22, 224, 245],⟨areaIndex (2,3,6),false,(573341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[220, 3, 262, 22, 222, 239, 210],⟨areaIndex (3,5,6),false,(93839/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,0,3, true⟩,[49, 12, 263, 265, 20, 270],⟨areaIndex (0,3,6),true,(8927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[50, 13, 264, 266, 272, 238, 29],⟨areaIndex (3,6,8),true,(132297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[221, 250, 258, 42, 8, 19, 224],⟨areaIndex (0,7,9),false,(543851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[156, 30, 255, 258, 263, 24, 245],⟨areaIndex (2,6,9),true,(50731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[157, 235, 45, 38, 264, 25, 246],⟨areaIndex (2,8,9),true,(111093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[6, 243, 44, 253, 283, 279, 28],⟨areaIndex (0,4,7),true,(88001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[7, 244, 45, 254, 171, 251],⟨areaIndex (2,5,7),false,(597671/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(597671/1000000)⟩, ⟨areaIndex (0,4,7),true,(88001/250000)⟩, ⟨areaIndex (2,8,9),true,(111093/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(50731/500000)⟩, ⟨areaIndex (0,7,9),false,(543851/1000000)⟩, ⟨areaIndex (3,6,8),true,(132297/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(8927/62500)⟩, ⟨areaIndex (3,5,6),false,(93839/125000)⟩, ⟨areaIndex (2,3,6),false,(573341/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(1273/12500)⟩, ⟨areaIndex (6,7,8),true,(115371/1000000)⟩, ⟨areaIndex (4,6,9),true,(15053/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[219, 242, 25, 253, 249, 241, 33],⟨areaIndex (7,8,9),true,(136729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 239, 23, 26, 233, 232],⟨areaIndex (0,2,8),false,(30303/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 240, 24, 27, 260, 249, 204],⟨areaIndex (3,4,8),true,(167661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[10, 242, 8, 199, 266, 264, 262],⟨areaIndex (1,7,8),true,(198913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[222, 37, 161, 205, 42, 16, 271],⟨areaIndex (1,2,7),true,(288907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[223, 38, 162, 206, 42, 257, 8],⟨areaIndex (2,6,7),true,(220559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[224, 242, 41, 202, 43, 258, 9],⟨areaIndex (2,6,8),true,(131013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,3, true⟩,[25, 26, 164, 252, 13, 284],⟨areaIndex (0,3,7),true,(5651/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[26, 27, 165, 253, 286, 279, 24],⟨areaIndex (0,7,8),true,(65889/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[225, 8, 245, 247, 26, 282],⟨areaIndex (0,5,8),true,(76309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[226, 9, 246, 248, 271, 25],⟨areaIndex (1,5,8),true,(238743/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 2, 249],⟨areaIndex (0,5,7),true,(94349/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(94349/250000)⟩, ⟨areaIndex (1,5,8),true,(238743/1000000)⟩, ⟨areaIndex (0,5,8),true,(76309/500000)⟩,
   ⟨areaIndex (0,7,8),true,(65889/500000)⟩, ⟨areaIndex (0,3,7),true,(5651/40000)⟩, ⟨areaIndex (2,6,8),true,(131013/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(220559/1000000)⟩, ⟨areaIndex (1,2,7),true,(288907/1000000)⟩, ⟨areaIndex (1,7,8),true,(198913/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(167661/1000000)⟩, ⟨areaIndex (0,2,8),false,(30303/50000)⟩, ⟨areaIndex (7,8,9),true,(136729/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[7, 275, 267],⟨areaIndex (1,2,3),true,(474907/1000000)⟩⟩, .regular ⟨.polynomial 46,[268, 7, 258],⟨areaIndex (2,3,6),true,(406559/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[210, 19, 253],⟨areaIndex (3,5,6),true,(404259/1000000)⟩⟩, .regular ⟨.polynomial 48,[259, 172, 14],⟨areaIndex (3,8,9),true,(322907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[255, 254, 26],⟨areaIndex (5,6,7),true,(301371/1000000)⟩⟩, .regular ⟨.polynomial 50,[255, 253, 16],⟨areaIndex (5,7,9),true,(322729/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 288, 295, 290, 22],⟨areaIndex (0,3,6),true,(71417/500000)⟩⟩, .regular ⟨.polynomial 6,[20, 289, 294, 291, 23],⟨areaIndex (0,4,6),true,(178869/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[305, 274, 44, 278, 253],⟨areaIndex (2,4,9),true,(35233/250000)⟩⟩, .regular ⟨.polynomial 11,[33, 275, 288, 278, 247],⟨areaIndex (2,5,9),true,(169033/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 258, 295, 260, 238],⟨areaIndex (0,5,8),true,(152703/1000000)⟩⟩, .regular ⟨.polynomial 52,[280, 259, 1, 219, 241],⟨areaIndex (2,5,8),true,(16313/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16313/125000)⟩, ⟨areaIndex (0,5,8),true,(152703/1000000)⟩, ⟨areaIndex (2,5,9),true,(169033/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(35233/250000)⟩, ⟨areaIndex (0,4,6),true,(178869/1000000)⟩, ⟨areaIndex (0,3,6),true,(71417/500000)⟩,
   ⟨areaIndex (5,7,9),true,(322729/1000000)⟩, ⟨areaIndex (5,6,7),true,(301371/1000000)⟩, ⟨areaIndex (3,8,9),true,(322907/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(404259/1000000)⟩, ⟨areaIndex (2,3,6),true,(406559/1000000)⟩, ⟨areaIndex (1,2,3),true,(474907/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[37, 278, 301, 291, 247],⟨areaIndex (0,2,9),true,(1706/15625)⟩⟩, .regular ⟨.polynomial 24,[18, 302, 27, 6, 28, 303, 258],⟨areaIndex (6,8,9),true,(137903/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 312, 28, 18, 275, 304, 255],⟨areaIndex (2,7,8),true,(6061/40000)⟩⟩, .regular ⟨.polynomial 55,[273, 280, 5, 24, 281, 269, 199],⟨areaIndex (4,8,9),true,(111941/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 10, 293, 277, 40, 185, 200],⟨areaIndex (1,7,9),true,(300109/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 278, 281, 186, 15, 11, 201],⟨areaIndex (6,7,9),true,(195667/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 259, 300],⟨areaIndex (3,6,9),false,(275527/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 22, 269],⟨areaIndex (0,5,7),true,(377481/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[303, 302, 6],⟨areaIndex (0,8,9),true,(323903/1000000)⟩⟩, .regular ⟨.polynomial 60,[294, 4, 249],⟨areaIndex (1,5,9),true,(521873/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[279, 191, 4],⟨areaIndex (3,6,9),true,(76369/200000)⟩⟩, .regular ⟨.polynomial 42,[22],⟨areaIndex (1,2,5),true,(474907/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(474907/1000000)⟩, ⟨areaIndex (3,6,9),true,(76369/200000)⟩, ⟨areaIndex (1,5,9),true,(521873/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(323903/1000000)⟩, ⟨areaIndex (0,5,7),true,(377481/1000000)⟩, ⟨areaIndex (3,6,9),false,(275527/500000)⟩,
   ⟨areaIndex (6,7,9),true,(195667/1000000)⟩, ⟨areaIndex (1,7,9),true,(300109/1000000)⟩, ⟨areaIndex (4,8,9),true,(111941/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6061/40000)⟩, ⟨areaIndex (6,8,9),true,(137903/1000000)⟩, ⟨areaIndex (0,2,9),true,(1706/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[34, 29, 307, 45, 311, 15, 8],⟨areaIndex (4,6,9),true,(121107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[267, 233, 14, 315, 309, 282, 20],⟨areaIndex (6,7,8),true,(57687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[267, 3, 308, 19, 271, 292],⟨areaIndex (2,3,6),false,(573337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[267, 2, 309, 19, 269, 286, 257],⟨areaIndex (3,5,6),false,(375329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[44, 10, 310, 312, 318, 284, 24],⟨areaIndex (3,6,8),true,(66157/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[201, 24, 300, 303, 308, 19, 290],⟨areaIndex (2,6,9),true,(25411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[202, 280, 38, 31, 309, 20, 291],⟨areaIndex (2,8,9),true,(1742/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[4, 288, 37, 298, 328, 324, 23],⟨areaIndex (0,4,7),true,(88509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[5, 289, 38, 299, 216, 296],⟨areaIndex (2,5,7),false,(597669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[264, 287, 21, 298, 294, 286, 27],⟨areaIndex (7,8,9),true,(34187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 284, 19, 22, 278, 277],⟨areaIndex (0,2,8),false,(605953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 285, 20, 23, 305, 294, 249],⟨areaIndex (3,4,8),true,(83847/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(83847/500000)⟩, ⟨areaIndex (0,2,8),false,(605953/1000000)⟩, ⟨areaIndex (7,8,9),true,(34187/250000)⟩,
   ⟨areaIndex (2,5,7),false,(597669/1000000)⟩, ⟨areaIndex (0,4,7),true,(88509/250000)⟩, ⟨areaIndex (2,8,9),true,(1742/15625)⟩,
   ⟨areaIndex (2,6,9),true,(25411/250000)⟩, ⟨areaIndex (3,6,8),true,(66157/500000)⟩, ⟨areaIndex (3,5,6),false,(375329/500000)⟩,
   ⟨areaIndex (2,3,6),false,(573337/1000000)⟩, ⟨areaIndex (6,7,8),true,(57687/500000)⟩, ⟨areaIndex (4,6,9),true,(121107/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[8, 287, 7, 244, 311, 309, 307],⟨areaIndex (1,7,8),true,(99467/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[267, 31, 206, 250, 36, 13, 316],⟨areaIndex (1,2,7),true,(292329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[268, 32, 207, 251, 36, 302, 8],⟨areaIndex (2,6,7),true,(2779/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[269, 287, 35, 247, 37, 303, 9],⟨areaIndex (2,6,8),true,(8221/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,3, true⟩,[21, 22, 209, 297, 33, 329],⟨areaIndex (0,3,7),true,(35319/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[22, 23, 210, 298, 331, 324, 20],⟨areaIndex (0,7,8),true,(2062/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[270, 8, 290, 292, 22, 327],⟨areaIndex (0,5,8),true,(1909/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[271, 9, 291, 293, 316, 21],⟨areaIndex (1,5,8),true,(29931/125000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 2, 294],⟨areaIndex (0,5,7),true,(47211/125000)⟩⟩, .regular ⟨.polynomial 0,[7, 320, 312],⟨areaIndex (1,2,3),true,(478329/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[313, 7, 303],⟨areaIndex (2,3,6),true,(1276/3125)⟩⟩, .regular ⟨.polynomial 47,[255, 18, 298],⟨areaIndex (3,5,6),true,(101069/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(101069/250000)⟩, ⟨areaIndex (2,3,6),true,(1276/3125)⟩, ⟨areaIndex (1,2,3),true,(478329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(47211/125000)⟩, ⟨areaIndex (1,5,8),true,(29931/125000)⟩, ⟨areaIndex (0,5,8),true,(1909/12500)⟩,
   ⟨areaIndex (0,7,8),true,(2062/15625)⟩, ⟨areaIndex (0,3,7),true,(35319/250000)⟩, ⟨areaIndex (2,6,8),true,(8221/62500)⟩,
   ⟨areaIndex (2,6,7),true,(2779/12500)⟩, ⟨areaIndex (1,2,7),true,(292329/1000000)⟩, ⟨areaIndex (1,7,8),true,(99467/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[304, 217, 14],⟨areaIndex (3,8,9),true,(161463/500000)⟩⟩, .regular ⟨.polynomial 49,[300, 299, 23],⟨areaIndex (5,6,7),true,(150687/500000)⟩⟩,
   .regular ⟨.polynomial 50,[300, 298, 16],⟨areaIndex (5,7,9),true,(80687/250000)⟩⟩, .regular ⟨.polynomial 6,[19, 333, 338, 335, 67],⟨areaIndex (0,4,6),true,(179217/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[349, 318, 39, 322, 297],⟨areaIndex (2,4,9),true,(140933/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 319, 332, 322, 291],⟨areaIndex (2,5,9),true,(169899/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 302, 339, 304, 282],⟨areaIndex (0,5,8),true,(152761/1000000)⟩⟩, .regular ⟨.polynomial 52,[324, 303, 1, 263, 285],⟨areaIndex (2,5,8),true,(130699/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 345, 25, 49, 26, 346, 301],⟨areaIndex (6,8,9),true,(138421/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 355, 26, 16, 318, 347, 298],⟨areaIndex (2,7,8),true,(151613/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[316, 323, 4, 22, 324, 312, 242],⟨areaIndex (4,8,9),true,(28027/250000)⟩⟩, .regular ⟨.polynomial 56,[13, 8, 336, 320, 35, 228, 243],⟨areaIndex (1,7,9),true,(151/500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(151/500)⟩, ⟨areaIndex (4,8,9),true,(28027/250000)⟩, ⟨areaIndex (2,7,8),true,(151613/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(138421/1000000)⟩, ⟨areaIndex (2,5,8),true,(130699/1000000)⟩, ⟨areaIndex (0,5,8),true,(152761/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(169899/1000000)⟩, ⟨areaIndex (2,4,9),true,(140933/1000000)⟩, ⟨areaIndex (0,4,6),true,(179217/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(80687/250000)⟩, ⟨areaIndex (5,6,7),true,(150687/500000)⟩, ⟨areaIndex (3,8,9),true,(161463/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[12, 321, 324, 229, 13, 9, 244],⟨areaIndex (6,7,9),true,(196303/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 19, 311],⟨areaIndex (0,5,7),true,(377729/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[345, 344, 5],⟨areaIndex (0,8,9),true,(324421/1000000)⟩⟩, .regular ⟨.polynomial 60,[336, 3, 291],⟨areaIndex (1,5,9),true,(130941/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18],⟨areaIndex (1,2,5),true,(478329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[30, 25, 348, 86, 352, 12, 6],⟨areaIndex (4,6,9),true,(60711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[306, 0, 348, 14, 308, 325, 296],⟨areaIndex (3,5,6),false,(75063/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[83, 6, 349, 351, 357, 323, 18],⟨areaIndex (3,6,8),true,(132317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[240, 18, 339, 342, 347, 14, 329],⟨areaIndex (2,6,9),true,(50871/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[241, 319, 32, 25, 348, 15, 330],⟨areaIndex (2,8,9),true,(111701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[43, 327, 31, 337, 367, 363, 18],⟨areaIndex (0,4,7),true,(88731/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[302, 325, 15, 336, 332, 324, 20],⟨areaIndex (7,8,9),true,(8547/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(8547/62500)⟩, ⟨areaIndex (0,4,7),true,(88731/250000)⟩, ⟨areaIndex (2,8,9),true,(111701/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(50871/500000)⟩, ⟨areaIndex (3,6,8),true,(132317/1000000)⟩, ⟨areaIndex (3,5,6),false,(75063/100000)⟩,
   ⟨areaIndex (4,6,9),true,(60711/250000)⟩, ⟨areaIndex (1,2,5),true,(478329/1000000)⟩, ⟨areaIndex (1,5,9),true,(130941/250000)⟩,
   ⟨areaIndex (0,8,9),true,(324421/1000000)⟩, ⟨areaIndex (0,5,7),true,(377729/1000000)⟩, ⟨areaIndex (6,7,9),true,(196303/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[39, 322, 14, 16, 316, 315],⟨areaIndex (0,2,8),false,(121179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[40, 323, 15, 17, 343, 332, 287],⟨areaIndex (3,4,8),true,(167711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[7, 325, 6, 282, 349, 347, 345],⟨areaIndex (1,7,8),true,(198941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[305, 24, 244, 288, 29, 10, 354],⟨areaIndex (1,2,7),true,(73531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[306, 25, 245, 289, 29, 340, 7],⟨areaIndex (2,6,7),true,(223067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[307, 325, 28, 285, 30, 341, 8],⟨areaIndex (2,6,8),true,(131763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[59, 17, 247, 335, 368, 361, 15],⟨areaIndex (0,7,8),true,(16507/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[307, 7, 327, 329, 17, 364],⟨areaIndex (0,5,8),true,(152769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[308, 8, 328, 330, 353, 16],⟨areaIndex (1,5,8),true,(239821/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 2, 331],⟨areaIndex (0,5,7),true,(15113/40000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 357, 349],⟨areaIndex (1,2,3),true,(120031/250000)⟩⟩, .regular ⟨.polynomial 46,[350, 6, 340],⟨areaIndex (2,3,6),true,(409067/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(409067/1000000)⟩, ⟨areaIndex (1,2,3),true,(120031/250000)⟩, ⟨areaIndex (0,5,7),true,(15113/40000)⟩,
   ⟨areaIndex (1,5,8),true,(239821/1000000)⟩, ⟨areaIndex (0,5,8),true,(152769/1000000)⟩, ⟨areaIndex (0,7,8),true,(16507/125000)⟩,
   ⟨areaIndex (2,6,8),true,(131763/1000000)⟩, ⟨areaIndex (2,6,7),true,(223067/1000000)⟩, ⟨areaIndex (1,2,7),true,(73531/250000)⟩,
   ⟨areaIndex (1,7,8),true,(198941/1000000)⟩, ⟨areaIndex (3,4,8),true,(167711/1000000)⟩, ⟨areaIndex (0,2,8),false,(121179/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[292, 16, 335],⟨areaIndex (3,5,6),true,(404279/1000000)⟩⟩, .regular ⟨.polynomial 48,[341, 254, 13],⟨areaIndex (3,8,9),true,(32293/100000)⟩⟩,
   .regular ⟨.polynomial 50,[336, 334, 14],⟨areaIndex (5,7,9),true,(5043/15625)⟩⟩, .regular ⟨.polynomial 6,[16, 369, 374, 371, 103],⟨areaIndex (0,4,6),true,(22421/125000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 354, 367, 357, 326],⟨areaIndex (2,5,9),true,(170357/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 337, 374, 339, 317],⟨areaIndex (0,5,8),true,(38197/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 379, 20, 83, 21, 380, 335],⟨areaIndex (6,8,9),true,(69327/500000)⟩⟩, .regular ⟨.polynomial 55,[349, 356, 2, 17, 357, 345, 275],⟨areaIndex (4,8,9),true,(22439/200000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 5, 369, 353, 27, 261, 276],⟨areaIndex (1,7,9),true,(302993/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 354, 357, 262, 9, 6, 277],⟨areaIndex (6,7,9),true,(196571/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 15, 344],⟨areaIndex (0,5,7),true,(94461/250000)⟩⟩, .regular ⟨.polynomial 34,[378, 377, 4],⟨areaIndex (0,8,9),true,(162327/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(162327/500000)⟩, ⟨areaIndex (0,5,7),true,(94461/250000)⟩, ⟨areaIndex (6,7,9),true,(196571/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(302993/1000000)⟩, ⟨areaIndex (4,8,9),true,(22439/200000)⟩, ⟨areaIndex (6,8,9),true,(69327/500000)⟩,
   ⟨areaIndex (0,5,8),true,(38197/250000)⟩, ⟨areaIndex (2,5,9),true,(170357/1000000)⟩, ⟨areaIndex (0,4,6),true,(22421/125000)⟩,
   ⟨areaIndex (5,7,9),true,(5043/15625)⟩, ⟨areaIndex (3,8,9),true,(32293/100000)⟩, ⟨areaIndex (3,5,6),true,(404279/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[369, 3, 324],⟨areaIndex (1,5,9),true,(524757/1000000)⟩⟩, .regular ⟨.polynomial 42,[14],⟨areaIndex (1,2,5),true,(120031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[25, 20, 381, 119, 385, 45, 6],⟨areaIndex (4,6,9),true,(24313/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[339, 0, 381, 11, 341, 358, 329],⟨areaIndex (3,5,6),false,(750619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,7), 6,3,8, false⟩,[116, 6, 382, 384, 390, 356, 14],⟨areaIndex (3,6,8),true,(66159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[273, 51, 372, 375, 380, 12, 362],⟨areaIndex (2,6,9),true,(50897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[274, 352, 27, 21, 381, 13, 363],⟨areaIndex (2,8,9),true,(111813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[76, 360, 26, 370, 400, 396, 15],⟨areaIndex (0,4,7),true,(355301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[4, 355, 3, 312, 379, 377, 375],⟨areaIndex (1,7,8),true,(198943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[335, 18, 274, 318, 22, 7, 384],⟨areaIndex (1,2,7),true,(295063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[336, 19, 275, 319, 22, 370, 4],⟨areaIndex (2,6,7),true,(111693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[337, 355, 21, 315, 23, 371, 5],⟨areaIndex (2,6,8),true,(65931/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(65931/500000)⟩, ⟨areaIndex (2,6,7),true,(111693/500000)⟩, ⟨areaIndex (1,2,7),true,(295063/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(198943/1000000)⟩, ⟨areaIndex (0,4,7),true,(355301/1000000)⟩, ⟨areaIndex (2,8,9),true,(111813/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(50897/500000)⟩, ⟨areaIndex (3,6,8),true,(66159/500000)⟩, ⟨areaIndex (3,5,6),false,(750619/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(24313/100000)⟩, ⟨areaIndex (1,2,5),true,(120031/250000)⟩, ⟨areaIndex (1,5,9),true,(524757/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[89, 14, 277, 365, 398, 391, 12],⟨areaIndex (0,7,8),true,(26419/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[337, 37, 357, 359, 14, 394],⟨areaIndex (0,5,8),true,(19099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[338, 38, 358, 360, 383, 13],⟨areaIndex (1,5,8),true,(15001/62500)⟩⟩, .regular ⟨.polynomial 45,[1, 2, 361],⟨areaIndex (0,5,7),true,(377887/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 387, 379],⟨areaIndex (1,2,3),true,(481063/1000000)⟩⟩, .regular ⟨.polynomial 46,[380, 6, 370],⟨areaIndex (2,3,6),true,(204693/500000)⟩⟩,
   .regular ⟨.polynomial 47,[322, 13, 365],⟨areaIndex (3,5,6),true,(10107/25000)⟩⟩, .regular ⟨.polynomial 6,[11, 397, 402, 399, 131],⟨areaIndex (0,4,6),true,(179433/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 382, 395, 385, 354],⟨areaIndex (2,5,9),true,(85299/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 365, 402, 367, 345],⟨areaIndex (0,5,8),true,(191/1250)⟩⟩,
   .regular ⟨.polynomial 24,[10, 407, 15, 111, 16, 408, 363],⟨areaIndex (6,8,9),true,(138761/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 380, 383, 288, 5, 32, 303],⟨areaIndex (6,7,9),true,(39337/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(39337/200000)⟩, ⟨areaIndex (6,8,9),true,(138761/1000000)⟩, ⟨areaIndex (0,5,8),true,(191/1250)⟩,
   ⟨areaIndex (2,5,9),true,(85299/500000)⟩, ⟨areaIndex (0,4,6),true,(179433/1000000)⟩, ⟨areaIndex (3,5,6),true,(10107/25000)⟩,
   ⟨areaIndex (2,3,6),true,(204693/500000)⟩, ⟨areaIndex (1,2,3),true,(481063/1000000)⟩, ⟨areaIndex (0,5,7),true,(377887/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15001/62500)⟩, ⟨areaIndex (0,5,8),true,(19099/125000)⟩, ⟨areaIndex (0,7,8),true,(26419/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 59,[2, 11, 370],⟨areaIndex (0,5,7),true,(75579/200000)⟩⟩, .regular ⟨.polynomial 34,[404, 403, 2],⟨areaIndex (0,8,9),true,(324761/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(481063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[295, 73, 394, 397, 402, 6, 384],⟨areaIndex (2,6,9),true,(50911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[296, 374, 19, 13, 403, 7, 385],⟨areaIndex (2,8,9),true,(1748/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[98, 382, 18, 392, 422, 418, 9],⟨areaIndex (0,4,7),true,(355463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[356, 39, 295, 339, 13, 3, 405],⟨areaIndex (1,2,7),true,(295553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[357, 40, 296, 340, 13, 391, 3],⟨areaIndex (2,6,7),true,(111761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[358, 376, 42, 336, 14, 392, 4],⟨areaIndex (2,6,8),true,(26381/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[110, 9, 298, 386, 419, 412, 7],⟨areaIndex (0,7,8),true,(132113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[358, 58, 378, 380, 9, 415],⟨areaIndex (0,5,8),true,(76401/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 1, 381],⟨areaIndex (0,5,7),true,(75583/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75583/200000)⟩, ⟨areaIndex (0,5,8),true,(76401/500000)⟩, ⟨areaIndex (0,7,8),true,(132113/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(26381/200000)⟩, ⟨areaIndex (2,6,7),true,(111761/500000)⟩, ⟨areaIndex (1,2,7),true,(295553/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(355463/1000000)⟩, ⟨areaIndex (2,8,9),true,(1748/15625)⟩, ⟨areaIndex (2,6,9),true,(50911/500000)⟩,
   ⟨areaIndex (1,2,5),true,(481063/1000000)⟩, ⟨areaIndex (0,8,9),true,(324761/1000000)⟩, ⟨areaIndex (0,5,7),true,(75579/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[5, 407, 399],⟨areaIndex (1,2,3),true,(481553/1000000)⟩⟩, .regular ⟨.polynomial 46,[400, 5, 390],⟨areaIndex (2,3,6),true,(204761/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 416, 421, 418, 150],⟨areaIndex (0,4,6),true,(179461/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 401, 414, 404, 373],⟨areaIndex (2,5,9),true,(42681/250000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 384, 421, 386, 364],⟨areaIndex (0,5,8),true,(76403/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 426, 12, 130, 13, 427, 382],⟨areaIndex (6,8,9),true,(138809/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 399, 402, 307, 4, 51, 322],⟨areaIndex (6,7,9),true,(196733/1000000)⟩⟩, .regular ⟨.polynomial 34,[422, 421, 1],⟨areaIndex (0,8,9),true,(324809/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(481553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[313, 91, 412, 415, 420, 5, 402],⟨areaIndex (2,6,9),true,(25459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[115, 399, 14, 409, 439, 435, 7],⟨areaIndex (0,4,7),true,(355531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[373, 56, 312, 356, 10, 2, 422],⟨areaIndex (1,2,7),true,(295809/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(295809/1000000)⟩, ⟨areaIndex (0,4,7),true,(355531/1000000)⟩, ⟨areaIndex (2,6,9),true,(25459/250000)⟩,
   ⟨areaIndex (1,2,5),true,(481553/1000000)⟩, ⟨areaIndex (0,8,9),true,(324809/1000000)⟩, ⟨areaIndex (6,7,9),true,(196733/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(138809/1000000)⟩, ⟨areaIndex (0,5,8),true,(76403/500000)⟩, ⟨areaIndex (2,5,9),true,(42681/250000)⟩,
   ⟨areaIndex (0,4,6),true,(179461/1000000)⟩, ⟨areaIndex (2,3,6),true,(204761/500000)⟩, ⟨areaIndex (1,2,3),true,(481553/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[374, 57, 313, 357, 10, 408, 2],⟨areaIndex (2,6,7),true,(223581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[126, 6, 314, 402, 435, 428, 5],⟨areaIndex (0,7,8),true,(132121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 0, 396],⟨areaIndex (0,5,7),true,(377927/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 422, 414],⟨areaIndex (1,2,3),true,(481809/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[415, 3, 405],⟨areaIndex (2,3,6),true,(409581/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 431, 436, 433, 165],⟨areaIndex (0,4,6),true,(11217/62500)⟩⟩,
   .regular ⟨.polynomial 7,[3, 432, 435, 434, 166],⟨areaIndex (0,5,6),true,(66343/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 417, 430, 420, 389],⟨areaIndex (2,5,9),true,(170789/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[421, 400, 0, 360, 382],⟨areaIndex (2,5,8),true,(130899/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 66, 430, 414, 12, 322, 337],⟨areaIndex (1,7,9),true,(75981/250000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 415, 418, 323, 5, 67, 338],⟨areaIndex (6,7,9),true,(98377/500000)⟩⟩, .regular ⟨.polynomial 33,[439, 437, 0],⟨areaIndex (0,7,9),true,(191377/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(191377/500000)⟩, ⟨areaIndex (6,7,9),true,(98377/500000)⟩, ⟨areaIndex (1,7,9),true,(75981/250000)⟩,
   ⟨areaIndex (2,5,8),true,(130899/1000000)⟩, ⟨areaIndex (2,5,9),true,(170789/1000000)⟩, ⟨areaIndex (0,5,6),true,(66343/500000)⟩,
   ⟨areaIndex (0,4,6),true,(11217/62500)⟩, ⟨areaIndex (2,3,6),true,(409581/1000000)⟩, ⟨areaIndex (1,2,3),true,(481809/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(377927/1000000)⟩, ⟨areaIndex (0,7,8),true,(132121/1000000)⟩, ⟨areaIndex (2,6,7),true,(223581/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[429, 2, 384],⟨areaIndex (1,5,9),true,(65711/125000)⟩⟩, .regular ⟨.polynomial 62,[422, 4, 411],⟨areaIndex (2,4,5),true,(316899/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[415, 327, 3],⟨areaIndex (3,6,9),true,(95733/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[387, 87, 407, 409, 432, 2],⟨areaIndex (1,5,8),true,(240199/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(240199/1000000)⟩, ⟨areaIndex (3,6,9),true,(95733/250000)⟩, ⟨areaIndex (2,4,5),true,(316899/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(65711/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(11217/62500)⟩, ⟨areaIndex (0,5,6),true,(66343/500000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(191377/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(240199/1000000)⟩, ⟨areaIndex (2,3,6),true,(409581/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(316899/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(153729/500000)⟩, ⟨areaIndex (3,5,6),true,(10107/25000)⟩,
   ⟨areaIndex (3,6,9),true,(95733/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmStage1
