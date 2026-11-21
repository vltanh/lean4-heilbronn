module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120403/1000000),(163687/250000)), ((109411/1000000),(147311/500000)), ((208509/500000),(88177/100000)), ((18881/25000),(907/1000)), ((109411/1000000),(147311/500000)), ((18881/25000),(242597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((486199/1000000),(211387/250000)), ((64421/500000),(508631/1000000)), ((384541/1000000),(317841/500000)), ((1267/3125),(722101/1000000)), ((336901/500000),(1)), ((12041/100000),(729711/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(448207472049/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(807446211577/1000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(440787322307/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(53636070423/100000000000)⟩, ⟨areaIndex (2,3,5),false,(117994257877/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(861981549/1000000000)⟩, ⟨areaIndex (1,4,5),false,(147311/500000)⟩, ⟨areaIndex (1,3,5),false,(240863163883/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(78659/100000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(21929406151/25000000000)⟩,
   ⟨areaIndex (0,1,9),false,(338416874493/500000000000)⟩, ⟨areaIndex (0,1,4),false,(147311/500000)⟩, ⟨areaIndex (0,1,3),false,(91133373593/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(29629964621/250000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(18881/25000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(109411/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(18881/25000)⟩, ⟨areaIndex (1,3,4),true,(352689/500000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(105272869559/500000000000)⟩, ⟨areaIndex (0,4,7),true,(36769596847/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(25123/250000)⟩, ⟨areaIndex (0,3,4),true,(33866626407/125000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(53903232991/250000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109411/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (448207472049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807446211577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (440787322307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (53636070423/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (117994257877/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861981549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (240863163883/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (78659/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21929406151/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (338416874493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (91133373593/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (29629964621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352689/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (105272869559/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (36769596847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (25123/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33866626407/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53903232991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 1 3 4 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 3 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 7 2 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 2 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 8 0 1 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 0 2 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 1 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 0 2 3 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,1,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 3 2 5 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 5 0 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 3 4 5 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 2 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 8 9 0 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 3 2 4 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 5 2 3 4 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 5 2 3 4 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 8 0 3 4 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 7 0 2 3 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 7 0 2 3 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,2,3,5)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (2,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 23],⟨areaIndex (0,7,8),false,(277327/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 47, 53, 51, 15],⟨areaIndex (0,2,5),true,(20269/200000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 46, 54, 49, 15],⟨areaIndex (0,3,5),true,(173591/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 40, 55, 43, 17],⟨areaIndex (1,2,5),true,(131927/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 29, 53, 32, 10],⟨areaIndex (0,2,8),true,(18083/125000)⟩⟩, .regular ⟨.polynomial 5,[55, 28, 0, 34, 9],⟨areaIndex (0,2,7),true,(18177/125000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 31, 34, 32, 12],⟨areaIndex (2,5,8),true,(23969/200000)⟩⟩, .regular ⟨.polynomial 7,[37, 30, 36, 0, 11],⟨areaIndex (2,5,7),true,(151731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 36, 53, 39, 19],⟨areaIndex (3,4,8),true,(159753/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 37, 54, 39, 20],⟨areaIndex (3,5,8),true,(27057/200000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 30, 54, 47, 17],⟨areaIndex (0,3,5),true,(133877/500000)⟩⟩, .regular ⟨.polynomial 11,[39, 27, 32, 2, 14],⟨areaIndex (3,8,9),true,(79991/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(79991/500000)⟩, ⟨areaIndex (0,3,5),true,(133877/500000)⟩, ⟨areaIndex (3,5,8),true,(27057/200000)⟩,
   ⟨areaIndex (3,4,8),true,(159753/1000000)⟩, ⟨areaIndex (2,5,7),true,(151731/1000000)⟩, ⟨areaIndex (2,5,8),true,(23969/200000)⟩,
   ⟨areaIndex (0,2,7),true,(18177/125000)⟩, ⟨areaIndex (0,2,8),true,(18083/125000)⟩, ⟨areaIndex (1,2,5),true,(131927/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(173591/1000000)⟩, ⟨areaIndex (0,2,5),true,(20269/200000)⟩, ⟨areaIndex (0,7,8),false,(277327/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 28, 54, 33, 14],⟨areaIndex (0,8,9),true,(20977/200000)⟩⟩, .regular ⟨.polynomial 13,[4, 64, 29, 67, 1, 66, 13],⟨areaIndex (0,1,8),true,(7927/62500)⟩⟩,
   .regular ⟨.polynomial 14,[5, 62, 30, 64, 2, 63, 14],⟨areaIndex (0,2,8),true,(103463/500000)⟩⟩, .regular ⟨.polynomial 15,[31, 65, 36, 62, 39, 60, 24],⟨areaIndex (2,4,8),true,(105569/500000)⟩⟩,
   .regular ⟨.polynomial 15,[32, 66, 37, 63, 40, 61, 19],⟨areaIndex (0,3,9),true,(188389/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 58, 33, 11, 38, 60, 16],⟨areaIndex (2,4,9),true,(12181/40000)⟩⟩,
   .regular ⟨.polynomial 17,[47, 5, 41, 1, 46, 59, 28],⟨areaIndex (3,7,8),true,(101933/1000000)⟩⟩, .regular ⟨.polynomial 18,[51, 4, 60, 58, 70, 42, 20],⟨areaIndex (0,1,7),true,(120123/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 38, 9, 4, 18, 11, 25],⟨areaIndex (0,4,8),true,(29083/200000)⟩⟩, .regular ⟨.polynomial 20,[61, 39, 58, 5, 17, 12, 26],⟨areaIndex (1,4,8),true,(109371/500000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 38, 50, 64, 67, 4, 22],⟨areaIndex (0,2,8),true,(218451/1000000)⟩⟩, .regular ⟨.polynomial 22,[73, 40, 70, 46, 72, 4, 29],⟨areaIndex (0,7,8),true,(32401/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32401/250000)⟩, ⟨areaIndex (0,2,8),true,(218451/1000000)⟩, ⟨areaIndex (1,4,8),true,(109371/500000)⟩,
   ⟨areaIndex (0,4,8),true,(29083/200000)⟩, ⟨areaIndex (0,1,7),true,(120123/1000000)⟩, ⟨areaIndex (3,7,8),true,(101933/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(12181/40000)⟩, ⟨areaIndex (0,3,9),true,(188389/500000)⟩, ⟨areaIndex (2,4,8),true,(105569/500000)⟩,
   ⟨areaIndex (0,2,8),true,(103463/500000)⟩, ⟨areaIndex (0,1,8),true,(7927/62500)⟩, ⟨areaIndex (0,8,9),true,(20977/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 65, 71, 56, 77, 43, 38],⟨areaIndex (4,7,9),true,(27699/200000)⟩⟩, .regular ⟨.polynomial 24,[62, 66, 14, 57, 77, 44, 39],⟨areaIndex (5,7,9),true,(35589/250000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 42, 73, 47, 75, 14, 32],⟨areaIndex (0,8,9),true,(202587/1000000)⟩⟩, .regular ⟨.polynomial 26,[47, 48, 53, 15, 57, 43, 33],⟨areaIndex (5,8,9),true,(66791/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 73, 63],⟨areaIndex (0,1,3),true,(4888/15625)⟩⟩, .regular ⟨.polynomial 28,[9, 70, 61],⟨areaIndex (0,1,9),true,(306123/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 71, 52],⟨areaIndex (0,2,9),true,(41427/125000)⟩⟩, .regular ⟨.polynomial 30,[76, 7, 12],⟨areaIndex (0,3,7),true,(324537/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[77, 5, 20],⟨areaIndex (0,3,9),true,(455569/1000000)⟩⟩, .regular ⟨.polynomial 32,[62, 56, 14],⟨areaIndex (2,3,8),true,(287933/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 56, 8],⟨areaIndex (2,5,9),true,(387087/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 23, 7],⟨areaIndex (3,5,9),true,(428849/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(428849/1000000)⟩, ⟨areaIndex (2,5,9),true,(387087/1000000)⟩, ⟨areaIndex (2,3,8),true,(287933/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(455569/1000000)⟩, ⟨areaIndex (0,3,7),true,(324537/1000000)⟩, ⟨areaIndex (0,2,9),true,(41427/125000)⟩,
   ⟨areaIndex (0,1,9),true,(306123/1000000)⟩, ⟨areaIndex (0,1,3),true,(4888/15625)⟩, ⟨areaIndex (5,8,9),true,(66791/500000)⟩,
   ⟨areaIndex (0,8,9),true,(202587/1000000)⟩, ⟨areaIndex (5,7,9),true,(35589/250000)⟩, ⟨areaIndex (4,7,9),true,(27699/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[76],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 36,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 37,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[51, 71, 80, 19, 6, 73],⟨areaIndex (3,7,9),true,(100933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[52, 72, 81, 20, 19, 18, 56],⟨areaIndex (4,7,8),true,(117479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[52, 70, 9, 35, 85, 67, 61],⟨areaIndex (4,5,7),true,(102441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[53, 8, 87, 19, 89, 73],⟨areaIndex (3,4,8),true,(162513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[54, 9, 88, 20, 32, 73],⟨areaIndex (3,5,8),true,(83981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[55, 10, 89, 21, 88, 70, 64],⟨areaIndex (4,5,8),true,(19141/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[55, 67, 86, 39, 34, 75, 9],⟨areaIndex (3,5,7),true,(183417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[52, 3, 30, 12, 101, 17, 99],⟨areaIndex (0,1,8),true,(19041/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[53, 4, 31, 13, 53],⟨areaIndex (2,3,8),false,(488331/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(488331/1000000)⟩, ⟨areaIndex (0,1,8),true,(19041/125000)⟩, ⟨areaIndex (3,5,7),true,(183417/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19141/200000)⟩, ⟨areaIndex (3,5,8),true,(83981/500000)⟩, ⟨areaIndex (3,4,8),true,(162513/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(102441/1000000)⟩, ⟨areaIndex (4,7,8),true,(117479/1000000)⟩, ⟨areaIndex (3,7,9),true,(100933/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[54, 5, 32, 14, 78, 74],⟨areaIndex (2,5,8),true,(112291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[11, 5, 0, 15, 55, 75],⟨areaIndex (2,4,8),false,(39109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[2, 31, 73, 79, 99, 97, 29],⟨areaIndex (0,4,7),true,(45993/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 32, 74, 80, 82, 35],⟨areaIndex (2,4,7),true,(86189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 33, 75, 81, 82, 3],⟨areaIndex (2,5,7),true,(186601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[54, 68, 75, 76, 108, 6, 23],⟨areaIndex (0,1,7),true,(149531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[54, 70, 42, 11, 25, 107, 24],⟨areaIndex (0,1,8),true,(91367/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[55, 71, 43, 12, 105, 104, 24],⟨areaIndex (0,2,8),true,(76709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[56, 72, 44, 13, 24, 5, 97],⟨areaIndex (0,7,8),true,(72499/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[57, 73, 45, 14, 87, 83, 22],⟨areaIndex (2,5,8),true,(133367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[58, 74, 46, 15, 12, 16, 32],⟨areaIndex (5,7,8),true,(73609/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 82],⟨areaIndex (0,2,3),true,(46553/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(46553/62500)⟩, ⟨areaIndex (5,7,8),true,(73609/500000)⟩, ⟨areaIndex (2,5,8),true,(133367/500000)⟩,
   ⟨areaIndex (0,7,8),true,(72499/500000)⟩, ⟨areaIndex (0,2,8),true,(76709/250000)⟩, ⟨areaIndex (0,1,8),true,(91367/500000)⟩,
   ⟨areaIndex (0,1,7),true,(149531/1000000)⟩, ⟨areaIndex (2,5,7),true,(186601/1000000)⟩, ⟨areaIndex (2,4,7),true,(86189/500000)⟩,
   ⟨areaIndex (0,4,7),true,(45993/250000)⟩, ⟨areaIndex (2,4,8),false,(39109/100000)⟩, ⟨areaIndex (2,5,8),true,(112291/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[83, 19],⟨areaIndex (2,3,4),true,(717329/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 106, 96],⟨areaIndex (0,1,3),true,(184367/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 103, 94],⟨areaIndex (0,1,9),true,(335531/1000000)⟩⟩, .regular ⟨.polynomial 41,[99, 95, 23],⟨areaIndex (1,3,9),true,(286933/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 6, 20],⟨areaIndex (2,3,8),false,(29519/62500)⟩⟩, .regular ⟨.polynomial 43,[13, 87, 40],⟨areaIndex (2,4,9),true,(403873/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 88, 40],⟨areaIndex (2,5,9),true,(421957/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 90, 11, 96, 2],⟨areaIndex (0,2,7),true,(51771/250000)⟩⟩,
   .regular ⟨.polynomial 45,[108, 10, 31, 34, 30],⟨areaIndex (1,2,8),true,(170619/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 89, 58, 8, 31],⟨areaIndex (0,3,4),true,(57627/200000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 36, 115, 9, 81],⟨areaIndex (3,4,8),true,(21329/125000)⟩⟩, .regular ⟨.polynomial 47,[97, 87, 5, 26, 21],⟨areaIndex (4,5,9),true,(15877/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(15877/125000)⟩, ⟨areaIndex (3,4,8),true,(21329/125000)⟩, ⟨areaIndex (0,3,4),true,(57627/200000)⟩,
   ⟨areaIndex (1,2,8),true,(170619/1000000)⟩, ⟨areaIndex (0,2,7),true,(51771/250000)⟩, ⟨areaIndex (2,5,9),true,(421957/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(403873/1000000)⟩, ⟨areaIndex (2,3,8),false,(29519/62500)⟩, ⟨areaIndex (1,3,9),true,(286933/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(335531/1000000)⟩, ⟨areaIndex (0,1,3),true,(184367/500000)⟩, ⟨areaIndex (2,3,4),true,(717329/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[124, 102, 61, 35, 80],⟨areaIndex (0,2,5),true,(75219/500000)⟩⟩, .regular ⟨.polynomial 49,[0, 93, 117, 103, 34],⟨areaIndex (0,3,5),true,(55051/200000)⟩⟩,
   .regular ⟨.polynomial 11,[40, 90, 95, 3, 24],⟨areaIndex (3,8,9),true,(47549/250000)⟩⟩, .regular ⟨.polynomial 50,[42, 107, 116, 11, 87],⟨areaIndex (3,7,9),true,(102023/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[92, 16, 97, 6, 10, 121, 85],⟨areaIndex (2,4,8),true,(47603/200000)⟩⟩, .regular ⟨.polynomial 15,[93, 17, 98, 7, 11, 122, 27],⟨areaIndex (0,3,9),true,(95743/200000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 18, 99, 4, 11, 123, 87],⟨areaIndex (2,5,8),true,(274013/1000000)⟩⟩, .regular ⟨.polynomial 17,[108, 52, 102, 1, 45, 120, 89],⟨areaIndex (3,7,8),true,(129883/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 113, 19, 132, 10, 43, 88],⟨areaIndex (0,2,4),true,(237267/1000000)⟩⟩, .regular ⟨.polynomial 53,[36, 108, 97, 111, 9, 47, 87],⟨areaIndex (5,8,9),true,(134237/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[114, 26, 123, 13, 19, 105, 83],⟨areaIndex (0,1,7),true,(168689/1000000)⟩⟩, .regular ⟨.polynomial 19,[23, 38, 9, 6, 10, 12, 45],⟨areaIndex (0,4,8),true,(179129/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(179129/1000000)⟩, ⟨areaIndex (0,1,7),true,(168689/1000000)⟩, ⟨areaIndex (5,8,9),true,(134237/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(237267/1000000)⟩, ⟨areaIndex (3,7,8),true,(129883/1000000)⟩, ⟨areaIndex (2,5,8),true,(274013/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(95743/200000)⟩, ⟨areaIndex (2,4,8),true,(47603/200000)⟩, ⟨areaIndex (3,7,9),true,(102023/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47549/250000)⟩, ⟨areaIndex (0,3,5),true,(55051/200000)⟩, ⟨areaIndex (0,2,5),true,(75219/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[124, 39, 121, 7, 47, 13, 46],⟨areaIndex (1,4,8),true,(280117/1000000)⟩⟩, .regular ⟨.polynomial 54,[25, 26, 11, 108, 12, 5, 47],⟨areaIndex (0,7,8),true,(21333/125000)⟩⟩,
   .regular ⟨.polynomial 24,[123, 127, 12, 118, 138, 10, 100],⟨areaIndex (5,7,9),true,(9029/62500)⟩⟩, .regular ⟨.polynomial 55,[27, 5, 13, 108, 14, 12, 49],⟨areaIndex (0,8,9),true,(45291/200000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 129, 110],⟨areaIndex (0,2,9),true,(98271/250000)⟩⟩, .regular ⟨.polynomial 31,[134, 1, 14],⟨areaIndex (0,3,9),true,(509651/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 113, 10],⟨areaIndex (2,3,8),true,(315883/1000000)⟩⟩, .regular ⟨.polynomial 56,[47, 11, 32],⟨areaIndex (3,5,7),true,(445063/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31],⟨areaIndex (2,4,5),false,(282671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[105, 125, 134, 10, 9, 8, 109],⟨areaIndex (4,7,8),true,(26109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[105, 3, 139, 38, 24, 33],⟨areaIndex (3,4,8),true,(179813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[106, 4, 140, 39, 21, 125],⟨areaIndex (3,5,8),true,(35839/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(35839/200000)⟩, ⟨areaIndex (3,4,8),true,(179813/1000000)⟩, ⟨areaIndex (4,7,8),true,(26109/200000)⟩,
   ⟨areaIndex (2,4,5),false,(282671/1000000)⟩, ⟨areaIndex (3,5,7),true,(445063/1000000)⟩, ⟨areaIndex (2,3,8),true,(315883/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(509651/1000000)⟩, ⟨areaIndex (0,2,9),true,(98271/250000)⟩, ⟨areaIndex (0,8,9),true,(45291/200000)⟩,
   ⟨areaIndex (5,7,9),true,(9029/62500)⟩, ⟨areaIndex (0,7,8),true,(21333/125000)⟩, ⟨areaIndex (1,4,8),true,(280117/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[107, 5, 141, 40, 6, 123],⟨areaIndex (3,8,9),true,(12087/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[106, 0, 9, 142, 141, 117, 25],⟨areaIndex (4,5,8),true,(97021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, false⟩,[104, 3, 21, 7, 109, 28],⟨areaIndex (0,3,8),false,(51981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[105, 4, 22, 8, 105],⟨areaIndex (2,3,8),false,(222077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[106, 5, 23, 9, 106],⟨areaIndex (3,4,8),false,(77021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[107, 6, 24, 10, 63, 121],⟨areaIndex (3,5,8),false,(290093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[64, 6, 23, 11, 142, 65],⟨areaIndex (1,2,8),true,(11341/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[65, 7, 24, 12, 109, 129],⟨areaIndex (2,4,8),false,(1751/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[66, 8, 25, 13, 66],⟨areaIndex (2,5,8),false,(205961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 25, 128, 134, 160, 43, 50],⟨areaIndex (0,1,7),true,(42381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, false⟩,[6, 26, 129, 135, 117, 7],⟨areaIndex (0,3,7),false,(4427/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[7, 27, 130, 136, 147, 4],⟨areaIndex (1,2,7),true,(96413/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96413/1000000)⟩, ⟨areaIndex (0,3,7),false,(4427/8000)⟩, ⟨areaIndex (0,1,7),true,(42381/250000)⟩,
   ⟨areaIndex (2,5,8),false,(205961/500000)⟩, ⟨areaIndex (2,4,8),false,(1751/5000)⟩, ⟨areaIndex (1,2,8),true,(11341/62500)⟩,
   ⟨areaIndex (3,5,8),false,(290093/1000000)⟩, ⟨areaIndex (3,4,8),false,(77021/250000)⟩, ⟨areaIndex (2,3,8),false,(222077/500000)⟩,
   ⟨areaIndex (0,3,8),false,(51981/250000)⟩, ⟨areaIndex (4,5,8),true,(97021/1000000)⟩, ⟨areaIndex (3,8,9),true,(12087/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[8, 28, 131, 137, 138, 29],⟨areaIndex (2,5,7),true,(26939/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[9, 29, 132, 138, 115, 8],⟨areaIndex (3,4,7),false,(141379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[10, 30, 133, 139, 5, 14],⟨areaIndex (5,7,8),false,(201899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[112, 126, 133, 134, 137, 13, 39],⟨areaIndex (4,5,7),true,(21541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 18, 32, 17, 142, 138, 3],⟨areaIndex (2,5,8),true,(296341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[113, 129, 16, 18, 53, 32, 24],⟨areaIndex (0,2,8),true,(345657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[114, 130, 17, 19, 22, 2, 27],⟨areaIndex (5,7,8),true,(162437/1000000)⟩⟩, .regular ⟨.polynomial 0,[29, 138],⟨areaIndex (0,2,3),true,(385257/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 157, 148],⟨areaIndex (0,1,9),true,(88881/250000)⟩⟩, .regular ⟨.polynomial 57,[9, 153, 146],⟨areaIndex (1,2,3),true,(282413/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 41, 23],⟨areaIndex (2,3,4),true,(733711/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 6, 23],⟨areaIndex (2,3,5),true,(791419/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(791419/1000000)⟩, ⟨areaIndex (2,3,4),true,(733711/1000000)⟩, ⟨areaIndex (1,2,3),true,(282413/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(88881/250000)⟩, ⟨areaIndex (0,2,3),true,(385257/500000)⟩, ⟨areaIndex (5,7,8),true,(162437/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(345657/1000000)⟩, ⟨areaIndex (2,5,8),true,(296341/1000000)⟩, ⟨areaIndex (4,5,7),true,(21541/200000)⟩,
   ⟨areaIndex (5,7,8),false,(201899/1000000)⟩, ⟨areaIndex (3,4,7),false,(141379/250000)⟩, ⟨areaIndex (2,5,7),true,(26939/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[82, 7, 24],⟨areaIndex (2,3,8),false,(53933/125000)⟩⟩, .regular ⟨.polynomial 59,[0, 150, 144],⟨areaIndex (3,7,8),false,(30683/125000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 42, 28],⟨areaIndex (3,4,7),true,(440241/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 43, 8],⟨areaIndex (3,5,7),true,(94303/200000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 147, 10, 153, 3],⟨areaIndex (0,2,7),true,(48117/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 12, 88, 34, 87],⟨areaIndex (1,2,8),true,(189439/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 149, 155, 13, 5],⟨areaIndex (2,5,7),true,(234461/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 147, 53, 8, 89],⟨areaIndex (0,3,4),true,(30167/100000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 37, 173, 9, 139],⟨areaIndex (3,4,8),true,(23303/125000)⟩⟩, .regular ⟨.polynomial 9,[55, 38, 174, 9, 140],⟨areaIndex (3,5,8),true,(18303/100000)⟩⟩,
   .regular ⟨.polynomial 9,[141, 28, 175, 10, 39],⟨areaIndex (0,3,5),false,(572557/1000000)⟩⟩, .regular ⟨.polynomial 62,[50, 151, 175, 12, 38],⟨areaIndex (0,3,4),true,(9983/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(9983/31250)⟩, ⟨areaIndex (0,3,5),false,(572557/1000000)⟩, ⟨areaIndex (3,5,8),true,(18303/100000)⟩,
   ⟨areaIndex (3,4,8),true,(23303/125000)⟩, ⟨areaIndex (0,3,4),true,(30167/100000)⟩, ⟨areaIndex (2,5,7),true,(234461/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(189439/1000000)⟩, ⟨areaIndex (0,2,7),true,(48117/200000)⟩, ⟨areaIndex (3,5,7),true,(94303/200000)⟩,
   ⟨areaIndex (3,4,7),true,(440241/1000000)⟩, ⟨areaIndex (3,7,8),false,(30683/125000)⟩, ⟨areaIndex (2,3,8),false,(53933/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[184, 12, 58, 95, 140],⟨areaIndex (0,2,5),true,(156103/1000000)⟩⟩, .regular ⟨.polynomial 10,[185, 153, 177, 170, 2],⟨areaIndex (1,4,5),true,(68889/500000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 154, 178, 14, 41],⟨areaIndex (0,3,5),true,(155869/500000)⟩⟩, .regular ⟨.polynomial 49,[2, 155, 179, 15, 4],⟨areaIndex (2,4,5),true,(30781/200000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 21, 9, 38, 31],⟨areaIndex (4,5,7),true,(115913/1000000)⟩⟩, .regular ⟨.polynomial 64,[166, 43, 160, 14, 15],⟨areaIndex (2,4,7),true,(3379/15625)⟩⟩,
   .regular ⟨.polynomial 65,[167, 23, 161, 14, 16],⟨areaIndex (2,5,7),true,(60047/250000)⟩⟩, .regular ⟨.polynomial 66,[48, 45, 162, 10, 35],⟨areaIndex (3,7,8),true,(167259/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[49, 156, 161, 11, 36],⟨areaIndex (3,8,9),true,(29051/125000)⟩⟩, .regular ⟨.polynomial 67,[11, 47, 1, 43, 30],⟨areaIndex (3,4,8),true,(198719/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 187, 48, 26, 165, 10, 35],⟨areaIndex (2,4,8),true,(271801/1000000)⟩⟩, .regular ⟨.polynomial 69,[1, 10, 0, 8, 52, 187, 149],⟨areaIndex (0,5,8),true,(84183/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(84183/500000)⟩, ⟨areaIndex (2,4,8),true,(271801/1000000)⟩, ⟨areaIndex (3,4,8),true,(198719/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(29051/125000)⟩, ⟨areaIndex (3,7,8),true,(167259/1000000)⟩, ⟨areaIndex (2,5,7),true,(60047/250000)⟩,
   ⟨areaIndex (2,4,7),true,(3379/15625)⟩, ⟨areaIndex (4,5,7),true,(115913/1000000)⟩, ⟨areaIndex (2,4,5),true,(30781/200000)⟩,
   ⟨areaIndex (0,3,5),true,(155869/500000)⟩, ⟨areaIndex (1,4,5),true,(68889/500000)⟩, ⟨areaIndex (0,2,5),true,(156103/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[28, 10, 25, 196, 12, 107, 152],⟨areaIndex (0,2,4),true,(273519/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 108, 2, 182, 54, 11, 151],⟨areaIndex (1,5,8),true,(352953/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[178, 32, 187, 20, 29, 169, 147],⟨areaIndex (0,1,7),true,(184797/1000000)⟩⟩, .regular ⟨.polynomial 71,[167, 33, 191, 56, 12, 4, 42],⟨areaIndex (0,3,4),true,(88763/250000)⟩⟩,
   .regular ⟨.polynomial 72,[32, 11, 13, 10, 15, 25, 110],⟨areaIndex (0,4,7),true,(248567/1000000)⟩⟩, .regular ⟨.polynomial 73,[33, 55, 58, 0, 194, 11, 39],⟨areaIndex (0,2,8),true,(176137/500000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 56, 2, 173, 5, 10, 156],⟨areaIndex (0,7,8),true,(208073/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 172, 15, 10, 31, 167, 157],⟨areaIndex (5,8,9),true,(19623/125000)⟩⟩,
   .regular ⟨.polynomial 74,[36, 17, 114],⟨areaIndex (0,2,5),true,(43813/250000)⟩⟩, .regular ⟨.polynomial 30,[198, 2, 13],⟨areaIndex (0,3,7),true,(117083/250000)⟩⟩,
   .regular ⟨.polynomial 75,[116, 183, 15],⟨areaIndex (3,5,7),false,(143453/250000)⟩⟩, .regular ⟨.polynomial 32,[184, 178, 15],⟨areaIndex (2,3,8),true,(353259/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(353259/1000000)⟩, ⟨areaIndex (3,5,7),false,(143453/250000)⟩, ⟨areaIndex (0,3,7),true,(117083/250000)⟩,
   ⟨areaIndex (0,2,5),true,(43813/250000)⟩, ⟨areaIndex (5,8,9),true,(19623/125000)⟩, ⟨areaIndex (0,7,8),true,(208073/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(176137/500000)⟩, ⟨areaIndex (0,4,7),true,(248567/1000000)⟩, ⟨areaIndex (0,3,4),true,(88763/250000)⟩,
   ⟨areaIndex (0,1,7),true,(184797/1000000)⟩, ⟨areaIndex (1,5,8),true,(352953/1000000)⟩, ⟨areaIndex (0,2,4),true,(273519/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[168, 188, 197, 9, 12, 10, 4],⟨areaIndex (5,7,8),true,(92737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, true⟩,[168, 186, 3, 32, 4, 22],⟨areaIndex (0,5,7),true,(179069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,5,7, true⟩,[169, 2, 203, 8, 0, 19, 3],⟨areaIndex (5,7,8),false,(46077/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(46077/250000)⟩, ⟨areaIndex (0,5,7),true,(179069/1000000)⟩, ⟨areaIndex (5,7,8),true,(92737/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (5,7,8)) (low := (92737/500000))
    (high := (46077/250000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmmmStage0
