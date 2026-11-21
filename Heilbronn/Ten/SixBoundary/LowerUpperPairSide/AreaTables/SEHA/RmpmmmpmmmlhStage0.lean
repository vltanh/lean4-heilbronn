module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((182493/500000),(610109/1000000)), ((21139/200000),(69629/200000)), ((639127/1000000),(881577/1000000)), ((76419/100000),(907/1000)), ((1717/12500),(25139/62500)), ((76419/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160409/250000),(86617/100000)), ((219779/500000),(667279/1000000)), ((223199/1000000),(74189/125000)), ((19877/50000),(799503/1000000)), ((789353/1000000),(1)), ((119863/1000000),(232591/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499713945777/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806727171/1000000000)⟩, ⟨areaIndex (2,5,7),false,(653519025433/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(51526023093/100000000000)⟩, ⟨areaIndex (2,3,5),false,(940561189/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(17402138473/20000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(27501503819/50000000000)⟩,
   ⟨areaIndex (0,3,5),false,(317507/500000)⟩, ⟨areaIndex (0,1,7),false,(27418078109/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(76419/100000)⟩,
   ⟨areaIndex (2,3,4),true,(48473976907/100000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(75779289131/200000000000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(76419/100000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(155032013727/250000000000)⟩, ⟨areaIndex (0,1,9),true,(202764447223/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(20358993339/50000000000)⟩, ⟨areaIndex (0,1,2),true,(26551089063/250000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (499713945777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806727171/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (653519025433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (51526023093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940561189/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17402138473/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (27501503819/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (317507/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (27418078109/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (48473976907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (75779289131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (155032013727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (202764447223/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (20358993339/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (26551089063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 1 3 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 5 0 3 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 6 3 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 7 0 1 3 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,6,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (5,7,8,9)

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

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,6) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (5,6,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (5,7,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,6) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 9 1 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 2 3 5 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,6,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22, 15],⟨areaIndex (3,5,7),false,(54341/125000)⟩⟩, .regular ⟨.polynomial 1,[62, 33, 56, 46, 11],⟨areaIndex (0,2,9),true,(24333/250000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 34, 47, 37, 12],⟨areaIndex (2,5,9),true,(139793/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 36, 58, 45, 13],⟨areaIndex (0,3,7),true,(27533/200000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 29, 58, 36, 8],⟨areaIndex (0,3,9),true,(15161/31250)⟩⟩, .regular ⟨.polynomial 5,[49, 38, 47, 41, 15],⟨areaIndex (3,4,7),true,(145737/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 39, 48, 41, 16],⟨areaIndex (3,5,7),true,(204811/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 38, 48, 43, 16],⟨areaIndex (3,4,8),true,(130357/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 22, 46, 24, 8],⟨areaIndex (1,5,8),true,(24959/125000)⟩⟩, .regular ⟨.polynomial 9,[44, 25, 38, 2, 11],⟨areaIndex (3,5,8),true,(27579/200000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 25, 7, 3, 11],⟨areaIndex (2,5,7),true,(299779/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 25, 8, 1, 12],⟨areaIndex (2,5,8),true,(111991/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(111991/1000000)⟩, ⟨areaIndex (2,5,7),true,(299779/1000000)⟩, ⟨areaIndex (3,5,8),true,(27579/200000)⟩,
   ⟨areaIndex (1,5,8),true,(24959/125000)⟩, ⟨areaIndex (3,4,8),true,(130357/1000000)⟩, ⟨areaIndex (3,5,7),true,(204811/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145737/1000000)⟩, ⟨areaIndex (0,3,9),true,(15161/31250)⟩, ⟨areaIndex (0,3,7),true,(27533/200000)⟩,
   ⟨areaIndex (2,5,9),true,(139793/1000000)⟩, ⟨areaIndex (0,2,9),true,(24333/250000)⟩, ⟨areaIndex (3,5,7),false,(54341/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 26, 37, 28, 12],⟨areaIndex (3,5,8),true,(83637/500000)⟩⟩, .regular ⟨.polynomial 13,[55, 2, 52, 46, 12],⟨areaIndex (1,2,7),true,(53149/250000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 39, 52, 46, 19],⟨areaIndex (2,5,9),true,(8859/62500)⟩⟩, .regular ⟨.polynomial 15,[2, 71, 29, 75, 36, 74, 16],⟨areaIndex (0,1,8),true,(60573/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 69, 32, 71, 4, 12, 28],⟨areaIndex (2,7,8),true,(79501/500000)⟩⟩, .regular ⟨.polynomial 17,[33, 12, 31, 13, 32, 70, 29],⟨areaIndex (7,8,9),true,(66037/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 9, 41, 77, 71, 57, 24],⟨areaIndex (0,7,8),true,(50839/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 47, 34, 53, 41, 49, 20],⟨areaIndex (2,6,7),true,(130821/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 36, 73, 59, 4, 13, 31],⟨areaIndex (1,3,8),true,(231299/1000000)⟩⟩, .regular ⟨.polynomial 21,[74, 72, 13],⟨areaIndex (0,3,4),true,(316357/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 71, 9],⟨areaIndex (0,3,5),true,(176637/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 65, 56],⟨areaIndex (1,2,3),true,(99649/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(99649/250000)⟩, ⟨areaIndex (0,3,5),true,(176637/500000)⟩, ⟨areaIndex (0,3,4),true,(316357/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(231299/1000000)⟩, ⟨areaIndex (2,6,7),true,(130821/1000000)⟩, ⟨areaIndex (0,7,8),true,(50839/500000)⟩,
   ⟨areaIndex (7,8,9),true,(66037/500000)⟩, ⟨areaIndex (2,7,8),true,(79501/500000)⟩, ⟨areaIndex (0,1,8),true,(60573/500000)⟩,
   ⟨areaIndex (2,5,9),true,(8859/62500)⟩, ⟨areaIndex (1,2,7),true,(53149/250000)⟩, ⟨areaIndex (3,5,8),true,(83637/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 4, 48],⟨areaIndex (2,3,6),true,(316821/1000000)⟩⟩, .regular ⟨.polynomial 25,[48, 47, 7],⟨areaIndex (3,8,9),true,(159037/500000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 40, 8],⟨areaIndex (5,7,9),true,(159037/500000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(99649/250000)⟩⟩,
   .regular ⟨.polynomial 28,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[41, 16, 78, 82, 86, 71, 68],⟨areaIndex (1,7,8),true,(115007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[42, 17, 79, 83, 78, 54, 48],⟨areaIndex (6,7,8),true,(1503/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[42, 47, 12, 80, 9, 57, 25],⟨areaIndex (3,4,8),true,(69841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[42, 65, 74, 18, 40, 38],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[40, 1, 74, 12, 92, 10, 85],⟨areaIndex (0,5,8),true,(60409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[1, 52, 71, 74, 79, 19, 61],⟨areaIndex (2,6,9),true,(98469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 51, 5, 26, 79, 61, 29],⟨areaIndex (3,4,8),true,(162913/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(162913/1000000)⟩, ⟨areaIndex (2,6,9),true,(98469/1000000)⟩, ⟨areaIndex (0,5,8),true,(60409/500000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(69841/500000)⟩, ⟨areaIndex (6,7,8),true,(1503/12500)⟩,
   ⟨areaIndex (1,7,8),true,(115007/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(99649/250000)⟩,
   ⟨areaIndex (5,7,9),true,(159037/500000)⟩, ⟨areaIndex (3,8,9),true,(159037/500000)⟩, ⟨areaIndex (2,3,6),true,(316821/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[39, 56, 24, 67, 63, 55, 9],⟨areaIndex (7,8,9),true,(133623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[38, 10, 59, 30, 12, 67, 2],⟨areaIndex (2,6,7),true,(36527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[39, 11, 60, 31, 39],⟨areaIndex (3,5,7),false,(197827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[40, 53, 13, 26, 99, 98, 95],⟨areaIndex (0,1,8),true,(75989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[41, 54, 14, 27, 75, 25],⟨areaIndex (2,5,8),true,(58743/500000)⟩⟩, .regular ⟨.polynomial 29,[94, 7, 28],⟨areaIndex (0,3,5),true,(95273/250000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 4, 66],⟨areaIndex (2,3,6),true,(73727/200000)⟩⟩, .regular ⟨.polynomial 31,[2, 26, 59],⟨areaIndex (2,5,7),true,(23093/62500)⟩⟩,
   .regular ⟨.polynomial 32,[61, 60, 13],⟨areaIndex (5,6,7),true,(957/3125)⟩⟩, .regular ⟨.polynomial 33,[61, 59, 8],⟨areaIndex (5,7,9),true,(319623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 78, 91, 81, 56],⟨areaIndex (2,5,9),true,(7791/50000)⟩⟩, .regular ⟨.polynomial 4,[102, 72, 5, 79, 18],⟨areaIndex (0,3,9),true,(128393/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(128393/250000)⟩, ⟨areaIndex (2,5,9),true,(7791/50000)⟩, ⟨areaIndex (5,7,9),true,(319623/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(957/3125)⟩, ⟨areaIndex (2,5,7),true,(23093/62500)⟩, ⟨areaIndex (2,3,6),true,(73727/200000)⟩,
   ⟨areaIndex (0,3,5),true,(95273/250000)⟩, ⟨areaIndex (2,5,8),true,(58743/500000)⟩, ⟨areaIndex (0,1,8),true,(75989/500000)⟩,
   ⟨areaIndex (3,5,7),false,(197827/500000)⟩, ⟨areaIndex (2,6,7),true,(36527/200000)⟩, ⟨areaIndex (7,8,9),true,(133623/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[83, 62, 1, 35, 49],⟨areaIndex (2,5,8),true,(24081/200000)⟩⟩, .regular ⟨.polynomial 13,[91, 5, 88, 82, 10],⟨areaIndex (1,2,7),true,(31247/125000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 103, 66, 105, 1, 46, 62],⟨areaIndex (2,7,8),true,(34207/200000)⟩⟩, .regular ⟨.polynomial 17,[67, 3, 65, 47, 5, 104, 63],⟨areaIndex (7,8,9),true,(28437/200000)⟩⟩,
   .regular ⟨.polynomial 20,[112, 68, 105, 91, 12, 45, 63],⟨areaIndex (1,3,8),true,(12139/50000)⟩⟩, .regular ⟨.polynomial 23,[3, 95, 86],⟨areaIndex (1,2,3),true,(54497/125000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 3, 70],⟨areaIndex (2,5,7),true,(9611/25000)⟩⟩, .regular ⟨.polynomial 26,[71, 69, 3],⟨areaIndex (5,7,9),true,(65637/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(54497/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,8, false⟩,[70, 94, 105, 115, 110, 4, 80],⟨areaIndex (3,6,8),true,(59201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[70, 45, 24, 111, 106, 82, 13],⟨areaIndex (6,7,8),true,(124229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[69, 92, 101, 9, 2, 30],⟨areaIndex (2,5,7),false,(605491/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(605491/1000000)⟩, ⟨areaIndex (6,7,8),true,(124229/1000000)⟩, ⟨areaIndex (3,6,8),true,(59201/500000)⟩,
   ⟨areaIndex (1,2,5),true,(54497/125000)⟩, ⟨areaIndex (5,7,9),true,(65637/200000)⟩, ⟨areaIndex (2,5,7),true,(9611/25000)⟩,
   ⟨areaIndex (1,2,3),true,(54497/125000)⟩, ⟨areaIndex (1,3,8),true,(12139/50000)⟩, ⟨areaIndex (7,8,9),true,(28437/200000)⟩,
   ⟨areaIndex (2,7,8),true,(34207/200000)⟩, ⟨areaIndex (1,2,7),true,(31247/125000)⟩, ⟨areaIndex (2,5,8),true,(24081/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[67, 24, 101, 7, 119, 18, 112],⟨areaIndex (0,5,8),true,(7737/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[28, 16, 98, 101, 106, 14, 88],⟨areaIndex (2,6,9),true,(100049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 78, 11, 13, 98, 88, 56],⟨areaIndex (3,4,8),true,(20457/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[64, 7, 85, 56, 9, 6, 108],⟨areaIndex (1,2,7),true,(4251/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[65, 8, 86, 57, 21, 94, 2],⟨areaIndex (2,6,7),true,(5173/25000)⟩⟩, .regular ⟨.polynomial 29,[118, 4, 52],⟨areaIndex (0,3,5),true,(192033/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 108, 99],⟨areaIndex (1,2,3),true,(28629/62500)⟩⟩, .regular ⟨.polynomial 30,[100, 2, 91],⟨areaIndex (2,3,6),true,(9823/25000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 84, 9],⟨areaIndex (5,6,7),true,(310229/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 101, 114, 104, 79],⟨areaIndex (2,5,9),true,(160829/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 95, 4, 102, 41],⟨areaIndex (0,3,9),true,(513877/1000000)⟩⟩, .regular ⟨.polynomial 36,[130, 106, 5, 14, 77],⟨areaIndex (0,2,5),true,(240881/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(240881/1000000)⟩, ⟨areaIndex (0,3,9),true,(513877/1000000)⟩, ⟨areaIndex (2,5,9),true,(160829/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(310229/1000000)⟩, ⟨areaIndex (2,3,6),true,(9823/25000)⟩, ⟨areaIndex (1,2,3),true,(28629/62500)⟩,
   ⟨areaIndex (0,3,5),true,(192033/500000)⟩, ⟨areaIndex (2,6,7),true,(5173/25000)⟩, ⟨areaIndex (1,2,7),true,(4251/15625)⟩,
   ⟨areaIndex (3,4,8),true,(20457/125000)⟩, ⟨areaIndex (2,6,9),true,(100049/1000000)⟩, ⟨areaIndex (0,5,8),true,(7737/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[107, 86, 2, 59, 73],⟨areaIndex (2,5,8),true,(30361/250000)⟩⟩, .regular ⟨.polynomial 16,[18, 126, 89, 128, 0, 69, 85],⟨areaIndex (2,7,8),true,(3469/20000)⟩⟩,
   .regular ⟨.polynomial 17,[90, 3, 88, 70, 18, 127, 86],⟨areaIndex (7,8,9),true,(35871/250000)⟩⟩, .regular ⟨.polynomial 37,[130, 19, 9, 102, 3, 97, 46],⟨areaIndex (0,7,9),true,(288463/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[72, 0, 98],⟨areaIndex (0,3,9),true,(64891/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 3, 93],⟨areaIndex (2,5,7),true,(193947/500000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 92, 3],⟨areaIndex (5,7,9),true,(82371/250000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (1,2,5),true,(28629/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[92, 67, 19, 133, 128, 104, 11],⟨areaIndex (6,7,8),true,(124813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[91, 114, 123, 17, 1, 52],⟨areaIndex (2,5,7),false,(602531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[89, 19, 123, 29, 141, 16, 134],⟨areaIndex (0,5,8),true,(12411/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[50, 14, 120, 123, 128, 13, 110],⟨areaIndex (2,6,9),true,(100611/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(100611/1000000)⟩, ⟨areaIndex (0,5,8),true,(12411/100000)⟩, ⟨areaIndex (2,5,7),false,(602531/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(124813/1000000)⟩, ⟨areaIndex (1,2,5),true,(28629/62500)⟩, ⟨areaIndex (5,7,9),true,(82371/250000)⟩,
   ⟨areaIndex (2,5,7),true,(193947/500000)⟩, ⟨areaIndex (0,3,9),true,(64891/125000)⟩, ⟨areaIndex (0,7,9),true,(288463/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(35871/250000)⟩, ⟨areaIndex (2,7,8),true,(3469/20000)⟩, ⟨areaIndex (2,5,8),true,(30361/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 100, 10, 11, 120, 110, 78],⟨areaIndex (3,4,8),true,(82047/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[86, 6, 107, 78, 18, 5, 130],⟨areaIndex (1,2,7),true,(35523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[87, 7, 108, 79, 18, 116, 2],⟨areaIndex (2,6,7),true,(8697/40000)⟩⟩, .regular ⟨.polynomial 29,[140, 4, 74],⟨areaIndex (0,3,5),true,(6006/15625)⟩⟩,
   .regular ⟨.polynomial 35,[2, 130, 121],⟨areaIndex (1,2,3),true,(58773/125000)⟩⟩, .regular ⟨.polynomial 30,[122, 2, 113],⟨areaIndex (2,3,6),true,(16137/40000)⟩⟩,
   .regular ⟨.polynomial 32,[107, 106, 9],⟨areaIndex (5,6,7),true,(310813/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 123, 136, 126, 101],⟨areaIndex (2,5,9),true,(163789/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[151, 127, 4, 12, 98],⟨areaIndex (0,2,5),true,(49919/200000)⟩⟩, .regular ⟨.polynomial 11,[128, 107, 1, 80, 94],⟨areaIndex (2,5,8),true,(122057/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 147, 110, 149, 0, 90, 106],⟨areaIndex (2,7,8),true,(174089/1000000)⟩⟩, .regular ⟨.polynomial 17,[111, 18, 109, 91, 16, 148, 107],⟨areaIndex (7,8,9),true,(144443/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(144443/1000000)⟩, ⟨areaIndex (2,7,8),true,(174089/1000000)⟩, ⟨areaIndex (2,5,8),true,(122057/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(49919/200000)⟩, ⟨areaIndex (2,5,9),true,(163789/1000000)⟩, ⟨areaIndex (5,6,7),true,(310813/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(16137/40000)⟩, ⟨areaIndex (1,2,3),true,(58773/125000)⟩, ⟨areaIndex (0,3,5),true,(6006/15625)⟩,
   ⟨areaIndex (2,6,7),true,(8697/40000)⟩, ⟨areaIndex (1,2,7),true,(35523/125000)⟩, ⟨areaIndex (3,4,8),true,(82047/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[151, 17, 8, 123, 3, 118, 67],⟨areaIndex (0,7,9),true,(145139/500000)⟩⟩, .regular ⟨.polynomial 38,[93, 0, 119],⟨areaIndex (0,3,9),true,(520943/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 3, 114],⟨areaIndex (2,5,7),true,(194573/500000)⟩⟩, .regular ⟨.polynomial 26,[115, 113, 3],⟨areaIndex (5,7,9),true,(330443/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(58773/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[113, 88, 18, 154, 149, 125, 10],⟨areaIndex (6,7,8),true,(124899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[112, 135, 144, 16, 1, 73],⟨areaIndex (2,5,7),false,(600907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 18, 144, 50, 162, 15, 155],⟨areaIndex (0,5,8),true,(7759/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[71, 13, 141, 144, 149, 12, 131],⟨areaIndex (2,6,9),true,(100943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 121, 10, 11, 141, 131, 99],⟨areaIndex (3,4,8),true,(8217/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[107, 6, 128, 99, 17, 5, 151],⟨areaIndex (1,2,7),true,(14549/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[108, 7, 129, 100, 17, 137, 2],⟨areaIndex (2,6,7),true,(222169/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(222169/1000000)⟩, ⟨areaIndex (1,2,7),true,(14549/50000)⟩, ⟨areaIndex (3,4,8),true,(8217/50000)⟩,
   ⟨areaIndex (2,6,9),true,(100943/1000000)⟩, ⟨areaIndex (0,5,8),true,(7759/62500)⟩, ⟨areaIndex (2,5,7),false,(600907/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(124899/1000000)⟩, ⟨areaIndex (1,2,5),true,(58773/125000)⟩, ⟨areaIndex (5,7,9),true,(330443/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(194573/500000)⟩, ⟨areaIndex (0,3,9),true,(520943/1000000)⟩, ⟨areaIndex (0,7,9),true,(145139/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[161, 4, 95],⟨areaIndex (0,3,5),true,(192209/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 151, 142],⟨areaIndex (1,2,3),true,(23849/50000)⟩⟩,
   .regular ⟨.polynomial 30,[143, 2, 134],⟨areaIndex (2,3,6),true,(408169/1000000)⟩⟩, .regular ⟨.polynomial 32,[128, 127, 9],⟨areaIndex (5,6,7),true,(310899/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 144, 157, 147, 122],⟨areaIndex (2,5,9),true,(165413/1000000)⟩⟩, .regular ⟨.polynomial 36,[172, 148, 4, 12, 119],⟨areaIndex (0,2,5),true,(63579/250000)⟩⟩,
   .regular ⟨.polynomial 11,[149, 128, 1, 101, 115],⟨areaIndex (2,5,8),true,(61197/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 168, 131, 170, 0, 111, 127],⟨areaIndex (2,7,8),true,(34869/200000)⟩⟩,
   .regular ⟨.polynomial 17,[132, 18, 130, 112, 16, 169, 128],⟨areaIndex (7,8,9),true,(144849/1000000)⟩⟩, .regular ⟨.polynomial 37,[172, 17, 8, 144, 3, 139, 88],⟨areaIndex (0,7,9),true,(291421/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[114, 0, 140],⟨areaIndex (0,3,9),true,(261043/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 3, 135],⟨areaIndex (2,5,7),true,(389739/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(389739/1000000)⟩, ⟨areaIndex (0,3,9),true,(261043/500000)⟩, ⟨areaIndex (0,7,9),true,(291421/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(144849/1000000)⟩, ⟨areaIndex (2,7,8),true,(34869/200000)⟩, ⟨areaIndex (2,5,8),true,(61197/500000)⟩,
   ⟨areaIndex (0,2,5),true,(63579/250000)⟩, ⟨areaIndex (2,5,9),true,(165413/1000000)⟩, ⟨areaIndex (5,6,7),true,(310899/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(408169/1000000)⟩, ⟨areaIndex (1,2,3),true,(23849/50000)⟩, ⟨areaIndex (0,3,5),true,(192209/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[136, 134, 3],⟨areaIndex (5,7,9),true,(330849/1000000)⟩⟩, .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(23849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[134, 109, 18, 175, 170, 146, 10],⟨areaIndex (6,7,8),true,(7807/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[133, 156, 165, 16, 1, 94],⟨areaIndex (2,5,7),false,(149999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[131, 18, 165, 71, 183, 15, 176],⟨areaIndex (0,5,8),true,(124147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[92, 13, 162, 165, 170, 12, 152],⟨areaIndex (2,6,9),true,(809/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 142, 10, 11, 162, 152, 120],⟨areaIndex (3,4,8),true,(164477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[128, 6, 149, 120, 17, 5, 172],⟨areaIndex (1,2,7),true,(14737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[129, 7, 150, 121, 17, 158, 2],⟨areaIndex (2,6,7),true,(224317/1000000)⟩⟩, .regular ⟨.polynomial 29,[182, 4, 116],⟨areaIndex (0,3,5),true,(384421/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 172, 163],⟨areaIndex (1,2,3),true,(24037/50000)⟩⟩, .regular ⟨.polynomial 30,[164, 2, 155],⟨areaIndex (2,3,6),true,(410317/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(410317/1000000)⟩, ⟨areaIndex (1,2,3),true,(24037/50000)⟩, ⟨areaIndex (0,3,5),true,(384421/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(224317/1000000)⟩, ⟨areaIndex (1,2,7),true,(14737/50000)⟩, ⟨areaIndex (3,4,8),true,(164477/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(809/8000)⟩, ⟨areaIndex (0,5,8),true,(124147/1000000)⟩, ⟨areaIndex (2,5,7),false,(149999/250000)⟩,
   ⟨areaIndex (6,7,8),true,(7807/62500)⟩, ⟨areaIndex (1,2,5),true,(23849/50000)⟩, ⟨areaIndex (5,7,9),true,(330849/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[149, 148, 9],⟨areaIndex (5,6,7),true,(4858/15625)⟩⟩, .regular ⟨.polynomial 2,[11, 165, 178, 168, 143],⟨areaIndex (2,5,9),true,(166323/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[193, 169, 4, 12, 140],⟨areaIndex (0,2,5),true,(64239/250000)⟩⟩, .regular ⟨.polynomial 11,[170, 149, 1, 122, 136],⟨areaIndex (2,5,8),true,(122583/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 189, 152, 191, 0, 132, 148],⟨areaIndex (2,7,8),true,(174473/1000000)⟩⟩, .regular ⟨.polynomial 17,[153, 18, 151, 133, 16, 190, 149],⟨areaIndex (7,8,9),true,(36269/250000)⟩⟩,
   .regular ⟨.polynomial 37,[193, 17, 8, 165, 3, 160, 109],⟨areaIndex (0,7,9),true,(29197/100000)⟩⟩, .regular ⟨.polynomial 38,[135, 0, 161],⟨areaIndex (0,3,9),true,(104527/200000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 3, 156],⟨areaIndex (2,5,7),true,(48757/125000)⟩⟩, .regular ⟨.polynomial 26,[157, 155, 3],⟨areaIndex (5,7,9),true,(82769/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(24037/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[155, 130, 18, 196, 191, 167, 10],⟨areaIndex (6,7,8),true,(124913/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(124913/1000000)⟩, ⟨areaIndex (1,2,5),true,(24037/50000)⟩, ⟨areaIndex (5,7,9),true,(82769/250000)⟩,
   ⟨areaIndex (2,5,7),true,(48757/125000)⟩, ⟨areaIndex (0,3,9),true,(104527/200000)⟩, ⟨areaIndex (0,7,9),true,(29197/100000)⟩,
   ⟨areaIndex (7,8,9),true,(36269/250000)⟩, ⟨areaIndex (2,7,8),true,(174473/1000000)⟩, ⟨areaIndex (2,5,8),true,(122583/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(64239/250000)⟩, ⟨areaIndex (2,5,9),true,(166323/1000000)⟩, ⟨areaIndex (5,6,7),true,(4858/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[151, 17, 185, 91, 203, 14, 196],⟨areaIndex (0,5,8),true,(31037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[112, 12, 182, 185, 190, 11, 172],⟨areaIndex (2,6,9),true,(101227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[147, 4, 168, 139, 15, 3, 191],⟨areaIndex (1,2,7),true,(11873/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[148, 5, 169, 140, 15, 177, 1],⟨areaIndex (2,6,7),true,(225313/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[201, 3, 135],⟨areaIndex (0,3,5),true,(192211/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 191, 182],⟨areaIndex (1,2,3),true,(19313/40000)⟩⟩,
   .regular ⟨.polynomial 30,[183, 2, 174],⟨areaIndex (2,3,6),true,(411313/1000000)⟩⟩, .regular ⟨.polynomial 32,[168, 167, 7],⟨areaIndex (5,6,7),true,(310913/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 184, 197, 187, 162],⟨areaIndex (2,5,9),true,(166827/1000000)⟩⟩, .regular ⟨.polynomial 36,[212, 188, 4, 10, 159],⟨areaIndex (0,2,5),true,(16151/62500)⟩⟩,
   .regular ⟨.polynomial 11,[189, 168, 1, 141, 155],⟨areaIndex (2,5,8),true,(122687/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 208, 171, 210, 0, 151, 167],⟨areaIndex (2,7,8),true,(87271/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(87271/500000)⟩, ⟨areaIndex (2,5,8),true,(122687/1000000)⟩, ⟨areaIndex (0,2,5),true,(16151/62500)⟩,
   ⟨areaIndex (2,5,9),true,(166827/1000000)⟩, ⟨areaIndex (5,6,7),true,(310913/1000000)⟩, ⟨areaIndex (2,3,6),true,(411313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(19313/40000)⟩, ⟨areaIndex (0,3,5),true,(192211/500000)⟩, ⟨areaIndex (2,6,7),true,(225313/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11873/40000)⟩, ⟨areaIndex (2,6,9),true,(101227/1000000)⟩, ⟨areaIndex (0,5,8),true,(31037/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[172, 16, 170, 152, 14, 209, 168],⟨areaIndex (7,8,9),true,(14519/100000)⟩⟩, .regular ⟨.polynomial 37,[212, 15, 8, 184, 3, 179, 128],⟨areaIndex (0,7,9),true,(11691/40000)⟩⟩,
   .regular ⟨.polynomial 38,[154, 0, 180],⟨areaIndex (0,3,9),true,(26147/50000)⟩⟩, .regular ⟨.polynomial 34,[4, 3, 175],⟨areaIndex (2,5,7),true,(390229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[176, 174, 3],⟨areaIndex (5,7,9),true,(33119/100000)⟩⟩, .regular ⟨.polynomial 27,[11],⟨areaIndex (1,2,5),true,(19313/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[174, 149, 17, 215, 210, 186, 10],⟨areaIndex (6,7,8),true,(62457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[130, 11, 200, 203, 208, 10, 190],⟨areaIndex (2,6,9),true,(25321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[131, 12, 201, 204, 208, 190, 158],⟨areaIndex (3,4,6),true,(72543/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[166, 4, 187, 158, 15, 3, 210],⟨areaIndex (1,2,7),true,(37247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[167, 5, 188, 159, 15, 196, 2],⟨areaIndex (2,6,7),true,(225781/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 209, 200],⟨areaIndex (1,2,3),true,(60497/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60497/125000)⟩, ⟨areaIndex (2,6,7),true,(225781/1000000)⟩, ⟨areaIndex (1,2,7),true,(37247/125000)⟩,
   ⟨areaIndex (3,4,6),true,(72543/250000)⟩, ⟨areaIndex (2,6,9),true,(25321/250000)⟩, ⟨areaIndex (6,7,8),true,(62457/500000)⟩,
   ⟨areaIndex (1,2,5),true,(19313/40000)⟩, ⟨areaIndex (5,7,9),true,(33119/100000)⟩, ⟨areaIndex (2,5,7),true,(390229/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(26147/50000)⟩, ⟨areaIndex (0,7,9),true,(11691/40000)⟩, ⟨areaIndex (7,8,9),true,(14519/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[201, 1, 192],⟨areaIndex (2,3,6),true,(411781/1000000)⟩⟩, .regular ⟨.polynomial 32,[186, 185, 6],⟨areaIndex (5,6,7),true,(155457/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 202, 215, 205, 180],⟨areaIndex (2,5,9),true,(167107/1000000)⟩⟩, .regular ⟨.polynomial 36,[230, 206, 22, 9, 177],⟨areaIndex (0,2,5),true,(129613/500000)⟩⟩,
   .regular ⟨.polynomial 11,[207, 186, 1, 159, 173],⟨areaIndex (2,5,8),true,(24549/200000)⟩⟩, .regular ⟨.polynomial 16,[13, 226, 189, 228, 0, 169, 185],⟨areaIndex (2,7,8),true,(8729/50000)⟩⟩,
   .regular ⟨.polynomial 17,[190, 15, 188, 170, 13, 227, 186],⟨areaIndex (7,8,9),true,(145251/1000000)⟩⟩, .regular ⟨.polynomial 37,[230, 14, 26, 202, 3, 197, 146],⟨areaIndex (0,7,9),true,(73109/250000)⟩⟩,
   .regular ⟨.polynomial 38,[172, 0, 198],⟨areaIndex (0,3,9),true,(523101/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 3, 193],⟨areaIndex (2,5,7),true,(15613/40000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 200, 3],⟨areaIndex (3,8,9),true,(331251/1000000)⟩⟩, .regular ⟨.polynomial 26,[195, 193, 4],⟨areaIndex (5,7,9),true,(331251/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(331251/1000000)⟩, ⟨areaIndex (3,8,9),true,(331251/1000000)⟩, ⟨areaIndex (2,5,7),true,(15613/40000)⟩,
   ⟨areaIndex (0,3,9),true,(523101/1000000)⟩, ⟨areaIndex (0,7,9),true,(73109/250000)⟩, ⟨areaIndex (7,8,9),true,(145251/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(8729/50000)⟩, ⟨areaIndex (2,5,8),true,(24549/200000)⟩, ⟨areaIndex (0,2,5),true,(129613/500000)⟩,
   ⟨areaIndex (2,5,9),true,(167107/1000000)⟩, ⟨areaIndex (5,6,7),true,(155457/500000)⟩, ⟨areaIndex (2,3,6),true,(411781/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[12],⟨areaIndex (1,2,5),true,(60497/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[148, 11, 218, 221, 226, 10, 208],⟨areaIndex (2,6,9),true,(20263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[183, 2, 204, 175, 14, 1, 227],⟨areaIndex (1,2,7),true,(29861/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[184, 3, 205, 176, 14, 213, 1],⟨areaIndex (2,6,7),true,(45201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[185, 198, 5, 171, 239, 12, 182],⟨areaIndex (0,2,8),true,(8963/40000)⟩⟩, .regular ⟨.polynomial 35,[2, 227, 218],⟨areaIndex (1,2,3),true,(48461/100000)⟩⟩,
   .regular ⟨.polynomial 30,[219, 2, 210],⟨areaIndex (2,3,6),true,(82401/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 219, 232, 222, 197],⟨areaIndex (2,5,9),true,(167261/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[247, 223, 39, 7, 194],⟨areaIndex (0,2,5),true,(259673/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 214, 232, 1, 160],⟨areaIndex (1,5,9),true,(127811/250000)⟩⟩,
   .regular ⟨.polynomial 11,[225, 204, 2, 177, 191],⟨areaIndex (2,5,8),true,(122777/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 244, 207, 246, 0, 187, 203],⟨areaIndex (2,7,8),true,(174601/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(174601/1000000)⟩, ⟨areaIndex (2,5,8),true,(122777/1000000)⟩, ⟨areaIndex (1,5,9),true,(127811/250000)⟩,
   ⟨areaIndex (0,2,5),true,(259673/1000000)⟩, ⟨areaIndex (2,5,9),true,(167261/1000000)⟩, ⟨areaIndex (2,3,6),true,(82401/200000)⟩,
   ⟨areaIndex (1,2,3),true,(48461/100000)⟩, ⟨areaIndex (0,2,8),true,(8963/40000)⟩, ⟨areaIndex (2,6,7),true,(45201/200000)⟩,
   ⟨areaIndex (1,2,7),true,(29861/100000)⟩, ⟨areaIndex (2,6,9),true,(20263/200000)⟩, ⟨areaIndex (1,2,5),true,(60497/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[208, 15, 206, 188, 12, 245, 204],⟨areaIndex (7,8,9),true,(36321/250000)⟩⟩, .regular ⟨.polynomial 37,[248, 13, 44, 220, 4, 215, 164],⟨areaIndex (0,7,9),true,(292523/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[190, 0, 216],⟨areaIndex (0,3,9),true,(130797/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 3, 211],⟨areaIndex (2,5,7),true,(195189/500000)⟩⟩,
   .regular ⟨.polynomial 25,[219, 218, 3],⟨areaIndex (3,8,9),true,(82821/250000)⟩⟩, .regular ⟨.polynomial 26,[213, 211, 4],⟨areaIndex (5,7,9),true,(82821/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (1,2,5),true,(48461/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[209, 232, 241, 16, 159, 14, 252],⟨areaIndex (0,7,8),true,(29617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[210, 233, 242, 17, 10, 12, 201],⟨areaIndex (5,7,9),false,(62449/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[168, 31, 238, 241, 246, 13, 228],⟨areaIndex (2,6,9),true,(101333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[203, 4, 224, 195, 16, 3, 247],⟨areaIndex (1,2,7),true,(3737/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[204, 5, 225, 196, 16, 233, 1],⟨areaIndex (2,6,7),true,(45223/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(45223/200000)⟩, ⟨areaIndex (1,2,7),true,(3737/12500)⟩, ⟨areaIndex (2,6,9),true,(101333/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(62449/125000)⟩, ⟨areaIndex (0,7,8),true,(29617/250000)⟩, ⟨areaIndex (1,2,5),true,(48461/100000)⟩,
   ⟨areaIndex (5,7,9),true,(82821/250000)⟩, ⟨areaIndex (3,8,9),true,(82821/250000)⟩, ⟨areaIndex (2,5,7),true,(195189/500000)⟩,
   ⟨areaIndex (0,3,9),true,(130797/250000)⟩, ⟨areaIndex (0,7,9),true,(292523/1000000)⟩, ⟨areaIndex (7,8,9),true,(36321/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[205, 218, 7, 191, 259, 15, 202],⟨areaIndex (0,2,8),true,(44853/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 12, 219, 221, 198, 230],⟨areaIndex (3,5,8),true,(33463/200000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 61, 0],⟨areaIndex (0,3,5),true,(384463/1000000)⟩⟩, .regular ⟨.polynomial 40,[62, 7, 223],⟨areaIndex (0,5,7),true,(5244/15625)⟩⟩,
   .regular ⟨.polynomial 35,[5, 250, 241],⟨areaIndex (1,2,3),true,(3031/6250)⟩⟩, .regular ⟨.polynomial 30,[242, 5, 233],⟨areaIndex (2,3,6),true,(82423/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 152, 227],⟨areaIndex (3,5,6),true,(378717/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 243, 256, 246, 221],⟨areaIndex (2,5,9),true,(83673/500000)⟩⟩,
   .regular ⟨.polynomial 36,[271, 247, 5, 13, 218],⟨areaIndex (0,2,5),true,(259939/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 238, 256, 1, 184],⟨areaIndex (1,5,9),true,(2559/5000)⟩⟩,
   .regular ⟨.polynomial 11,[249, 228, 2, 8, 215],⟨areaIndex (2,5,8),true,(122803/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 268, 231, 270, 0, 211, 227],⟨areaIndex (2,7,8),true,(87307/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(87307/500000)⟩, ⟨areaIndex (2,5,8),true,(122803/1000000)⟩, ⟨areaIndex (1,5,9),true,(2559/5000)⟩,
   ⟨areaIndex (0,2,5),true,(259939/1000000)⟩, ⟨areaIndex (2,5,9),true,(83673/500000)⟩, ⟨areaIndex (3,5,6),true,(378717/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(82423/200000)⟩, ⟨areaIndex (1,2,3),true,(3031/6250)⟩, ⟨areaIndex (0,5,7),true,(5244/15625)⟩,
   ⟨areaIndex (0,3,5),true,(384463/1000000)⟩, ⟨areaIndex (3,5,8),true,(33463/200000)⟩, ⟨areaIndex (0,2,8),true,(44853/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[232, 21, 230, 212, 18, 269, 228],⟨areaIndex (7,8,9),true,(145301/1000000)⟩⟩, .regular ⟨.polynomial 37,[272, 19, 10, 244, 4, 239, 188],⟨areaIndex (0,7,9),true,(292577/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 20, 261, 245, 19, 240, 189],⟨areaIndex (1,7,9),true,(305179/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 246, 249, 241, 9, 21, 190],⟨areaIndex (6,7,9),true,(198893/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[262, 1, 242],⟨areaIndex (1,3,9),true,(491179/1000000)⟩⟩, .regular ⟨.polynomial 45,[252, 6, 241],⟨areaIndex (2,4,5),true,(308803/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[246, 244, 2],⟨areaIndex (3,6,9),true,(384893/1000000)⟩⟩, .regular ⟨.polynomial 25,[246, 245, 6],⟨areaIndex (3,8,9),true,(331301/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[240, 238, 7],⟨areaIndex (5,7,9),true,(331301/1000000)⟩⟩, .regular ⟨.polynomial 27,[16],⟨areaIndex (1,2,5),true,(3031/6250)⟩⟩,
   .regular ⟨.polynomial 47,[4],⟨areaIndex (2,3,4),false,(691197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[237, 260, 269, 24, 187, 22, 280],⟨areaIndex (0,7,8),true,(118493/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(118493/1000000)⟩, ⟨areaIndex (2,3,4),false,(691197/1000000)⟩, ⟨areaIndex (1,2,5),true,(3031/6250)⟩,
   ⟨areaIndex (5,7,9),true,(331301/1000000)⟩, ⟨areaIndex (3,8,9),true,(331301/1000000)⟩, ⟨areaIndex (3,6,9),true,(384893/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(308803/1000000)⟩, ⟨areaIndex (1,3,9),true,(491179/1000000)⟩, ⟨areaIndex (6,7,9),true,(198893/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(305179/1000000)⟩, ⟨areaIndex (0,7,9),true,(292577/1000000)⟩, ⟨areaIndex (7,8,9),true,(145301/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[238, 261, 270, 25, 2, 199],⟨areaIndex (2,5,7),false,(598927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[239, 262, 271, 26, 15, 17, 230],⟨areaIndex (5,7,9),false,(249753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 246, 14, 15, 266, 256, 224],⟨areaIndex (3,4,8),true,(164641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[232, 245, 7, 25, 22, 5, 276],⟨areaIndex (1,2,8),true,(18697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[2, 15, 246, 248, 271, 18],⟨areaIndex (1,5,8),true,(449/2000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(449/2000)⟩, ⟨areaIndex (1,2,8),true,(18697/62500)⟩, ⟨areaIndex (3,4,8),true,(164641/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(249753/500000)⟩, ⟨areaIndex (2,5,7),false,(598927/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(5244/15625)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(118493/1000000)⟩, ⟨areaIndex (0,7,9),true,(292577/1000000)⟩, ⟨areaIndex (1,2,3),true,(3031/6250)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(18697/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(491179/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(449/2000)⟩,
   ⟨areaIndex (2,3,4),false,(691197/1000000)⟩, ⟨areaIndex (2,3,6),true,(82423/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(308803/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(72543/250000)⟩,
   ⟨areaIndex (3,4,8),true,(164641/1000000)⟩, ⟨areaIndex (3,5,6),true,(378717/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,6,9),true,(384893/1000000)⟩, ⟨areaIndex (3,8,9),true,(331301/1000000)⟩, ⟨areaIndex (5,6,7),true,(155457/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(331301/1000000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlhStage0
