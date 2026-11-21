module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(182493/500000)), ((21139/200000),(69629/200000)), ((639127/1000000),(881577/1000000)), ((76419/100000),(907/1000)), ((1717/12500),(25139/62500)), ((76419/100000),(1)), ((21133/200000),(10807/20000)), ((61341/500000),(774649/1000000)), ((160409/250000),(86617/100000)), ((219779/500000),(667279/1000000)), ((223199/1000000),(74189/125000)), ((19877/50000),(799503/1000000)), ((789353/1000000),(1)), ((119863/1000000),(232591/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,7,9) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) false,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499713945777/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(30935861453/62500000000)⟩, ⟨areaIndex (3,5,9),false,(806727171/1000000000)⟩,
   ⟨areaIndex (2,4,5),false,(51526023093/100000000000)⟩, ⟨areaIndex (2,3,5),false,(940561189/1000000000)⟩, ⟨areaIndex (1,5,7),false,(166200610781/200000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(17402138473/20000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(22125764043/62500000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(61283059173/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(76419/100000)⟩, ⟨areaIndex (2,3,4),true,(48473976907/100000000000)⟩,
   ⟨areaIndex (1,5,9),true,(75779289131/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(76419/100000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(2891924607/25000000000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(281234122133/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(531669782529/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(94614218639/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37593028453/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (30935861453/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (166200610781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (22125764043/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (61283059173/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (75779289131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (2891924607/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (281234122133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (531669782529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94614218639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37593028453/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,4,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 8 0 2 3 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,6,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,4,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (5,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1413721/1000000),[(0,5,7)]), ((-1413721/1000000),[(1,5,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (1,2,7) true true
          [((-1),[2, 9]), ((1),[1, 9])] (31975866489/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((357/1000) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (357/1000))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (0,5,8) 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (5,7,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 2 3 5 7 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 1 3 4 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .six 5 8 0 1 3 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 46, 25],⟨areaIndex (0,5,6),false,(168013/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 47, 46],⟨areaIndex (4,5,6),false,(168013/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[44, 39, 33],⟨areaIndex (1,2,4),true,(75419/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 29, 21],⟨areaIndex (3,5,7),false,(54341/125000)⟩⟩,
   .regular ⟨.polynomial 3,[61, 48, 59, 55, 19],⟨areaIndex (0,1,7),true,(116891/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 37, 46, 40, 16],⟨areaIndex (2,4,9),true,(13173/125000)⟩⟩,
   .regular ⟨.polynomial 5,[46, 39, 44, 41, 17],⟨areaIndex (3,4,7),true,(145737/1000000)⟩⟩, .regular ⟨.polynomial 6,[46, 40, 45, 41, 3],⟨areaIndex (1,2,3),true,(326961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 41, 46, 42, 19],⟨areaIndex (3,5,7),true,(204811/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 38, 56, 48, 23],⟨areaIndex (1,4,5),true,(31509/125000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 28, 54, 46, 15],⟨areaIndex (0,5,9),true,(347653/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 2, 55, 40, 25],⟨areaIndex (4,5,7),true,(8641/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8641/62500)⟩, ⟨areaIndex (0,5,9),true,(347653/1000000)⟩, ⟨areaIndex (1,4,5),true,(31509/125000)⟩,
   ⟨areaIndex (3,5,7),true,(204811/1000000)⟩, ⟨areaIndex (1,2,3),true,(326961/1000000)⟩, ⟨areaIndex (3,4,7),true,(145737/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(13173/125000)⟩, ⟨areaIndex (0,1,7),true,(116891/1000000)⟩, ⟨areaIndex (3,5,7),false,(54341/125000)⟩,
   ⟨areaIndex (1,2,4),true,(75419/250000)⟩, ⟨areaIndex (4,5,6),false,(168013/1000000)⟩, ⟨areaIndex (0,5,6),false,(168013/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[3, 29, 40, 31, 12],⟨areaIndex (3,5,8),true,(83637/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 33, 58, 36, 11],⟨areaIndex (0,6,8),true,(25739/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 5, 58, 52, 19],⟨areaIndex (0,3,7),true,(26619/250000)⟩⟩, .regular ⟨.polynomial 13,[56, 43, 51, 47, 21],⟨areaIndex (2,5,9),true,(8859/62500)⟩⟩,
   .regular ⟨.polynomial 14,[37, 8, 46, 56, 10, 54, 22],⟨areaIndex (2,4,7),true,(136757/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 49, 35, 69, 6, 50, 21],⟨areaIndex (0,7,9),true,(52141/200000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 12, 35, 1, 36, 49, 21],⟨areaIndex (7,8,9),true,(94061/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 36, 51, 62, 69, 6, 32],⟨areaIndex (2,5,8),true,(115543/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 38, 53, 56, 58, 4, 22],⟨areaIndex (1,2,7),true,(21637/125000)⟩⟩, .regular ⟨.polynomial 19,[4, 38, 43, 5, 52, 39, 22],⟨areaIndex (2,7,8),true,(26187/250000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 17, 66],⟨areaIndex (1,5,7),true,(20179/40000)⟩⟩, .regular ⟨.polynomial 21,[35, 67, 11],⟨areaIndex (0,4,7),true,(478243/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(478243/1000000)⟩, ⟨areaIndex (1,5,7),true,(20179/40000)⟩, ⟨areaIndex (2,7,8),true,(26187/250000)⟩,
   ⟨areaIndex (1,2,7),true,(21637/125000)⟩, ⟨areaIndex (2,5,8),true,(115543/1000000)⟩, ⟨areaIndex (7,8,9),true,(94061/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(52141/200000)⟩, ⟨areaIndex (2,4,7),true,(136757/1000000)⟩, ⟨areaIndex (2,5,9),true,(8859/62500)⟩,
   ⟨areaIndex (0,3,7),true,(26619/250000)⟩, ⟨areaIndex (0,6,8),true,(25739/250000)⟩, ⟨areaIndex (3,5,8),true,(83637/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[69, 10, 44],⟨areaIndex (0,5,8),true,(72239/250000)⟩⟩, .regular ⟨.polynomial 23,[69, 7, 25],⟨areaIndex (0,5,9),true,(454991/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 64, 59],⟨areaIndex (1,2,3),true,(44887/125000)⟩⟩, .regular ⟨.polynomial 25,[58, 7, 51],⟨areaIndex (2,4,5),true,(301543/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 6, 47],⟨areaIndex (2,5,7),true,(313291/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 55, 50],⟨areaIndex (3,4,9),true,(331737/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 47, 11],⟨areaIndex (5,7,9),true,(280061/1000000)⟩⟩, .support 29 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [6, 47] ⟨areaIndex (1,5,8),true,(101203/500000)⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (1,2,5),true,(44887/125000)⟩⟩, .regular ⟨.polynomial 31,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[48, 21, 9, 82, 29, 72, 11],⟨areaIndex (1,7,8),true,(141019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[48, 61, 17, 20, 92, 8, 76],⟨areaIndex (1,2,7),true,(45283/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(45283/250000)⟩, ⟨areaIndex (1,7,8),true,(141019/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(44887/125000)⟩, ⟨areaIndex (1,5,8),true,(101203/500000)⟩, ⟨areaIndex (5,7,9),true,(280061/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(331737/1000000)⟩, ⟨areaIndex (2,5,7),true,(313291/1000000)⟩, ⟨areaIndex (2,4,5),true,(301543/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(44887/125000)⟩, ⟨areaIndex (0,5,9),true,(454991/1000000)⟩, ⟨areaIndex (0,5,8),true,(72239/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[48, 61, 81, 82, 12, 80],⟨areaIndex (0,6,7),true,(307951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[48, 70, 75, 1, 47, 45],⟨areaIndex (1,4,7),false,(740881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[49, 71, 76, 2, 47, 45],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[50, 72, 77, 3, 29, 11, 68],⟨areaIndex (4,5,7),true,(71131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[2, 62, 5, 77, 94, 86, 3],⟨areaIndex (0,6,8),true,(119981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 60, 6, 9, 81, 70, 34],⟨areaIndex (3,4,8),true,(163087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[8, 33, 13, 75, 52, 50, 32],⟨areaIndex (1,4,7),false,(733767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[46, 67, 23, 74, 73, 64, 12],⟨areaIndex (7,8,9),true,(63381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[46, 13, 70, 35, 100, 99, 97],⟨areaIndex (0,1,7),true,(126377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[47, 14, 71, 36, 18, 12, 86],⟨areaIndex (1,2,7),true,(54013/250000)⟩⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1413721/1000000)⟩ [90, 62] ⟨areaIndex (1,5,7),true,(543579/1000000)⟩, .regular ⟨.polynomial 33,[92, 6, 67],⟨areaIndex (0,5,8),true,(305981/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(305981/1000000)⟩, ⟨areaIndex (1,5,7),true,(543579/1000000)⟩, ⟨areaIndex (1,2,7),true,(54013/250000)⟩,
   ⟨areaIndex (0,1,7),true,(126377/1000000)⟩, ⟨areaIndex (7,8,9),true,(63381/500000)⟩, ⟨areaIndex (1,4,7),false,(733767/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(163087/1000000)⟩, ⟨areaIndex (0,6,8),true,(119981/1000000)⟩, ⟨areaIndex (4,5,7),true,(71131/500000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(740881/1000000)⟩, ⟨areaIndex (0,6,7),true,(307951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[2, 86, 81],⟨areaIndex (1,2,3),true,(100513/250000)⟩⟩, .regular ⟨.polynomial 35,[76, 75, 5],⟨areaIndex (3,8,9),true,(156381/500000)⟩⟩,
   .regular ⟨.polynomial 36,[69, 67, 6],⟨areaIndex (5,7,9),true,(156381/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 83, 92, 85, 62],⟨areaIndex (2,5,9),true,(75263/500000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 69, 0, 39, 54],⟨areaIndex (2,5,8),true,(119307/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 44, 97, 91, 14],⟨areaIndex (0,3,7),true,(27277/250000)⟩⟩,
   .regular ⟨.polynomial 39,[45, 95, 3, 5, 80, 21, 56],⟨areaIndex (1,2,7),true,(2761/12500)⟩⟩, .regular ⟨.polynomial 15,[99, 87, 4, 107, 29, 88, 21],⟨areaIndex (0,7,9),true,(301149/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[84, 87, 4, 14, 88, 80, 22],⟨areaIndex (4,8,9),true,(107761/1000000)⟩⟩, .regular ⟨.polynomial 41,[97, 76, 86, 22, 47, 84, 64],⟨areaIndex (4,7,8),true,(93537/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[70, 102, 18],⟨areaIndex (0,4,7),true,(482249/1000000)⟩⟩, .regular ⟨.polynomial 23,[103, 3, 59],⟨areaIndex (0,5,9),true,(99087/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(99087/200000)⟩, ⟨areaIndex (0,4,7),true,(482249/1000000)⟩, ⟨areaIndex (4,7,8),true,(93537/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(107761/1000000)⟩, ⟨areaIndex (0,7,9),true,(301149/1000000)⟩, ⟨areaIndex (1,2,7),true,(2761/12500)⟩,
   ⟨areaIndex (0,3,7),true,(27277/250000)⟩, ⟨areaIndex (2,5,8),true,(119307/1000000)⟩, ⟨areaIndex (2,5,9),true,(75263/500000)⟩,
   ⟨areaIndex (5,7,9),true,(156381/500000)⟩, ⟨areaIndex (3,8,9),true,(156381/500000)⟩, ⟨areaIndex (1,2,3),true,(100513/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[5, 98, 93],⟨areaIndex (1,2,3),true,(2543/6250)⟩⟩, .regular ⟨.polynomial 42,[85, 4, 78],⟨areaIndex (4,5,9),true,(293761/1000000)⟩⟩,
   .support 29 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [14, 78] ⟨areaIndex (1,5,8),true,(214331/1000000)⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (1,2,5),true,(2543/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[78, 51, 16, 112, 19, 102, 17],⟨areaIndex (1,7,8),true,(73477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[78, 91, 9, 11, 112, 94, 3],⟨areaIndex (4,5,7),true,(35701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[78, 91, 111, 112, 7, 110],⟨areaIndex (0,6,7),true,(309003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[24, 9, 2, 104, 121, 113, 0],⟨areaIndex (0,6,8),true,(15047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[29, 87, 3, 5, 108, 97, 61],⟨areaIndex (3,4,8),true,(81923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[72, 93, 16, 100, 99, 90, 18],⟨areaIndex (7,8,9),true,(26533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[72, 19, 96, 61, 126, 125, 123],⟨areaIndex (0,1,7),true,(130227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[73, 20, 97, 62, 10, 7, 112],⟨areaIndex (1,2,7),true,(250873/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(250873/1000000)⟩, ⟨areaIndex (0,1,7),true,(130227/1000000)⟩, ⟨areaIndex (7,8,9),true,(26533/200000)⟩,
   ⟨areaIndex (3,4,8),true,(81923/500000)⟩, ⟨areaIndex (0,6,8),true,(15047/125000)⟩, ⟨areaIndex (0,6,7),true,(309003/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(35701/250000)⟩, ⟨areaIndex (1,7,8),true,(73477/500000)⟩, ⟨areaIndex (1,2,5),true,(2543/6250)⟩,
   ⟨areaIndex (1,5,8),true,(214331/1000000)⟩, ⟨areaIndex (4,5,9),true,(293761/1000000)⟩, ⟨areaIndex (1,2,3),true,(2543/6250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[74, 89, 22, 59, 11, 8, 113],⟨areaIndex (1,2,8),true,(250873/1000000)⟩⟩, .regular ⟨.polynomial 33,[118, 5, 93],⟨areaIndex (0,5,8),true,(38297/125000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 112, 107],⟨areaIndex (1,2,3),true,(436873/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 112, 106],⟨areaIndex (1,2,4),true,(436873/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[103, 102, 6],⟨areaIndex (3,8,9),true,(63733/200000)⟩⟩, .regular ⟨.polynomial 36,[96, 94, 7],⟨areaIndex (5,7,9),true,(63733/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 110, 119, 113, 89],⟨areaIndex (2,4,9),true,(123501/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 111, 120, 113, 90],⟨areaIndex (2,5,9),true,(15693/100000)⟩⟩,
   .regular ⟨.polynomial 38,[114, 97, 0, 67, 82],⟨areaIndex (2,5,8),true,(24127/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 72, 125, 119, 42],⟨areaIndex (0,3,7),true,(110059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 7, 112, 122, 3, 120, 88],⟨areaIndex (2,4,7),true,(153671/1000000)⟩⟩, .regular ⟨.polynomial 15,[127, 115, 5, 135, 23, 116, 49],⟨areaIndex (0,7,9),true,(77189/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(77189/250000)⟩, ⟨areaIndex (2,4,7),true,(153671/1000000)⟩, ⟨areaIndex (0,3,7),true,(110059/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(24127/200000)⟩, ⟨areaIndex (2,5,9),true,(15693/100000)⟩, ⟨areaIndex (2,4,9),true,(123501/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(63733/200000)⟩, ⟨areaIndex (3,8,9),true,(63733/200000)⟩, ⟨areaIndex (1,2,4),true,(436873/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(436873/1000000)⟩, ⟨areaIndex (0,5,8),true,(38297/125000)⟩, ⟨areaIndex (1,2,8),true,(250873/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[112, 115, 4, 15, 116, 108, 50],⟨areaIndex (4,8,9),true,(27261/250000)⟩⟩, .regular ⟨.polynomial 41,[125, 104, 114, 20, 75, 112, 92],⟨areaIndex (4,7,8),true,(18819/200000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 8, 125, 116, 22, 112, 52],⟨areaIndex (1,7,9),true,(273567/1000000)⟩⟩, .regular ⟨.polynomial 21,[99, 131, 21],⟨areaIndex (0,4,7),true,(482791/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[132, 4, 88],⟨areaIndex (0,5,9),true,(251521/500000)⟩⟩, .regular ⟨.polynomial 44,[127, 2, 115],⟨areaIndex (1,3,9),true,(459567/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[121, 9, 114],⟨areaIndex (2,4,5),true,(61327/200000)⟩⟩, .regular ⟨.polynomial 42,[115, 6, 108],⟨areaIndex (4,5,9),true,(73761/250000)⟩⟩,
   .support 29 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [18, 108] ⟨areaIndex (1,5,8),true,(13413/62500)⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (1,2,5),true,(436873/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3],⟨areaIndex (2,3,4),false,(138673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[109, 82, 21, 143, 24, 133, 48],⟨areaIndex (1,7,8),true,(29537/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(29537/200000)⟩, ⟨areaIndex (2,3,4),false,(138673/200000)⟩, ⟨areaIndex (1,2,5),true,(436873/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13413/62500)⟩, ⟨areaIndex (4,5,9),true,(73761/250000)⟩, ⟨areaIndex (2,4,5),true,(61327/200000)⟩,
   ⟨areaIndex (1,3,9),true,(459567/1000000)⟩, ⟨areaIndex (0,5,9),true,(251521/500000)⟩, ⟨areaIndex (0,4,7),true,(482791/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(273567/1000000)⟩, ⟨areaIndex (4,7,8),true,(18819/200000)⟩, ⟨areaIndex (4,8,9),true,(27261/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[109, 122, 12, 14, 143, 125, 4],⟨areaIndex (4,5,7),true,(71613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[109, 122, 142, 143, 9, 141],⟨areaIndex (0,6,7),true,(154573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[55, 12, 2, 135, 152, 144, 0],⟨areaIndex (0,6,8),true,(24079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[60, 118, 3, 6, 139, 128, 92],⟨areaIndex (3,4,8),true,(20483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[5, 93, 17, 133, 110, 108],⟨areaIndex (1,4,7),false,(183399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[104, 125, 20, 132, 131, 122, 23],⟨areaIndex (7,8,9),true,(13373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[104, 24, 128, 93, 158, 157, 155],⟨areaIndex (0,1,7),true,(130921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[105, 25, 129, 94, 28, 9, 144],⟨areaIndex (1,2,7),true,(10739/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[106, 121, 27, 91, 29, 10, 145],⟨areaIndex (1,2,8),true,(10739/40000)⟩⟩, .regular ⟨.polynomial 33,[150, 6, 125],⟨areaIndex (0,5,8),true,(61279/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 144, 139],⟨areaIndex (1,2,3),true,(18179/40000)⟩⟩, .regular ⟨.polynomial 1,[2, 144, 138],⟨areaIndex (1,2,4),true,(18179/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(18179/40000)⟩, ⟨areaIndex (1,2,3),true,(18179/40000)⟩, ⟨areaIndex (0,5,8),true,(61279/200000)⟩,
   ⟨areaIndex (1,2,8),true,(10739/40000)⟩, ⟨areaIndex (1,2,7),true,(10739/40000)⟩, ⟨areaIndex (0,1,7),true,(130921/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(13373/100000)⟩, ⟨areaIndex (1,4,7),false,(183399/250000)⟩, ⟨areaIndex (3,4,8),true,(20483/125000)⟩,
   ⟨areaIndex (0,6,8),true,(24079/200000)⟩, ⟨areaIndex (0,6,7),true,(154573/500000)⟩, ⟨areaIndex (4,5,7),true,(71613/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[135, 134, 6],⟨areaIndex (3,8,9),true,(31973/100000)⟩⟩, .regular ⟨.polynomial 36,[128, 126, 7],⟨areaIndex (5,7,9),true,(31973/100000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 142, 151, 145, 121],⟨areaIndex (2,4,9),true,(6293/50000)⟩⟩, .regular ⟨.polynomial 37,[17, 143, 152, 145, 122],⟨areaIndex (2,5,9),true,(160949/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[146, 129, 0, 99, 114],⟨areaIndex (2,5,8),true,(30367/250000)⟩⟩, .regular ⟨.polynomial 12,[10, 104, 157, 151, 74],⟨areaIndex (0,3,7),true,(110231/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 7, 144, 154, 3, 152, 120],⟨areaIndex (2,4,7),true,(39077/250000)⟩⟩, .regular ⟨.polynomial 15,[159, 147, 5, 167, 26, 148, 81],⟨areaIndex (0,7,9),true,(3877/12500)⟩⟩,
   .regular ⟨.polynomial 40,[144, 147, 4, 16, 148, 140, 82],⟨areaIndex (4,8,9),true,(109773/1000000)⟩⟩, .regular ⟨.polynomial 46,[173, 134, 27, 11, 170, 104, 130],⟨areaIndex (1,5,8),true,(110601/500000)⟩⟩,
   .regular ⟨.polynomial 41,[158, 137, 147, 22, 108, 145, 125],⟨areaIndex (4,7,8),true,(94163/1000000)⟩⟩, .regular ⟨.polynomial 21,[131, 163, 22],⟨areaIndex (0,4,7),true,(483213/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(483213/1000000)⟩, ⟨areaIndex (4,7,8),true,(94163/1000000)⟩, ⟨areaIndex (1,5,8),true,(110601/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109773/1000000)⟩, ⟨areaIndex (0,7,9),true,(3877/12500)⟩, ⟨areaIndex (2,4,7),true,(39077/250000)⟩,
   ⟨areaIndex (0,3,7),true,(110231/1000000)⟩, ⟨areaIndex (2,5,8),true,(30367/250000)⟩, ⟨areaIndex (2,5,9),true,(160949/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6293/50000)⟩, ⟨areaIndex (5,7,9),true,(31973/100000)⟩, ⟨areaIndex (3,8,9),true,(31973/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[164, 4, 120],⟨areaIndex (0,5,9),true,(252223/500000)⟩⟩, .regular ⟨.polynomial 25,[152, 8, 145],⟨areaIndex (2,4,5),true,(76867/250000)⟩⟩,
   .regular ⟨.polynomial 42,[146, 5, 139],⟨areaIndex (4,5,9),true,(295773/1000000)⟩⟩, .regular ⟨.polynomial 30,[16],⟨areaIndex (1,2,5),true,(18179/40000)⟩⟩,
   .regular ⟨.polynomial 45,[2],⟨areaIndex (2,3,4),false,(173133/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[139, 112, 19, 173, 22, 163, 78],⟨areaIndex (1,7,8),true,(147817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[139, 152, 10, 12, 173, 155, 3],⟨areaIndex (4,5,7),true,(35843/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[139, 152, 172, 173, 7, 171],⟨areaIndex (0,6,7),true,(309257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[27, 9, 2, 165, 182, 174, 0],⟨areaIndex (0,6,8),true,(24083/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[90, 148, 3, 11, 169, 158, 122],⟨areaIndex (3,4,8),true,(164283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[5, 123, 15, 163, 140, 138],⟨areaIndex (1,4,7),false,(91679/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[134, 155, 18, 162, 161, 152, 21],⟨areaIndex (7,8,9),true,(66961/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(66961/500000)⟩, ⟨areaIndex (1,4,7),false,(91679/125000)⟩, ⟨areaIndex (3,4,8),true,(164283/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(24083/200000)⟩, ⟨areaIndex (0,6,7),true,(309257/1000000)⟩, ⟨areaIndex (4,5,7),true,(35843/250000)⟩,
   ⟨areaIndex (1,7,8),true,(147817/1000000)⟩, ⟨areaIndex (2,3,4),false,(173133/250000)⟩, ⟨areaIndex (1,2,5),true,(18179/40000)⟩,
   ⟨areaIndex (4,5,9),true,(295773/1000000)⟩, ⟨areaIndex (2,4,5),true,(76867/250000)⟩, ⟨areaIndex (0,5,9),true,(252223/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[134, 22, 158, 123, 188, 187, 185],⟨areaIndex (0,1,7),true,(131047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[135, 23, 159, 124, 26, 9, 174],⟨areaIndex (1,2,7),true,(138967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[136, 151, 25, 121, 27, 10, 175],⟨areaIndex (1,2,8),true,(138967/500000)⟩⟩, .regular ⟨.polynomial 33,[180, 6, 155],⟨areaIndex (0,5,8),true,(61283/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 174, 169],⟨areaIndex (1,2,3),true,(231967/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 174, 168],⟨areaIndex (1,2,4),true,(231967/500000)⟩⟩,
   .regular ⟨.polynomial 36,[157, 155, 6],⟨areaIndex (5,7,9),true,(159961/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 171, 180, 174, 150],⟨areaIndex (2,4,9),true,(127127/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 172, 181, 174, 151],⟨areaIndex (2,5,9),true,(40827/250000)⟩⟩, .regular ⟨.polynomial 38,[175, 158, 0, 128, 143],⟨areaIndex (2,5,8),true,(60979/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 133, 186, 180, 103],⟨areaIndex (0,3,7),true,(55131/500000)⟩⟩, .regular ⟨.polynomial 14,[164, 6, 173, 183, 3, 181, 149],⟨areaIndex (2,4,7),true,(6309/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6309/40000)⟩, ⟨areaIndex (0,3,7),true,(55131/500000)⟩, ⟨areaIndex (2,5,8),true,(60979/500000)⟩,
   ⟨areaIndex (2,5,9),true,(40827/250000)⟩, ⟨areaIndex (2,4,9),true,(127127/1000000)⟩, ⟨areaIndex (5,7,9),true,(159961/500000)⟩,
   ⟨areaIndex (1,2,4),true,(231967/500000)⟩, ⟨areaIndex (1,2,3),true,(231967/500000)⟩, ⟨areaIndex (0,5,8),true,(61283/200000)⟩,
   ⟨areaIndex (1,2,8),true,(138967/500000)⟩, ⟨areaIndex (1,2,7),true,(138967/500000)⟩, ⟨areaIndex (0,1,7),true,(131047/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[188, 176, 5, 196, 23, 177, 110],⟨areaIndex (0,7,9),true,(310417/1000000)⟩⟩, .regular ⟨.polynomial 40,[173, 176, 4, 15, 177, 169, 111],⟨areaIndex (4,8,9),true,(4411/40000)⟩⟩,
   .regular ⟨.polynomial 41,[186, 165, 175, 20, 136, 173, 153],⟨areaIndex (4,7,8),true,(2943/31250)⟩⟩, .regular ⟨.polynomial 21,[159, 191, 20],⟨areaIndex (0,4,7),true,(483359/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 3, 148],⟨areaIndex (0,5,9),true,(504703/1000000)⟩⟩, .regular ⟨.polynomial 25,[180, 7, 173],⟨areaIndex (2,4,5),true,(153979/500000)⟩⟩,
   .regular ⟨.polynomial 42,[174, 4, 167],⟨areaIndex (4,5,9),true,(11851/40000)⟩⟩, .regular ⟨.polynomial 30,[14],⟨areaIndex (1,2,5),true,(231967/500000)⟩⟩,
   .regular ⟨.polynomial 45,[2],⟨areaIndex (2,3,4),false,(346021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[167, 140, 17, 201, 20, 191, 106],⟨areaIndex (1,7,8),true,(147841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[167, 180, 9, 11, 201, 183, 3],⟨areaIndex (4,5,7),true,(2869/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[167, 180, 200, 201, 7, 199],⟨areaIndex (0,6,7),true,(61859/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(61859/200000)⟩, ⟨areaIndex (4,5,7),true,(2869/20000)⟩, ⟨areaIndex (1,7,8),true,(147841/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(346021/500000)⟩, ⟨areaIndex (1,2,5),true,(231967/500000)⟩, ⟨areaIndex (4,5,9),true,(11851/40000)⟩,
   ⟨areaIndex (2,4,5),true,(153979/500000)⟩, ⟨areaIndex (0,5,9),true,(504703/1000000)⟩, ⟨areaIndex (0,4,7),true,(483359/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2943/31250)⟩, ⟨areaIndex (4,8,9),true,(4411/40000)⟩, ⟨areaIndex (0,7,9),true,(310417/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[25, 9, 2, 193, 210, 202, 0],⟨areaIndex (0,6,8),true,(60213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[4, 150, 13, 190, 167, 165],⟨areaIndex (1,4,7),false,(146667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[161, 182, 16, 189, 188, 179, 19],⟨areaIndex (7,8,9),true,(133957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[161, 20, 185, 150, 215, 214, 212],⟨areaIndex (0,1,7),true,(131069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[162, 21, 186, 151, 23, 8, 201],⟨areaIndex (1,2,7),true,(282861/1000000)⟩⟩, .regular ⟨.polynomial 33,[206, 4, 181],⟨areaIndex (0,5,8),true,(153213/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 200, 195],⟨areaIndex (1,2,3),true,(468861/1000000)⟩⟩, .regular ⟨.polynomial 36,[182, 180, 4],⟨areaIndex (5,7,9),true,(319957/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 196, 205, 198, 175],⟨areaIndex (2,5,9),true,(6583/40000)⟩⟩, .regular ⟨.polynomial 38,[199, 182, 0, 152, 167],⟨areaIndex (2,5,8),true,(6111/50000)⟩⟩,
   .regular ⟨.polynomial 15,[210, 198, 2, 218, 17, 199, 132],⟨areaIndex (0,7,9),true,(310463/1000000)⟩⟩, .regular ⟨.polynomial 41,[207, 186, 196, 13, 157, 194, 174],⟨areaIndex (4,7,8),true,(47089/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(47089/500000)⟩, ⟨areaIndex (0,7,9),true,(310463/1000000)⟩, ⟨areaIndex (2,5,8),true,(6111/50000)⟩,
   ⟨areaIndex (2,5,9),true,(6583/40000)⟩, ⟨areaIndex (5,7,9),true,(319957/1000000)⟩, ⟨areaIndex (1,2,3),true,(468861/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153213/500000)⟩, ⟨areaIndex (1,2,7),true,(282861/1000000)⟩, ⟨areaIndex (0,1,7),true,(131069/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(133957/1000000)⟩, ⟨areaIndex (1,4,7),false,(146667/200000)⟩, ⟨areaIndex (0,6,8),true,(60213/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[5, 4, 207, 198, 16, 194, 134],⟨areaIndex (1,7,9),true,(72831/250000)⟩⟩, .regular ⟨.polynomial 21,[181, 213, 14],⟨areaIndex (0,4,7),true,(483437/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[214, 3, 170],⟨areaIndex (0,5,9),true,(504749/1000000)⟩⟩, .regular ⟨.polynomial 44,[209, 2, 197],⟨areaIndex (1,3,9),true,(119331/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (1,2,5),true,(468861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[187, 160, 11, 221, 13, 211, 126],⟨areaIndex (1,7,8),true,(29569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[186, 199, 219, 220, 4, 218],⟨areaIndex (0,6,7),true,(61863/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[17, 7, 1, 212, 229, 221, 0],⟨areaIndex (0,6,8),true,(7527/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[179, 200, 10, 207, 206, 197, 12],⟨areaIndex (7,8,9),true,(133963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[179, 13, 203, 168, 233, 232, 230],⟨areaIndex (0,1,7),true,(65537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[180, 14, 204, 169, 15, 5, 219],⟨areaIndex (1,2,7),true,(1427/5000)⟩⟩, .regular ⟨.polynomial 33,[224, 3, 199],⟨areaIndex (0,5,8),true,(4788/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4788/15625)⟩, ⟨areaIndex (1,2,7),true,(1427/5000)⟩, ⟨areaIndex (0,1,7),true,(65537/500000)⟩,
   ⟨areaIndex (7,8,9),true,(133963/1000000)⟩, ⟨areaIndex (0,6,8),true,(7527/62500)⟩, ⟨areaIndex (0,6,7),true,(61863/200000)⟩,
   ⟨areaIndex (1,7,8),true,(29569/200000)⟩, ⟨areaIndex (1,2,5),true,(468861/1000000)⟩, ⟨areaIndex (1,3,9),true,(119331/250000)⟩,
   ⟨areaIndex (0,5,9),true,(504749/1000000)⟩, ⟨areaIndex (0,4,7),true,(483437/1000000)⟩, ⟨areaIndex (1,7,9),true,(72831/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[1, 218, 213],⟨areaIndex (1,2,3),true,(2357/5000)⟩⟩, .regular ⟨.polynomial 35,[208, 207, 4],⟨areaIndex (3,8,9),true,(319963/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[201, 199, 5],⟨areaIndex (5,7,9),true,(319963/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 215, 224, 217, 194],⟨areaIndex (2,5,9),true,(33047/200000)⟩⟩,
   .regular ⟨.polynomial 38,[218, 201, 0, 171, 186],⟨areaIndex (2,5,8),true,(122357/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 176, 229, 223, 146],⟨areaIndex (0,3,7),true,(110269/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[230, 218, 3, 238, 15, 219, 152],⟨areaIndex (0,7,9),true,(38809/125000)⟩⟩, .regular ⟨.polynomial 46,[243, 204, 15, 7, 240, 174, 200],⟨areaIndex (1,5,8),true,(28517/125000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 1, 214],⟨areaIndex (0,3,9),true,(513741/1000000)⟩⟩, .regular ⟨.polynomial 23,[233, 2, 189],⟨areaIndex (0,5,9),true,(252379/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (1,2,5),true,(2357/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[205, 178, 11, 239, 13, 229, 144],⟨areaIndex (1,7,8),true,(73923/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(73923/500000)⟩, ⟨areaIndex (1,2,5),true,(2357/5000)⟩, ⟨areaIndex (0,5,9),true,(252379/500000)⟩,
   ⟨areaIndex (0,3,9),true,(513741/1000000)⟩, ⟨areaIndex (1,5,8),true,(28517/125000)⟩, ⟨areaIndex (0,7,9),true,(38809/125000)⟩,
   ⟨areaIndex (0,3,7),true,(110269/1000000)⟩, ⟨areaIndex (2,5,8),true,(122357/1000000)⟩, ⟨areaIndex (2,5,9),true,(33047/200000)⟩,
   ⟨areaIndex (5,7,9),true,(319963/1000000)⟩, ⟨areaIndex (3,8,9),true,(319963/1000000)⟩, ⟨areaIndex (1,2,3),true,(2357/5000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[204, 217, 237, 238, 3, 162, 220],⟨areaIndex (3,6,9),true,(474717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[154, 212, 1, 5, 233, 222, 186],⟨areaIndex (3,4,8),true,(41181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[197, 218, 9, 225, 224, 215, 11],⟨areaIndex (7,8,9),true,(33491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[197, 12, 221, 186, 14, 4, 236],⟨areaIndex (1,2,7),true,(143351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[198, 213, 14, 183, 15, 5, 237],⟨areaIndex (1,2,8),true,(143351/500000)⟩⟩, .regular ⟨.polynomial 34,[1, 235, 230],⟨areaIndex (1,2,3),true,(236351/500000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 235, 229],⟨areaIndex (1,2,4),true,(236351/500000)⟩⟩, .regular ⟨.polynomial 36,[218, 216, 4],⟨areaIndex (5,7,9),true,(79991/250000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 232, 241, 235, 211],⟨areaIndex (2,4,9),true,(64151/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 233, 242, 235, 212],⟨areaIndex (2,5,9),true,(20697/125000)⟩⟩,
   .regular ⟨.polynomial 38,[236, 219, 0, 189, 204],⟨areaIndex (2,5,8),true,(30607/250000)⟩⟩, .regular ⟨.polynomial 14,[224, 5, 233, 243, 2, 241, 209],⟨areaIndex (2,4,7),true,(159039/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(159039/1000000)⟩, ⟨areaIndex (2,5,8),true,(30607/250000)⟩, ⟨areaIndex (2,5,9),true,(20697/125000)⟩,
   ⟨areaIndex (2,4,9),true,(64151/500000)⟩, ⟨areaIndex (5,7,9),true,(79991/250000)⟩, ⟨areaIndex (1,2,4),true,(236351/500000)⟩,
   ⟨areaIndex (1,2,3),true,(236351/500000)⟩, ⟨areaIndex (1,2,8),true,(143351/500000)⟩, ⟨areaIndex (1,2,7),true,(143351/500000)⟩,
   ⟨areaIndex (7,8,9),true,(33491/250000)⟩, ⟨areaIndex (3,4,8),true,(41181/250000)⟩, ⟨areaIndex (3,6,9),true,(474717/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[248, 236, 4, 256, 14, 237, 170],⟨areaIndex (0,7,9),true,(310473/1000000)⟩⟩, .regular ⟨.polynomial 40,[233, 236, 3, 11, 237, 229, 171],⟨areaIndex (4,8,9),true,(55383/500000)⟩⟩,
   .regular ⟨.polynomial 41,[246, 225, 235, 14, 196, 233, 213],⟨areaIndex (4,7,8),true,(94179/1000000)⟩⟩, .regular ⟨.polynomial 25,[238, 4, 231],⟨areaIndex (2,4,5),true,(77107/250000)⟩⟩,
   .regular ⟨.polynomial 42,[232, 2, 225],⟨areaIndex (4,5,9),true,(148383/500000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (1,2,5),true,(236351/500000)⟩⟩,
   .regular ⟨.polynomial 45,[2],⟨areaIndex (2,3,4),false,(172893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[224, 237, 6, 25, 258, 240, 2],⟨areaIndex (4,5,7),true,(143521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[1, 205, 8, 245, 222, 220],⟨areaIndex (1,4,7),false,(366621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[216, 237, 10, 244, 243, 234, 13],⟨areaIndex (7,8,9),true,(26793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[216, 14, 240, 205, 16, 4, 255],⟨areaIndex (1,2,7),true,(287369/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 253, 248],⟨areaIndex (1,2,3),true,(473369/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(473369/1000000)⟩, ⟨areaIndex (1,2,7),true,(287369/1000000)⟩, ⟨areaIndex (7,8,9),true,(26793/200000)⟩,
   ⟨areaIndex (1,4,7),false,(366621/500000)⟩, ⟨areaIndex (4,5,7),true,(143521/1000000)⟩, ⟨areaIndex (2,3,4),false,(172893/250000)⟩,
   ⟨areaIndex (1,2,5),true,(236351/500000)⟩, ⟨areaIndex (4,5,9),true,(148383/500000)⟩, ⟨areaIndex (2,4,5),true,(77107/250000)⟩,
   ⟨areaIndex (4,7,8),true,(94179/1000000)⟩, ⟨areaIndex (4,8,9),true,(55383/500000)⟩, ⟨areaIndex (0,7,9),true,(310473/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[243, 242, 2],⟨areaIndex (3,8,9),true,(63993/200000)⟩⟩, .regular ⟨.polynomial 36,[236, 234, 3],⟨areaIndex (5,7,9),true,(63993/200000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 0, 257, 248, 8, 244, 184],⟨areaIndex (1,7,9),true,(293817/1000000)⟩⟩, .regular ⟨.polynomial 21,[231, 263, 7],⟨areaIndex (0,4,7),true,(120877/250000)⟩⟩,
   .regular ⟨.polynomial 44,[258, 1, 246],⟨areaIndex (1,3,9),true,(479817/1000000)⟩⟩, .regular ⟨.polynomial 48,[223, 4, 238],⟨areaIndex (3,5,8),false,(393763/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(473369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[235, 248, 268, 269, 3, 267],⟨areaIndex (0,6,7),true,(154667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[11, 17, 32, 261, 278, 270, 0],⟨areaIndex (0,6,8),true,(60219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[227, 7, 251, 216, 9, 2, 266],⟨areaIndex (1,2,7),true,(287711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[228, 243, 9, 213, 10, 3, 267],⟨areaIndex (1,2,8),true,(287711/1000000)⟩⟩, .regular ⟨.polynomial 33,[272, 2, 247],⟨areaIndex (0,5,8),true,(153219/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153219/500000)⟩, ⟨areaIndex (1,2,8),true,(287711/1000000)⟩, ⟨areaIndex (1,2,7),true,(287711/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(60219/500000)⟩, ⟨areaIndex (0,6,7),true,(154667/500000)⟩, ⟨areaIndex (1,2,5),true,(473369/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(393763/1000000)⟩, ⟨areaIndex (1,3,9),true,(479817/1000000)⟩, ⟨areaIndex (0,4,7),true,(120877/250000)⟩,
   ⟨areaIndex (1,7,9),true,(293817/1000000)⟩, ⟨areaIndex (5,7,9),true,(63993/200000)⟩, ⟨areaIndex (3,8,9),true,(63993/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[2, 266, 261],⟨areaIndex (1,2,3),true,(473711/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 266, 260],⟨areaIndex (1,2,4),true,(473711/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[286, 247, 9, 2, 283, 217, 243],⟨areaIndex (1,5,8),true,(22911/100000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (1,2,5),true,(473711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[244, 257, 277, 278, 289, 2, 0],⟨areaIndex (1,2,6),true,(293027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[194, 252, 41, 2, 273, 262, 226],⟨areaIndex (3,4,8),true,(82393/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(82393/500000)⟩, ⟨areaIndex (1,2,6),true,(293027/1000000)⟩, ⟨areaIndex (1,2,5),true,(473711/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(22911/100000)⟩, ⟨areaIndex (1,2,4),true,(473711/1000000)⟩, ⟨areaIndex (1,2,3),true,(473711/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(168013/1000000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(153219/500000)⟩, ⟨areaIndex (1,2,3),true,(473711/1000000)⟩, ⟨areaIndex (1,2,6),true,(293027/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(82393/500000)⟩, ⟨areaIndex (3,5,8),false,(393763/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,6,9),true,(474717/1000000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(63993/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllpStage0
