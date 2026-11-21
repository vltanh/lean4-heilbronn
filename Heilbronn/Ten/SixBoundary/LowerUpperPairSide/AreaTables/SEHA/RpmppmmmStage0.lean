module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(559463/1000000)), ((6543/10000),(881577/1000000)), ((133081/250000),(907/1000)), ((6543/10000),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((205241/500000),(788577/1000000)), ((38217/100000),(24503/31250)), ((136257/1000000),(536943/1000000)), ((61317/125000),(844767/1000000)), ((802521/1000000),(1)), ((119863/1000000),(548263/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(523383795393/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(398975719/500000000)⟩, ⟨areaIndex (3,5,9),false,(805502547/1000000000)⟩,
   ⟨areaIndex (2,5,7),false,(404569383/625000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(9391501/10000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,8),false,(668703301523/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(264874826623/1000000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(110436862223/200000000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(407570722623/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(3322947609/10000000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(3322947609/10000000000)⟩, ⟨areaIndex (0,2,4),true,(6543/10000)⟩,
   ⟨areaIndex (0,2,3),true,(3897362323/10000000000)⟩, ⟨areaIndex (0,1,9),true,(96192574623/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(34290488223/200000000000)⟩, ⟨areaIndex (0,1,3),true,(32691613079/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (523383795393/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (398975719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (805502547/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (404569383/625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (9391501/10000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (668703301523/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (264874826623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (110436862223/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (407570722623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (3322947609/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3322947609/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6543/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3897362323/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (96192574623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34290488223/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (32691613079/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 4 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 5 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 4 5 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 3 5 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 3 5 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 8 4 5 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 7 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 9 3 5 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 8 0 2 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 9 2 3 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 3 4 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (5,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,2,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,5,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 2 3 4 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 3 1 2 4 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 5 2 4 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 9 0 2 4 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 9 0 2 4 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,4,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,5,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (3,5,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def terms77 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation78 : Relation := .fan (0,3,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,3,4) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (5,7,9) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 7 3 4 5 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 8 3 4 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 4 7 0 1 2 5

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,3,4,5)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,3,5,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (2,3,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (4,5,7,9)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (0,3,8) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (0,5,7) 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (2,3,5) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (2,3,8) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (3,8,9) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 3 8 0 2 5 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 3 8 0 5 7 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (0,4,5,7)

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   clause48_holds S hbox hs,
   clause49_holds S hbox hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 31, 23],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 19],⟨areaIndex (3,8,9),false,(619503/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 20],⟨areaIndex (4,8,9),false,(38247/62500)⟩⟩, .regular ⟨.polynomial 3,[62, 37, 55, 46, 20],⟨areaIndex (1,2,5),true,(22297/125000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 39, 46, 40, 12],⟨areaIndex (2,5,9),true,(116903/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 30, 54, 40, 10],⟨areaIndex (0,3,9),true,(14269/40000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 30, 54, 32, 20],⟨areaIndex (3,5,7),true,(27363/250000)⟩⟩, .regular ⟨.polynomial 7,[55, 32, 1, 0, 22],⟨areaIndex (3,7,9),true,(117693/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 0, 33, 32, 6],⟨areaIndex (3,5,7),true,(121851/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 42, 62, 48, 16],⟨areaIndex (0,4,7),true,(98977/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 43, 49, 44, 17],⟨areaIndex (4,5,7),true,(37343/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 37, 60, 42, 16],⟨areaIndex (0,5,8),true,(101629/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(101629/1000000)⟩, ⟨areaIndex (4,5,7),true,(37343/250000)⟩, ⟨areaIndex (0,4,7),true,(98977/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(121851/1000000)⟩, ⟨areaIndex (3,7,9),true,(117693/1000000)⟩, ⟨areaIndex (3,5,7),true,(27363/250000)⟩,
   ⟨areaIndex (0,3,9),true,(14269/40000)⟩, ⟨areaIndex (2,5,9),true,(116903/1000000)⟩, ⟨areaIndex (1,2,5),true,(22297/125000)⟩,
   ⟨areaIndex (4,8,9),false,(38247/62500)⟩, ⟨areaIndex (3,8,9),false,(619503/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 32, 0, 3, 22],⟨areaIndex (3,5,8),true,(55417/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 32, 58, 4, 15],⟨areaIndex (0,5,7),true,(302033/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 32, 59, 1, 16],⟨areaIndex (0,5,8),true,(68103/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 35, 46, 6, 18],⟨areaIndex (3,5,8),true,(58607/500000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 34, 11, 0, 18],⟨areaIndex (2,5,8),true,(97137/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 37, 0, 6, 20],⟨areaIndex (4,5,8),true,(61061/500000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 36, 13, 0, 19],⟨areaIndex (2,5,8),true,(3951/40000)⟩⟩, .regular ⟨.polynomial 19,[10, 37, 44, 39, 19],⟨areaIndex (3,5,8),true,(18121/125000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 38, 42, 40, 20],⟨areaIndex (4,5,8),true,(74929/500000)⟩⟩, .regular ⟨.polynomial 21,[72, 46, 66, 56, 34],⟨areaIndex (2,5,9),true,(2603/20000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 44, 0, 49, 24],⟨areaIndex (2,4,9),true,(5947/62500)⟩⟩, .regular ⟨.polynomial 23,[48, 76, 1, 73, 58, 70, 28],⟨areaIndex (0,4,9),true,(22203/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(22203/40000)⟩, ⟨areaIndex (2,4,9),true,(5947/62500)⟩, ⟨areaIndex (2,5,9),true,(2603/20000)⟩,
   ⟨areaIndex (4,5,8),true,(74929/500000)⟩, ⟨areaIndex (3,5,8),true,(18121/125000)⟩, ⟨areaIndex (2,5,8),true,(3951/40000)⟩,
   ⟨areaIndex (4,5,8),true,(61061/500000)⟩, ⟨areaIndex (2,5,8),true,(97137/1000000)⟩, ⟨areaIndex (3,5,8),true,(58607/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68103/500000)⟩, ⟨areaIndex (0,5,7),true,(302033/1000000)⟩, ⟨areaIndex (3,5,8),true,(55417/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 70, 44, 77, 5, 14, 36],⟨areaIndex (2,7,8),true,(7779/62500)⟩⟩, .regular ⟨.polynomial 25,[45, 1, 43, 15, 44, 71, 37],⟨areaIndex (7,8,9),true,(22367/200000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 3, 45, 79, 71, 59, 30],⟨areaIndex (0,7,9),true,(282667/1000000)⟩⟩, .regular ⟨.polynomial 27,[47, 64, 51, 61, 7, 60, 26],⟨areaIndex (3,5,7),true,(25601/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 5, 47, 65, 53, 61, 32],⟨areaIndex (3,7,9),true,(62253/500000)⟩⟩, .regular ⟨.polynomial 29,[48, 57, 50, 9, 51, 53, 27],⟨areaIndex (4,5,7),true,(167829/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 0, 79, 69, 86, 59, 36],⟨areaIndex (0,4,7),true,(50811/500000)⟩⟩, .regular ⟨.polynomial 31,[56, 64, 9, 60, 66, 1, 36],⟨areaIndex (4,7,9),true,(98231/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[52, 59, 56, 54, 12, 0, 29],⟨areaIndex (3,5,7),true,(17859/125000)⟩⟩, .regular ⟨.polynomial 33,[86, 51, 10, 18, 84, 12, 44],⟨areaIndex (2,5,8),true,(6231/62500)⟩⟩,
   .regular ⟨.polynomial 34,[77, 53, 67, 72, 73, 12, 35],⟨areaIndex (1,2,7),true,(14359/100000)⟩⟩, .regular ⟨.polynomial 35,[72, 54, 64, 13, 68, 60, 36],⟨areaIndex (2,3,7),true,(137459/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(137459/1000000)⟩, ⟨areaIndex (1,2,7),true,(14359/100000)⟩, ⟨areaIndex (2,5,8),true,(6231/62500)⟩,
   ⟨areaIndex (3,5,7),true,(17859/125000)⟩, ⟨areaIndex (4,7,9),true,(98231/1000000)⟩, ⟨areaIndex (0,4,7),true,(50811/500000)⟩,
   ⟨areaIndex (4,5,7),true,(167829/1000000)⟩, ⟨areaIndex (3,7,9),true,(62253/500000)⟩, ⟨areaIndex (3,5,7),true,(25601/200000)⟩,
   ⟨areaIndex (0,7,9),true,(282667/1000000)⟩, ⟨areaIndex (7,8,9),true,(22367/200000)⟩, ⟨areaIndex (2,7,8),true,(7779/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[66, 10, 58, 60, 63, 56, 38],⟨areaIndex (4,7,8),true,(4151/40000)⟩⟩, .regular ⟨.polynomial 37,[85, 6, 66],⟨areaIndex (0,3,4),true,(143811/500000)⟩⟩,
   .regular ⟨.polynomial 38,[53, 86, 5],⟨areaIndex (0,5,7),false,(128853/200000)⟩⟩, .regular ⟨.polynomial 39,[85, 24, 18],⟨areaIndex (0,4,5),true,(47383/125000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 84, 60],⟨areaIndex (0,5,7),true,(161103/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 80, 74],⟨areaIndex (1,2,4),true,(32959/100000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 17, 66],⟨areaIndex (2,3,8),true,(354923/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 18, 63],⟨areaIndex (2,5,7),true,(7929/25000)⟩⟩,
   .regular ⟨.polynomial 44,[68, 15, 18],⟨areaIndex (3,8,9),true,(329341/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 13, 19],⟨areaIndex (4,8,9),true,(313841/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[66, 64, 20],⟨areaIndex (5,7,9),true,(59567/200000)⟩⟩, .regular ⟨.polynomial 47,[69],⟨areaIndex (2,5,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(59567/200000)⟩, ⟨areaIndex (4,8,9),true,(313841/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(329341/1000000)⟩, ⟨areaIndex (2,5,7),true,(7929/25000)⟩, ⟨areaIndex (2,3,8),true,(354923/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(32959/100000)⟩, ⟨areaIndex (0,5,7),true,(161103/500000)⟩, ⟨areaIndex (0,4,5),true,(47383/125000)⟩,
   ⟨areaIndex (0,5,7),false,(128853/200000)⟩, ⟨areaIndex (0,3,4),true,(143811/500000)⟩, ⟨areaIndex (4,7,8),true,(4151/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[70],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 48,[76],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[80],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 49,[76],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (0,2,5),true,(47383/125000)⟩⟩, .regular ⟨.polynomial 51,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[69, 21, 13, 102, 105, 89, 32],⟨areaIndex (2,7,9),true,(3877/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[66, 23, 28, 24, 114, 13, 97],⟨areaIndex (1,2,7),true,(168983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[17, 76, 100, 41, 18, 86, 85],⟨areaIndex (3,4,8),true,(121093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,9, true⟩,[64, 90, 96, 1, 112, 108, 68],⟨areaIndex (0,7,9),false,(646467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 38, 24, 15, 4],⟨areaIndex (2,3,8),false,(10349/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 83, 34, 23, 93, 89, 38],⟨areaIndex (4,5,7),true,(189187/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(189187/1000000)⟩, ⟨areaIndex (2,3,8),false,(10349/15625)⟩, ⟨areaIndex (0,7,9),false,(646467/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121093/1000000)⟩, ⟨areaIndex (1,2,7),true,(168983/1000000)⟩, ⟨areaIndex (2,7,9),true,(3877/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(47383/125000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[64, 0, 16, 93, 64],⟨areaIndex (2,5,7),false,(59939/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[65, 1, 17, 94, 96, 88, 86],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[1, 82, 37, 28, 113, 71, 4],⟨areaIndex (0,8,9),false,(345141/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[12, 16, 1, 30, 11, 14],⟨areaIndex (3,4,7),false,(115707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[13, 82, 19, 44, 113, 109],⟨areaIndex (0,5,8),true,(78529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[14, 83, 20, 45, 11, 100],⟨areaIndex (2,3,8),false,(615667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[15, 84, 21, 46, 15],⟨areaIndex (3,8,9),false,(549169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, true⟩,[0, 41, 5, 91, 80, 4],⟨areaIndex (0,7,9),false,(313127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[1, 42, 6, 92, 2, 103],⟨areaIndex (2,3,7),false,(9257/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[2, 43, 7, 93, 49, 94],⟨areaIndex (3,5,7),true,(39703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[3, 44, 8, 94, 100, 49, 92],⟨areaIndex (4,5,7),true,(21097/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[21, 24, 39, 0, 124, 18, 122],⟨areaIndex (0,2,7),true,(170541/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(170541/500000)⟩, ⟨areaIndex (4,5,7),true,(21097/100000)⟩, ⟨areaIndex (3,5,7),true,(39703/250000)⟩,
   ⟨areaIndex (2,3,7),false,(9257/25000)⟩, ⟨areaIndex (0,7,9),false,(313127/500000)⟩, ⟨areaIndex (3,8,9),false,(549169/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(615667/1000000)⟩, ⟨areaIndex (0,5,8),true,(78529/500000)⟩, ⟨areaIndex (3,4,7),false,(115707/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(345141/500000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (2,5,7),false,(59939/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[22, 25, 40, 1, 30, 68, 114],⟨areaIndex (1,2,7),true,(96587/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[23, 26, 41, 2, 23],⟨areaIndex (5,7,9),false,(29871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[24, 92, 28, 53, 108, 52],⟨areaIndex (2,5,8),true,(53387/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,9, true⟩,[1, 49, 93, 95, 84, 7],⟨areaIndex (0,8,9),false,(41217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[2, 50, 94, 96, 22, 7, 111],⟨areaIndex (2,3,8),false,(24319/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 51, 95, 97, 7, 102],⟨areaIndex (3,5,8),true,(33189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[4, 52, 96, 98, 7, 100],⟨areaIndex (4,5,8),true,(35219/200000)⟩⟩, .regular ⟨.polynomial 52,[42, 99],⟨areaIndex (2,4,5),true,(5629/8000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 100],⟨areaIndex (4,5,9),true,(5629/8000)⟩⟩, .regular ⟨.polynomial 54,[127, 16, 2],⟨areaIndex (0,4,5),true,(426153/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 121, 115],⟨areaIndex (1,2,4),true,(189587/500000)⟩⟩, .regular ⟨.polynomial 56,[8, 58, 103],⟨areaIndex (2,5,7),true,(162119/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(162119/500000)⟩, ⟨areaIndex (1,2,4),true,(189587/500000)⟩, ⟨areaIndex (0,4,5),true,(426153/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5629/8000)⟩, ⟨areaIndex (2,4,5),true,(5629/8000)⟩, ⟨areaIndex (4,5,8),true,(35219/200000)⟩,
   ⟨areaIndex (3,5,8),true,(33189/200000)⟩, ⟨areaIndex (2,3,8),false,(24319/40000)⟩, ⟨areaIndex (0,8,9),false,(41217/62500)⟩,
   ⟨areaIndex (2,5,8),true,(53387/500000)⟩, ⟨areaIndex (5,7,9),false,(29871/62500)⟩, ⟨areaIndex (1,2,7),true,(96587/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[33, 14, 22],⟨areaIndex (5,7,9),false,(117981/250000)⟩⟩, .regular ⟨.polynomial 1,[34, 7, 103],⟨areaIndex (3,8,9),false,(8253/15625)⟩⟩,
   .regular ⟨.polynomial 2,[36, 7, 104],⟨areaIndex (4,8,9),false,(259021/500000)⟩⟩, .regular ⟨.polynomial 3,[146, 7, 34, 4, 104],⟨areaIndex (1,2,5),true,(118633/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 123, 130, 124, 40],⟨areaIndex (1,2,3),true,(283031/1000000)⟩⟩, .regular ⟨.polynomial 58,[147, 19, 137, 130, 104],⟨areaIndex (1,3,7),true,(51413/500000)⟩⟩,
   .regular ⟨.polynomial 59,[144, 20, 138, 126, 105],⟨areaIndex (2,3,7),true,(28731/200000)⟩⟩, .regular ⟨.polynomial 60,[106, 27, 139, 121, 53],⟨areaIndex (3,5,7),false,(323999/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 30, 117, 116, 6],⟨areaIndex (3,5,7),true,(171331/1000000)⟩⟩, .regular ⟨.polynomial 61,[105, 44, 104, 41, 12],⟨areaIndex (0,3,4),false,(438091/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[143, 112, 139, 16, 43],⟨areaIndex (0,5,8),true,(2099/12500)⟩⟩, .regular ⟨.polynomial 62,[7, 120, 136, 73, 41],⟨areaIndex (1,5,9),true,(281131/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(281131/1000000)⟩, ⟨areaIndex (0,5,8),true,(2099/12500)⟩, ⟨areaIndex (0,3,4),false,(438091/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(171331/1000000)⟩, ⟨areaIndex (3,5,7),false,(323999/1000000)⟩, ⟨areaIndex (2,3,7),true,(28731/200000)⟩,
   ⟨areaIndex (1,3,7),true,(51413/500000)⟩, ⟨areaIndex (1,2,3),true,(283031/1000000)⟩, ⟨areaIndex (1,2,5),true,(118633/500000)⟩,
   ⟨areaIndex (4,8,9),false,(259021/500000)⟩, ⟨areaIndex (3,8,9),false,(8253/15625)⟩, ⟨areaIndex (5,7,9),false,(117981/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[137, 114, 0, 18, 45],⟨areaIndex (1,5,8),true,(8829/62500)⟩⟩, .regular ⟨.polynomial 18,[17, 115, 75, 18, 47],⟨areaIndex (2,5,8),true,(112249/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 116, 123, 118, 13],⟨areaIndex (3,5,8),true,(85263/500000)⟩⟩, .regular ⟨.polynomial 20,[28, 117, 18, 119, 14],⟨areaIndex (4,5,8),true,(36047/200000)⟩⟩,
   .regular ⟨.polynomial 64,[148, 63, 69, 124, 36],⟨areaIndex (0,7,8),true,(5159/31250)⟩⟩, .regular ⟨.polynomial 65,[11, 64, 140, 125, 37],⟨areaIndex (1,7,8),true,(166971/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 122, 18, 126, 10],⟨areaIndex (2,7,8),true,(134303/1000000)⟩⟩, .regular ⟨.polynomial 67,[127, 56, 41, 123, 11],⟨areaIndex (7,8,9),true,(65191/500000)⟩⟩,
   .regular ⟨.polynomial 22,[139, 23, 82, 131, 53],⟨areaIndex (2,4,9),true,(9851/100000)⟩⟩, .regular ⟨.polynomial 68,[135, 156, 130, 158, 56, 121, 55],⟨areaIndex (0,2,3),true,(202193/500000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 154, 139, 164, 145, 0, 12],⟨areaIndex (1,2,7),true,(201037/1000000)⟩⟩, .regular ⟨.polynomial 70,[140, 132, 52, 137, 2, 14, 53],⟨areaIndex (4,7,9),true,(49853/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(49853/500000)⟩, ⟨areaIndex (1,2,7),true,(201037/1000000)⟩, ⟨areaIndex (0,2,3),true,(202193/500000)⟩,
   ⟨areaIndex (2,4,9),true,(9851/100000)⟩, ⟨areaIndex (7,8,9),true,(65191/500000)⟩, ⟨areaIndex (2,7,8),true,(134303/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(166971/1000000)⟩, ⟨areaIndex (0,7,8),true,(5159/31250)⟩, ⟨areaIndex (4,5,8),true,(36047/200000)⟩,
   ⟨areaIndex (3,5,8),true,(85263/500000)⟩, ⟨areaIndex (2,5,8),true,(112249/1000000)⟩, ⟨areaIndex (1,5,8),true,(8829/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[61, 51, 0, 9, 27, 132, 22],⟨areaIndex (4,5,7),true,(5609/25000)⟩⟩, .regular ⟨.polynomial 71,[162, 134, 27, 144, 125, 60, 113],⟨areaIndex (0,3,9),true,(396211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[168, 1, 159, 149, 166, 139, 116],⟨areaIndex (0,4,7),true,(22191/200000)⟩⟩, .regular ⟨.polynomial 31,[136, 144, 89, 140, 146, 2, 57],⟨areaIndex (4,7,9),true,(107509/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[132, 139, 136, 31, 13, 0, 25],⟨areaIndex (3,5,7),true,(223/1250)⟩⟩, .regular ⟨.polynomial 36,[143, 9, 32, 137, 140, 133, 62],⟨areaIndex (4,7,8),true,(4381/40000)⟩⟩,
   .regular ⟨.polynomial 72,[167, 67, 32, 59, 61, 2, 118],⟨areaIndex (0,7,9),true,(314131/1000000)⟩⟩, .regular ⟨.polynomial 37,[163, 4, 144],⟨areaIndex (0,3,4),true,(59391/200000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 127, 67],⟨areaIndex (0,3,9),false,(769319/1000000)⟩⟩, .regular ⟨.polynomial 38,[132, 165, 4],⟨areaIndex (0,5,7),false,(608737/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[166, 17, 142],⟨areaIndex (0,3,8),true,(21943/62500)⟩⟩, .regular ⟨.polynomial 39,[165, 24, 19],⟨areaIndex (0,4,5),true,(88231/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(88231/200000)⟩, ⟨areaIndex (0,3,8),true,(21943/62500)⟩, ⟨areaIndex (0,5,7),false,(608737/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(769319/1000000)⟩, ⟨areaIndex (0,3,4),true,(59391/200000)⟩, ⟨areaIndex (0,7,9),true,(314131/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4381/40000)⟩, ⟨areaIndex (3,5,7),true,(223/1250)⟩, ⟨areaIndex (4,7,9),true,(107509/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(22191/200000)⟩, ⟨areaIndex (0,3,9),true,(396211/1000000)⟩, ⟨areaIndex (4,5,7),true,(5609/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[25, 19, 140],⟨areaIndex (0,5,7),true,(53251/125000)⟩⟩, .regular ⟨.polynomial 41,[14, 160, 154],⟨areaIndex (1,2,4),true,(387037/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 20, 142],⟨areaIndex (1,5,7),true,(80247/200000)⟩⟩, .regular ⟨.polynomial 43,[25, 20, 143],⟨areaIndex (2,5,7),true,(10611/31250)⟩⟩,
   .regular ⟨.polynomial 76,[25, 73, 142],⟨areaIndex (3,8,9),false,(523611/1000000)⟩⟩, .regular ⟨.polynomial 44,[149, 63, 21],⟨areaIndex (3,8,9),true,(379783/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 14, 22],⟨areaIndex (4,8,9),true,(43427/125000)⟩⟩, .regular ⟨.polynomial 46,[147, 145, 23],⟨areaIndex (5,7,9),true,(158191/500000)⟩⟩,
   .regular ⟨.polynomial 48,[47],⟨areaIndex (3,4,9),false,(2758/15625)⟩⟩, .regular ⟨.polynomial 77,[40],⟨areaIndex (1,2,5),true,(283031/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (0,2,5),true,(88231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[146, 18, 10, 179, 189, 172],⟨areaIndex (1,3,7),true,(3327/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3327/31250)⟩, ⟨areaIndex (0,2,5),true,(88231/200000)⟩, ⟨areaIndex (1,2,5),true,(283031/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(2758/15625)⟩, ⟨areaIndex (5,7,9),true,(158191/500000)⟩, ⟨areaIndex (4,8,9),true,(43427/125000)⟩,
   ⟨areaIndex (3,8,9),true,(379783/1000000)⟩, ⟨areaIndex (3,8,9),false,(523611/1000000)⟩, ⟨areaIndex (2,5,7),true,(10611/31250)⟩,
   ⟨areaIndex (1,5,7),true,(80247/200000)⟩, ⟨areaIndex (1,2,4),true,(387037/1000000)⟩, ⟨areaIndex (0,5,7),true,(53251/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[147, 19, 11, 180, 26, 168],⟨areaIndex (2,3,7),true,(155299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[148, 20, 12, 181, 2, 79],⟨areaIndex (2,5,7),false,(537897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[16, 154, 33, 39, 62, 10],⟨areaIndex (2,7,8),true,(72097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[17, 155, 34, 40, 19, 165, 164],⟨areaIndex (3,4,8),true,(124159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,7,9, true⟩,[18, 156, 35, 41, 21, 8],⟨areaIndex (7,8,9),true,(133793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[143, 24, 14, 5, 179, 172, 115],⟨areaIndex (2,7,9),true,(48497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,9, true⟩,[61, 162, 3, 5, 189, 21, 62],⟨areaIndex (0,7,9),false,(304677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[5, 159, 4, 41, 190, 148, 0],⟨areaIndex (0,8,9),false,(655379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[89, 158, 14, 41, 155, 30],⟨areaIndex (0,3,8),false,(499641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[16, 4, 79, 165, 0, 31],⟨areaIndex (0,3,7),false,(212859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, true⟩,[17, 5, 80, 166, 25, 2],⟨areaIndex (0,7,9),false,(119729/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[18, 6, 81, 167, 173, 43, 62],⟨areaIndex (4,5,7),true,(227511/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(227511/1000000)⟩, ⟨areaIndex (0,7,9),false,(119729/200000)⟩, ⟨areaIndex (0,3,7),false,(212859/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(499641/1000000)⟩, ⟨areaIndex (0,8,9),false,(655379/1000000)⟩, ⟨areaIndex (0,7,9),false,(304677/500000)⟩,
   ⟨areaIndex (2,7,9),true,(48497/500000)⟩, ⟨areaIndex (7,8,9),true,(133793/1000000)⟩, ⟨areaIndex (3,4,8),true,(124159/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(72097/500000)⟩, ⟨areaIndex (2,5,7),false,(537897/1000000)⟩, ⟨areaIndex (2,3,7),true,(155299/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[94, 16, 32, 0, 197, 13, 195],⟨areaIndex (0,2,7),true,(4577/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[95, 17, 33, 1, 23, 15, 187],⟨areaIndex (1,2,7),true,(11857/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[96, 18, 34, 2, 94, 17],⟨areaIndex (3,4,7),false,(5427/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[97, 19, 35, 3, 97],⟨areaIndex (5,7,9),false,(452117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[98, 166, 21, 48, 68, 126],⟨areaIndex (2,5,8),true,(56467/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[1, 12, 167, 169, 164, 7, 39],⟨areaIndex (0,3,8),false,(30021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[2, 13, 168, 170, 29, 195],⟨areaIndex (0,5,8),true,(85733/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,9, true⟩,[3, 14, 169, 171, 160, 8],⟨areaIndex (0,8,9),false,(80149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 15, 170, 172, 39, 177],⟨areaIndex (3,5,8),true,(179451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[5, 16, 171, 173, 9, 72],⟨areaIndex (4,5,8),true,(191533/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[40, 174],⟨areaIndex (2,4,5),true,(227/320)⟩⟩, .regular ⟨.polynomial 53,[41, 175],⟨areaIndex (4,5,9),true,(227/320)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(227/320)⟩, ⟨areaIndex (2,4,5),true,(227/320)⟩, ⟨areaIndex (4,5,8),true,(191533/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(179451/1000000)⟩, ⟨areaIndex (0,8,9),false,(80149/125000)⟩, ⟨areaIndex (0,5,8),true,(85733/500000)⟩,
   ⟨areaIndex (0,3,8),false,(30021/62500)⟩, ⟨areaIndex (2,5,8),true,(56467/500000)⟩, ⟨areaIndex (5,7,9),false,(452117/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(5427/50000)⟩, ⟨areaIndex (1,2,7),true,(11857/50000)⟩, ⟨areaIndex (0,2,7),true,(4577/12500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 78,[37, 5, 3],⟨areaIndex (0,3,5),true,(140401/200000)⟩⟩, .regular ⟨.polynomial 78,[172, 38, 4],⟨areaIndex (0,5,8),false,(174799/500000)⟩⟩,
   .regular ⟨.polynomial 54,[204, 7, 4],⟨areaIndex (0,4,5),true,(455999/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 198, 192],⟨areaIndex (1,2,4),true,(21157/50000)⟩⟩,
   .regular ⟨.polynomial 79,[28, 199, 189],⟨areaIndex (1,3,4),true,(18279/62500)⟩⟩, .regular ⟨.polynomial 56,[12, 26, 181],⟨areaIndex (2,5,7),true,(21883/62500)⟩⟩,
   .regular ⟨.polynomial 1,[111, 9, 180],⟨areaIndex (3,8,9),false,(257343/500000)⟩⟩, .regular ⟨.polynomial 2,[113, 9, 181],⟨areaIndex (4,8,9),false,(125651/250000)⟩⟩,
   .regular ⟨.polynomial 80,[184, 182, 27],⟨areaIndex (5,7,9),true,(319793/1000000)⟩⟩, .regular ⟨.polynomial 3,[224, 10, 34, 5, 182],⟨areaIndex (1,2,5),true,(286579/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 201, 208, 202, 174],⟨areaIndex (2,5,9),true,(131403/1000000)⟩⟩, .regular ⟨.polynomial 60,[182, 20, 215, 197, 51],⟨areaIndex (3,5,7),false,(146287/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(146287/500000)⟩, ⟨areaIndex (2,5,9),true,(131403/1000000)⟩, ⟨areaIndex (1,2,5),true,(286579/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(319793/1000000)⟩, ⟨areaIndex (4,8,9),false,(125651/250000)⟩, ⟨areaIndex (3,8,9),false,(257343/500000)⟩,
   ⟨areaIndex (2,5,7),true,(21883/62500)⟩, ⟨areaIndex (1,3,4),true,(18279/62500)⟩, ⟨areaIndex (1,2,4),true,(21157/50000)⟩,
   ⟨areaIndex (0,4,5),true,(455999/1000000)⟩, ⟨areaIndex (0,5,8),false,(174799/500000)⟩, ⟨areaIndex (0,3,5),true,(140401/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 81,[52, 192, 216, 32, 21],⟨areaIndex (0,3,8),true,(360821/1000000)⟩⟩, .regular ⟨.polynomial 82,[8, 193, 37, 33, 22],⟨areaIndex (1,3,8),true,(2979/8000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 108, 195, 194, 7],⟨areaIndex (3,5,7),true,(179931/1000000)⟩⟩, .regular ⟨.polynomial 83,[40, 196, 14, 4, 117],⟨areaIndex (0,5,9),true,(219629/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 190, 0, 19, 121],⟨areaIndex (0,5,8),true,(183083/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 198, 214, 6, 119],⟨areaIndex (1,5,9),true,(319823/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[215, 192, 0, 21, 123],⟨areaIndex (1,5,8),true,(38727/250000)⟩⟩, .regular ⟨.polynomial 18,[20, 193, 8, 21, 125],⟨areaIndex (2,5,8),true,(57893/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 194, 201, 196, 28],⟨areaIndex (3,5,8),true,(89883/500000)⟩⟩, .regular ⟨.polynomial 20,[33, 195, 21, 197, 29],⟨areaIndex (4,5,8),true,(48179/250000)⟩⟩,
   .regular ⟨.polynomial 84,[33, 7, 226, 16, 60],⟨areaIndex (2,3,7),true,(4043/25000)⟩⟩, .regular ⟨.polynomial 64,[227, 65, 68, 203, 32],⟨areaIndex (0,7,8),true,(188913/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(188913/1000000)⟩, ⟨areaIndex (2,3,7),true,(4043/25000)⟩, ⟨areaIndex (4,5,8),true,(48179/250000)⟩,
   ⟨areaIndex (3,5,8),true,(89883/500000)⟩, ⟨areaIndex (2,5,8),true,(57893/500000)⟩, ⟨areaIndex (1,5,8),true,(38727/250000)⟩,
   ⟨areaIndex (1,5,9),true,(319823/1000000)⟩, ⟨areaIndex (0,5,8),true,(183083/1000000)⟩, ⟨areaIndex (0,5,9),true,(219629/500000)⟩,
   ⟨areaIndex (3,5,7),true,(179931/1000000)⟩, ⟨areaIndex (1,3,8),true,(2979/8000)⟩, ⟨areaIndex (0,3,8),true,(360821/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[48, 66, 219, 204, 33],⟨areaIndex (1,7,8),true,(37423/200000)⟩⟩, .regular ⟨.polynomial 66,[2, 201, 19, 205, 13],⟨areaIndex (2,7,8),true,(1627/10000)⟩⟩,
   .regular ⟨.polynomial 67,[206, 17, 120, 202, 14],⟨areaIndex (7,8,9),true,(75683/500000)⟩⟩, .regular ⟨.polynomial 21,[234, 208, 11, 218, 66],⟨areaIndex (2,5,9),true,(27399/200000)⟩⟩,
   .regular ⟨.polynomial 68,[214, 235, 209, 237, 55, 200, 134],⟨areaIndex (0,2,3),true,(206937/500000)⟩⟩, .regular ⟨.polynomial 85,[133, 42, 56, 67, 29, 233, 210],⟨areaIndex (0,4,7),false,(27541/125000)⟩⟩,
   .regular ⟨.polynomial 86,[30, 17, 134, 34, 57, 28, 135],⟨areaIndex (0,4,8),true,(47577/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 51, 75, 10, 31, 211, 24],⟨areaIndex (4,5,7),true,(242873/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[241, 213, 29, 223, 204, 59, 192],⟨areaIndex (0,3,9),true,(407831/1000000)⟩⟩, .regular ⟨.polynomial 87,[248, 1, 58, 228, 245, 222, 3],⟨areaIndex (1,2,5),true,(327981/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[248, 2, 33, 229, 246, 219, 196],⟨areaIndex (0,4,7),true,(114763/1000000)⟩⟩, .regular ⟨.polynomial 31,[216, 224, 7, 220, 226, 3, 137],⟨areaIndex (4,7,9),true,(110109/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(110109/1000000)⟩, ⟨areaIndex (0,4,7),true,(114763/1000000)⟩, ⟨areaIndex (1,2,5),true,(327981/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(407831/1000000)⟩, ⟨areaIndex (4,5,7),true,(242873/1000000)⟩, ⟨areaIndex (0,4,8),true,(47577/500000)⟩,
   ⟨areaIndex (0,4,7),false,(27541/125000)⟩, ⟨areaIndex (0,2,3),true,(206937/500000)⟩, ⟨areaIndex (2,5,9),true,(27399/200000)⟩,
   ⟨areaIndex (7,8,9),true,(75683/500000)⟩, ⟨areaIndex (2,7,8),true,(1627/10000)⟩, ⟨areaIndex (1,7,8),true,(37423/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[212, 219, 216, 36, 15, 0, 28],⟨areaIndex (3,5,7),true,(187851/1000000)⟩⟩, .regular ⟨.polynomial 36,[223, 10, 37, 217, 220, 213, 142],⟨areaIndex (4,7,8),true,(28171/250000)⟩⟩,
   .regular ⟨.polynomial 72,[247, 29, 35, 56, 63, 2, 198],⟨areaIndex (0,7,9),true,(171309/500000)⟩⟩, .regular ⟨.polynomial 88,[79, 210, 143],⟨areaIndex (0,4,5),false,(769319/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 5, 225],⟨areaIndex (0,3,4),true,(300763/1000000)⟩⟩, .regular ⟨.polynomial 73,[0, 208, 68],⟨areaIndex (0,3,9),false,(377943/500000)⟩⟩,
   .regular ⟨.polynomial 38,[213, 246, 5],⟨areaIndex (0,5,7),false,(299643/500000)⟩⟩, .regular ⟨.polynomial 74,[247, 19, 223],⟨areaIndex (0,3,8),true,(374913/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 27, 22],⟨areaIndex (0,4,5),true,(470953/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 21, 221],⟨areaIndex (0,5,7),true,(116249/250000)⟩⟩,
   .regular ⟨.polynomial 89,[32, 27, 25],⟨areaIndex (1,3,5),true,(707049/1000000)⟩⟩, .regular ⟨.polynomial 75,[28, 22, 223],⟨areaIndex (1,5,7),true,(435023/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(435023/1000000)⟩, ⟨areaIndex (1,3,5),true,(707049/1000000)⟩, ⟨areaIndex (0,5,7),true,(116249/250000)⟩,
   ⟨areaIndex (0,4,5),true,(470953/1000000)⟩, ⟨areaIndex (0,3,8),true,(374913/1000000)⟩, ⟨areaIndex (0,5,7),false,(299643/500000)⟩,
   ⟨areaIndex (0,3,9),false,(377943/500000)⟩, ⟨areaIndex (0,3,4),true,(300763/1000000)⟩, ⟨areaIndex (0,4,5),false,(769319/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(171309/500000)⟩, ⟨areaIndex (4,7,8),true,(28171/250000)⟩, ⟨areaIndex (3,5,7),true,(187851/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 90,[25, 42, 11],⟨areaIndex (2,3,5),true,(699699/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 23, 229],⟨areaIndex (2,3,8),true,(20871/50000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 24, 226],⟨areaIndex (2,5,7),true,(185743/500000)⟩⟩, .regular ⟨.polynomial 76,[30, 156, 225],⟨areaIndex (3,8,9),false,(514371/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[232, 146, 25],⟨areaIndex (3,8,9),true,(400767/1000000)⟩⟩, .regular ⟨.polynomial 91,[21, 159, 17],⟨areaIndex (5,7,9),false,(86831/200000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 18, 27],⟨areaIndex (4,8,9),true,(374159/1000000)⟩⟩, .regular ⟨.polynomial 46,[231, 1, 28],⟨areaIndex (5,8,9),false,(189789/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[232, 230, 29],⟨areaIndex (5,7,9),true,(168683/500000)⟩⟩, .regular ⟨.polynomial 48,[57],⟨areaIndex (3,4,9),false,(85381/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13],⟨areaIndex (0,2,5),true,(470953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[230, 22, 13, 263, 273, 12],⟨areaIndex (1,3,7),true,(54799/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(54799/500000)⟩, ⟨areaIndex (0,2,5),true,(470953/1000000)⟩, ⟨areaIndex (3,4,9),false,(85381/500000)⟩,
   ⟨areaIndex (5,7,9),true,(168683/500000)⟩, ⟨areaIndex (5,8,9),false,(189789/1000000)⟩, ⟨areaIndex (4,8,9),true,(374159/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(86831/200000)⟩, ⟨areaIndex (3,8,9),true,(400767/1000000)⟩, ⟨areaIndex (3,8,9),false,(514371/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(185743/500000)⟩, ⟨areaIndex (2,3,8),true,(20871/50000)⟩, ⟨areaIndex (2,3,5),true,(699699/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[231, 23, 14, 264, 272, 222],⟨areaIndex (1,5,7),false,(654359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[232, 24, 15, 265, 32, 12],⟨areaIndex (2,3,7),true,(40567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[233, 25, 16, 266, 29, 243],⟨areaIndex (3,7,9),true,(20047/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[234, 42, 46, 19, 4, 165],⟨areaIndex (2,5,8),false,(239201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[235, 43, 47, 20, 271, 255, 36],⟨areaIndex (2,8,9),true,(5587/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[71, 245, 41, 269, 6, 167, 1],⟨areaIndex (2,5,7),false,(510913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[72, 246, 42, 270, 50, 171, 10],⟨areaIndex (5,7,9),false,(217017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[24, 243, 43, 50, 78, 16],⟨areaIndex (2,7,8),true,(6957/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[25, 244, 44, 51, 27, 254, 253],⟨areaIndex (3,4,8),true,(125241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,7,9, true⟩,[26, 245, 45, 52, 30, 12],⟨areaIndex (7,8,9),true,(39879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[232, 33, 22, 10, 268, 261, 42],⟨areaIndex (2,7,9),true,(97869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[176, 245, 18, 50, 173, 262],⟨areaIndex (2,3,8),false,(571459/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(571459/1000000)⟩, ⟨areaIndex (2,7,9),true,(97869/1000000)⟩, ⟨areaIndex (7,8,9),true,(39879/250000)⟩,
   ⟨areaIndex (3,4,8),true,(125241/1000000)⟩, ⟨areaIndex (2,7,8),true,(6957/40000)⟩, ⟨areaIndex (5,7,9),false,(217017/500000)⟩,
   ⟨areaIndex (2,5,7),false,(510913/1000000)⟩, ⟨areaIndex (2,8,9),true,(5587/50000)⟩, ⟨areaIndex (2,5,8),false,(239201/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20047/125000)⟩, ⟨areaIndex (2,3,7),true,(40567/250000)⟩, ⟨areaIndex (1,5,7),false,(654359/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[20, 2, 9, 252, 78, 39],⟨areaIndex (0,3,7),false,(21349/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[21, 3, 10, 253, 1, 264],⟨areaIndex (2,3,7),false,(274103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,1, false⟩,[180, 17, 38, 42, 287, 286, 285],⟨areaIndex (0,1,7),true,(127609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[181, 18, 39, 43, 179, 17],⟨areaIndex (3,4,7),false,(20323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[182, 250, 21, 54, 285, 17, 283],⟨areaIndex (0,2,8),true,(169487/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[183, 251, 22, 55, 78, 49],⟨areaIndex (2,5,8),true,(117353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[11, 8, 252, 254, 249, 5, 45],⟨areaIndex (0,3,8),false,(18087/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[12, 9, 253, 255, 33, 63],⟨areaIndex (0,5,8),true,(193753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[13, 10, 254, 256, 182, 6, 271],⟨areaIndex (2,3,8),false,(557121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[14, 11, 255, 257, 15, 10],⟨areaIndex (2,7,8),false,(135499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 12, 256, 258, 45, 263],⟨areaIndex (3,5,8),true,(188953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[16, 13, 257, 259, 51, 83],⟨areaIndex (4,5,8),true,(204037/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(204037/1000000)⟩, ⟨areaIndex (3,5,8),true,(188953/1000000)⟩, ⟨areaIndex (2,7,8),false,(135499/500000)⟩,
   ⟨areaIndex (2,3,8),false,(557121/1000000)⟩, ⟨areaIndex (0,5,8),true,(193753/1000000)⟩, ⟨areaIndex (0,3,8),false,(18087/40000)⟩,
   ⟨areaIndex (2,5,8),true,(117353/1000000)⟩, ⟨areaIndex (0,2,8),true,(169487/500000)⟩, ⟨areaIndex (3,4,7),false,(20323/200000)⟩,
   ⟨areaIndex (0,1,7),true,(127609/1000000)⟩, ⟨areaIndex (2,3,7),false,(274103/1000000)⟩, ⟨areaIndex (0,3,7),false,(21349/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 52,[46, 260],⟨areaIndex (2,4,5),true,(356267/500000)⟩⟩, .regular ⟨.polynomial 53,[47, 261],⟨areaIndex (4,5,9),true,(356267/500000)⟩⟩,
   .regular ⟨.polynomial 78,[42, 6, 3],⟨areaIndex (0,3,5),true,(757619/1000000)⟩⟩, .regular ⟨.polynomial 92,[8, 291, 267],⟨areaIndex (0,7,8),false,(10647/40000)⟩⟩,
   .regular ⟨.polynomial 93,[8, 64, 264],⟨areaIndex (0,5,7),true,(237833/500000)⟩⟩, .regular ⟨.polynomial 94,[39, 11, 6],⟨areaIndex (2,3,5),true,(361863/500000)⟩⟩,
   .regular ⟨.polynomial 95,[28, 22, 270],⟨areaIndex (2,3,8),true,(429193/1000000)⟩⟩, .regular ⟨.polynomial 1,[196, 8, 265],⟨areaIndex (3,8,9),false,(15787/31250)⟩⟩,
   .regular ⟨.polynomial 96,[272, 29, 22],⟨areaIndex (3,8,9),true,(103223/250000)⟩⟩, .regular ⟨.polynomial 80,[269, 267, 23],⟨areaIndex (5,7,9),true,(86379/250000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 285, 292, 4, 258],⟨areaIndex (2,5,9),true,(70467/500000)⟩⟩, .regular ⟨.polynomial 81,[54, 275, 299, 26, 19],⟨areaIndex (0,3,8),true,(389887/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(389887/1000000)⟩, ⟨areaIndex (2,5,9),true,(70467/500000)⟩, ⟨areaIndex (5,7,9),true,(86379/250000)⟩,
   ⟨areaIndex (3,8,9),true,(103223/250000)⟩, ⟨areaIndex (3,8,9),false,(15787/31250)⟩, ⟨areaIndex (2,3,8),true,(429193/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(361863/500000)⟩, ⟨areaIndex (0,5,7),true,(237833/500000)⟩, ⟨areaIndex (0,7,8),false,(10647/40000)⟩,
   ⟨areaIndex (0,3,5),true,(757619/1000000)⟩, ⟨areaIndex (4,5,9),true,(356267/500000)⟩, ⟨areaIndex (2,4,5),true,(356267/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 61,[55, 10, 56, 38, 263],⟨areaIndex (3,4,5),true,(94227/1000000)⟩⟩, .regular ⟨.polynomial 83,[38, 278, 10, 2, 199],⟨areaIndex (0,5,9),true,(119519/250000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 272, 3, 14, 204],⟨areaIndex (2,5,8),true,(120717/1000000)⟩⟩, .regular ⟨.polynomial 97,[24, 67, 10, 294, 38],⟨areaIndex (0,4,7),true,(114967/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[304, 62, 0, 280, 24],⟨areaIndex (0,7,8),true,(4167/20000)⟩⟩, .regular ⟨.polynomial 64,[13, 25, 305, 63, 281],⟨areaIndex (0,4,7),false,(44537/250000)⟩⟩,
   .regular ⟨.polynomial 98,[25, 278, 1, 3, 20],⟨areaIndex (0,5,8),true,(209137/1000000)⟩⟩, .regular ⟨.polynomial 99,[7, 279, 0, 283, 15],⟨areaIndex (3,5,8),true,(41859/200000)⟩⟩,
   .regular ⟨.polynomial 100,[13, 278, 39, 0, 12],⟨areaIndex (2,5,8),true,(125303/1000000)⟩⟩, .regular ⟨.polynomial 21,[312, 286, 7, 296, 63],⟨areaIndex (2,5,9),true,(28841/200000)⟩⟩,
   .regular ⟨.polynomial 22,[297, 20, 0, 289, 211],⟨areaIndex (2,4,9),true,(101223/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 0, 13, 316, 9, 296, 267],⟨areaIndex (0,7,9),true,(361489/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(361489/1000000)⟩, ⟨areaIndex (2,4,9),true,(101223/1000000)⟩, ⟨areaIndex (2,5,9),true,(28841/200000)⟩,
   ⟨areaIndex (2,5,8),true,(125303/1000000)⟩, ⟨areaIndex (3,5,8),true,(41859/200000)⟩, ⟨areaIndex (0,5,8),true,(209137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(44537/250000)⟩, ⟨areaIndex (0,7,8),true,(4167/20000)⟩, ⟨areaIndex (0,4,7),true,(114967/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(120717/1000000)⟩, ⟨areaIndex (0,5,9),true,(119519/250000)⟩, ⟨areaIndex (3,4,5),true,(94227/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 101,[49, 15, 2, 12, 315, 4, 27],⟨areaIndex (0,5,9),true,(484887/1000000)⟩⟩, .regular ⟨.polynomial 102,[15, 13, 1, 5, 0, 289, 17],⟨areaIndex (0,5,7),true,(252843/500000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 41, 74, 6, 24, 290, 18],⟨areaIndex (4,5,7),true,(131223/500000)⟩⟩, .regular ⟨.polynomial 74,[315, 10, 291],⟨areaIndex (0,3,8),true,(7887/20000)⟩⟩,
   .regular ⟨.polynomial 103,[10, 2, 1],⟨areaIndex (0,4,5),true,(18437/31250)⟩⟩, .regular ⟨.polynomial 50,[0],⟨areaIndex (0,2,5),true,(18437/31250)⟩⟩,
   .regular ⟨.polynomial 51,[17],⟨areaIndex (2,3,5),false,(905773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[286, 11, 12, 3, 286],⟨areaIndex (0,5,8),false,(69123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[287, 12, 13, 4, 2, 1],⟨areaIndex (2,5,8),false,(144249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[38, 297, 16, 321, 288, 1],⟨areaIndex (0,5,7),false,(143741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[39, 298, 17, 322, 4, 3, 1],⟨areaIndex (2,5,7),false,(441513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[1, 295, 18, 16, 5, 0],⟨areaIndex (2,5,8),false,(57339/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(57339/500000)⟩, ⟨areaIndex (2,5,7),false,(441513/1000000)⟩, ⟨areaIndex (0,5,7),false,(143741/250000)⟩,
   ⟨areaIndex (2,5,8),false,(144249/1000000)⟩, ⟨areaIndex (0,5,8),false,(69123/250000)⟩, ⟨areaIndex (2,3,5),false,(905773/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18437/31250)⟩, ⟨areaIndex (0,4,5),true,(18437/31250)⟩, ⟨areaIndex (0,3,8),true,(7887/20000)⟩,
   ⟨areaIndex (4,5,7),true,(131223/500000)⟩, ⟨areaIndex (0,5,7),true,(252843/500000)⟩, ⟨areaIndex (0,5,9),true,(484887/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 15) (u := 0)
    (index := areaIndex (2,5,8)) (low := (125303/1000000))
    (high := (57339/500000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmmStage0
