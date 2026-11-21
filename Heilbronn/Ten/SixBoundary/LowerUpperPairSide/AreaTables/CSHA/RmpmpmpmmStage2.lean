module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26701/200000),(283633/1000000)), ((16711/125000),(365621/1000000)), ((515673/1000000),(818159/1000000)), ((337283/500000),(907/1000)), ((166611/1000000),(365621/1000000)), ((165501/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127777/250000),(30779/40000)), ((183043/500000),(287437/500000)), ((1943/8000),(502659/1000000)), ((248531/500000),(367147/500000)), ((88583/100000),(1)), ((2033/5000),(157/250))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(825177/2000000)⟩, ⟨areaIndex (2,8,9),false,(263477777069/500000000000)⟩, ⟨areaIndex (2,5,9),false,(202042411/250000000)⟩,
   ⟨areaIndex (2,5,7),false,(275124500101/500000000000)⟩, ⟨areaIndex (2,4,9),false,(43971121/62500000)⟩, ⟨areaIndex (2,4,5),false,(44368154231/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(605893077/2500000000)⟩, ⟨areaIndex (2,3,5),false,(952042411/1000000000)⟩, ⟨areaIndex (1,5,9),false,(29695877/31250000)⟩,
   ⟨areaIndex (1,4,9),false,(4264627541/5000000000)⟩, ⟨areaIndex (1,3,8),false,(288575657713/500000000000)⟩, ⟨areaIndex (1,3,5),false,(123445877/125000000)⟩,
   ⟨areaIndex (1,3,4),false,(422051631791/500000000000)⟩, ⟨areaIndex (1,2,4),false,(684471/1000000)⟩, ⟨areaIndex (0,8,9),false,(855137683/1600000000)⟩,
   ⟨areaIndex (0,5,9),false,(173299/200000)⟩, ⟨areaIndex (0,5,7),false,(5333969921/8000000000)⟩, ⟨areaIndex (0,4,9),false,(164198873791/200000000000)⟩,
   ⟨areaIndex (0,4,7),false,(313997843567/500000000000)⟩, ⟨areaIndex (0,3,5),false,(173299/200000)⟩, ⟨areaIndex (0,3,4),false,(776348285729/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(409540806907/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(20295770521/62500000000)⟩, ⟨areaIndex (0,1,5),false,(63361753679/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(511549065907/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(69131592059/500000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(702376580699/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(121776937127/250000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(32186389423/200000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(771587289881/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(8498/15625)⟩, ⟨areaIndex (0,3,4),true,(488450934093/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(51818090417/200000000000)⟩,
   ⟨areaIndex (0,2,5),true,(2191094577/7812500000)⟩, ⟨areaIndex (0,2,4),true,(208333748877/500000000000)⟩, ⟨areaIndex (0,1,9),true,(15477225851/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(24832190567/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(27616677023/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (825177/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (263477777069/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (202042411/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (275124500101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (43971121/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (44368154231/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (605893077/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952042411/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (29695877/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (4264627541/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (288575657713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123445877/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (422051631791/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (684471/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (855137683/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (173299/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (5333969921/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (164198873791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (313997843567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (173299/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (776348285729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (409540806907/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (20295770521/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (63361753679/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (511549065907/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (69131592059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (702376580699/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (121776937127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (32186389423/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (771587289881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (8498/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (488450934093/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (51818090417/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (2191094577/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (208333748877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (15477225851/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (24832190567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (27616677023/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 4 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 4 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 5 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 0 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 5 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 5 0 1 3 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 5 1 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 1 2 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 8 0 1 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 7 0 4 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 0 1 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 4 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 2 3 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 1 2 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,5,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,5,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 8 0 1 3 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 8 9 1 2 3 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 8 1 3 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 8 9 1 3 4 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 8 9 1 3 5 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 28],⟨areaIndex (3,7,8),false,(122127/500000)⟩⟩, .regular ⟨.polynomial 1,[71, 63, 51],⟨areaIndex (0,1,3),true,(17833/62500)⟩⟩,
   .regular ⟨.polynomial 2,[14, 52, 34],⟨areaIndex (1,4,7),false,(612841/1000000)⟩⟩, .regular ⟨.polynomial 3,[76, 48, 74, 56, 24],⟨areaIndex (1,2,5),true,(89357/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 51, 53, 52, 16],⟨areaIndex (1,5,8),true,(138203/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 40, 46, 45, 12],⟨areaIndex (2,4,9),true,(76467/200000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 56, 68, 58, 30],⟨areaIndex (3,4,7),true,(21497/100000)⟩⟩, .regular ⟨.polynomial 7,[70, 57, 69, 58, 31],⟨areaIndex (3,5,7),true,(239151/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 39, 69, 41, 28],⟨areaIndex (3,5,9),true,(98573/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 3, 55, 47, 22],⟨areaIndex (4,8,9),true,(146243/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 2, 47, 43, 17],⟨areaIndex (4,5,7),true,(48669/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 2, 46, 44, 18],⟨areaIndex (4,5,9),true,(2417/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(2417/25000)⟩, ⟨areaIndex (4,5,7),true,(48669/500000)⟩, ⟨areaIndex (4,8,9),true,(146243/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(98573/1000000)⟩, ⟨areaIndex (3,5,7),true,(239151/1000000)⟩, ⟨areaIndex (3,4,7),true,(21497/100000)⟩,
   ⟨areaIndex (2,4,9),true,(76467/200000)⟩, ⟨areaIndex (1,5,8),true,(138203/1000000)⟩, ⟨areaIndex (1,2,5),true,(89357/500000)⟩,
   ⟨areaIndex (1,4,7),false,(612841/1000000)⟩, ⟨areaIndex (0,1,3),true,(17833/62500)⟩, ⟨areaIndex (3,7,8),false,(122127/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 38, 47, 39, 15],⟨areaIndex (5,8,9),true,(66507/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 38, 43, 40, 12],⟨areaIndex (5,7,9),true,(63233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 39, 58, 41, 14],⟨areaIndex (1,7,8),true,(2351/25000)⟩⟩, .regular ⟨.polynomial 15,[80, 1, 71, 50, 30],⟨areaIndex (2,7,9),true,(1123/10000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 4, 73, 47, 33],⟨areaIndex (3,5,9),true,(111469/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 48, 63, 58, 21],⟨areaIndex (1,3,9),true,(3251/31250)⟩⟩,
   .regular ⟨.polynomial 18,[53, 43, 2, 5, 19],⟨areaIndex (5,7,9),true,(150827/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 77, 44, 79, 0, 78, 37],⟨areaIndex (5,8,9),true,(69441/500000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 75, 58, 88, 67, 85, 37],⟨areaIndex (1,2,8),true,(70847/500000)⟩⟩, .regular ⟨.polynomial 21,[69, 76, 50, 89, 68, 78, 38],⟨areaIndex (1,5,8),true,(37709/250000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 4, 47, 74, 12, 72, 32],⟨areaIndex (4,7,9),true,(38039/250000)⟩⟩, .regular ⟨.polynomial 23,[50, 5, 48, 74, 3, 73, 33],⟨areaIndex (5,7,9),true,(10217/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(10217/62500)⟩, ⟨areaIndex (4,7,9),true,(38039/250000)⟩, ⟨areaIndex (1,5,8),true,(37709/250000)⟩,
   ⟨areaIndex (1,2,8),true,(70847/500000)⟩, ⟨areaIndex (5,8,9),true,(69441/500000)⟩, ⟨areaIndex (5,7,9),true,(150827/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3251/31250)⟩, ⟨areaIndex (3,5,9),true,(111469/1000000)⟩, ⟨areaIndex (2,7,9),true,(1123/10000)⟩,
   ⟨areaIndex (1,7,8),true,(2351/25000)⟩, ⟨areaIndex (5,7,9),true,(63233/500000)⟩, ⟨areaIndex (5,8,9),true,(66507/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 96, 79, 72, 81, 71, 33],⟨areaIndex (0,5,8),true,(150797/1000000)⟩⟩, .regular ⟨.polynomial 25,[52, 71, 50, 73, 1, 72, 22],⟨areaIndex (5,8,9),true,(30909/200000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 93, 81, 65, 82, 64, 30],⟨areaIndex (0,7,8),true,(104253/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 64, 77, 93, 89, 23, 34],⟨areaIndex (0,1,7),true,(12847/100000)⟩⟩,
   .regular ⟨.polynomial 28,[78, 63, 58, 24, 10, 65, 35],⟨areaIndex (1,7,9),true,(115737/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 59, 64, 79, 82, 21, 37],⟨areaIndex (2,3,7),true,(21763/200000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 20, 87, 77, 98, 59, 38],⟨areaIndex (0,4,8),true,(97379/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 7, 86, 20, 89, 58, 47],⟨areaIndex (4,8,9),true,(161407/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[104, 6, 79, 89, 101, 20, 40],⟨areaIndex (0,4,8),true,(49919/500000)⟩⟩, .regular ⟨.polynomial 33,[93, 58, 21, 6, 91, 60, 48],⟨areaIndex (4,7,8),true,(961/10000)⟩⟩,
   .regular ⟨.polynomial 34,[76, 59, 17, 68, 75, 61, 36],⟨areaIndex (3,7,8),true,(20871/200000)⟩⟩, .regular ⟨.polynomial 35,[7, 97, 85],⟨areaIndex (0,1,3),true,(31447/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(31447/100000)⟩, ⟨areaIndex (3,7,8),true,(20871/200000)⟩, ⟨areaIndex (4,7,8),true,(961/10000)⟩,
   ⟨areaIndex (0,4,8),true,(49919/500000)⟩, ⟨areaIndex (4,8,9),true,(161407/1000000)⟩, ⟨areaIndex (0,4,8),true,(97379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21763/200000)⟩, ⟨areaIndex (1,7,9),true,(115737/1000000)⟩, ⟨areaIndex (0,1,7),true,(12847/100000)⟩,
   ⟨areaIndex (0,7,8),true,(104253/1000000)⟩, ⟨areaIndex (5,8,9),true,(30909/200000)⟩, ⟨areaIndex (0,5,8),true,(150797/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[9, 92, 61],⟨areaIndex (0,8,9),true,(290253/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 84, 75],⟨areaIndex (1,2,4),true,(163847/500000)⟩⟩,
   .regular ⟨.polynomial 38,[85, 23, 4],⟨areaIndex (1,4,7),true,(14157/50000)⟩⟩, .regular ⟨.polynomial 39,[17, 24, 66],⟨areaIndex (1,5,7),true,(84469/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 11, 65],⟨areaIndex (1,8,9),true,(302777/1000000)⟩⟩, .support 41 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [102, 65] ⟨areaIndex (1,3,9),true,(69743/500000)⟩,
   .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 47] ⟨areaIndex (1,2,5),true,(185571/1000000)⟩, .regular ⟨.polynomial 43,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[68, 94, 106, 16, 67, 63],⟨areaIndex (0,5,7),false,(609033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[69, 95, 107, 17, 117, 57],⟨areaIndex (1,4,7),false,(512083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[70, 96, 108, 18, 117, 57],⟨areaIndex (1,5,7),false,(611579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[71, 97, 109, 19, 113, 4, 3],⟨areaIndex (2,5,7),false,(492489/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(492489/1000000)⟩, ⟨areaIndex (1,5,7),false,(611579/1000000)⟩, ⟨areaIndex (1,4,7),false,(512083/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(609033/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(185571/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(69743/500000)⟩, ⟨areaIndex (1,8,9),true,(302777/1000000)⟩, ⟨areaIndex (1,5,7),true,(84469/250000)⟩,
   ⟨areaIndex (1,4,7),true,(14157/50000)⟩, ⟨areaIndex (1,2,4),true,(163847/500000)⟩, ⟨areaIndex (0,8,9),true,(290253/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[65, 16, 11, 15, 121, 10, 101],⟨areaIndex (1,2,8),true,(175973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[4, 76, 22, 24, 72, 71],⟨areaIndex (0,1,8),false,(27379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 77, 23, 25, 108, 38, 27],⟨areaIndex (4,8,9),true,(201627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[65, 76, 107, 24, 1, 72],⟨areaIndex (0,1,7),false,(314657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[66, 77, 108, 25, 110, 1],⟨areaIndex (4,7,9),true,(31169/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[65, 46, 14, 103, 11, 99],⟨areaIndex (1,7,9),true,(493/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[65, 46, 14, 104, 107, 95, 89],⟨areaIndex (2,7,9),true,(37399/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[64, 4, 14, 102, 126, 115, 112],⟨areaIndex (0,5,8),true,(15853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[65, 5, 15, 103, 65],⟨areaIndex (1,8,9),false,(558299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[10, 84, 42, 35, 80, 5],⟨areaIndex (0,1,8),false,(268103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[11, 85, 43, 36, 110, 91, 51],⟨areaIndex (3,4,8),true,(214473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[12, 86, 44, 37, 105, 47, 6],⟨areaIndex (4,8,9),true,(202103/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(202103/1000000)⟩, ⟨areaIndex (3,4,8),true,(214473/1000000)⟩, ⟨areaIndex (0,1,8),false,(268103/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(558299/1000000)⟩, ⟨areaIndex (0,5,8),true,(15853/100000)⟩, ⟨areaIndex (2,7,9),true,(37399/250000)⟩,
   ⟨areaIndex (1,7,9),true,(493/4000)⟩, ⟨areaIndex (4,7,9),true,(31169/200000)⟩, ⟨areaIndex (0,1,7),false,(314657/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(201627/1000000)⟩, ⟨areaIndex (0,1,8),false,(27379/100000)⟩, ⟨areaIndex (1,2,8),true,(175973/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[3, 85, 6, 45, 2, 81],⟨areaIndex (0,1,7),false,(310097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 53, 98, 31, 134, 25, 132],⟨areaIndex (0,1,7),true,(1289/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 89, 96, 98, 97, 38],⟨areaIndex (5,8,9),true,(80961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[65, 39, 8, 100, 65],⟨areaIndex (5,7,9),false,(189787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[65, 89, 9, 98, 99, 1],⟨areaIndex (5,7,9),true,(2632/15625)⟩⟩, .regular ⟨.polynomial 44,[31, 90],⟨areaIndex (0,4,9),true,(13919/20000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 32],⟨areaIndex (1,3,4),true,(141461/200000)⟩⟩, .regular ⟨.polynomial 45,[33, 92],⟨areaIndex (1,4,9),true,(13919/20000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 95],⟨areaIndex (2,3,5),true,(140841/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 131, 119],⟨areaIndex (0,1,3),true,(2777/8000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 43, 97],⟨areaIndex (0,5,7),true,(355783/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 118, 109],⟨areaIndex (1,2,4),true,(361973/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(361973/1000000)⟩, ⟨areaIndex (0,5,7),true,(355783/1000000)⟩, ⟨areaIndex (0,1,3),true,(2777/8000)⟩,
   ⟨areaIndex (2,3,5),true,(140841/200000)⟩, ⟨areaIndex (1,4,9),true,(13919/20000)⟩, ⟨areaIndex (1,3,4),true,(141461/200000)⟩,
   ⟨areaIndex (0,4,9),true,(13919/20000)⟩, ⟨areaIndex (5,7,9),true,(2632/15625)⟩, ⟨areaIndex (5,7,9),false,(189787/500000)⟩,
   ⟨areaIndex (5,8,9),true,(80961/500000)⟩, ⟨areaIndex (0,1,7),true,(1289/8000)⟩, ⟨areaIndex (0,1,7),false,(310097/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[84, 119, 13],⟨areaIndex (1,3,8),false,(536631/1000000)⟩⟩, .regular ⟨.polynomial 50,[75, 18, 8],⟨areaIndex (2,5,7),false,(245063/500000)⟩⟩,
   .regular ⟨.polynomial 51,[124, 6, 32, 35, 86],⟨areaIndex (1,7,9),true,(24693/200000)⟩⟩, .regular ⟨.polynomial 52,[147, 15, 9, 122, 84],⟨areaIndex (0,4,8),true,(108603/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[116, 59, 111, 109, 32],⟨areaIndex (4,5,9),true,(13181/125000)⟩⟩, .regular ⟨.polynomial 12,[113, 12, 112, 104, 3],⟨areaIndex (5,8,9),true,(163647/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 103, 134, 105, 14],⟨areaIndex (0,7,8),true,(109957/1000000)⟩⟩, .regular ⟨.polynomial 54,[39, 104, 4, 106, 15],⟨areaIndex (1,7,8),true,(113033/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[117, 105, 25, 107, 16],⟨areaIndex (2,7,8),true,(10501/100000)⟩⟩, .regular ⟨.polynomial 16,[142, 4, 138, 112, 98],⟨areaIndex (3,5,9),true,(114449/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 155, 117, 12, 88, 105, 38],⟨areaIndex (0,1,9),true,(192687/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 46, 121, 0, 130, 148, 100],⟨areaIndex (1,2,8),true,(179147/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(179147/1000000)⟩, ⟨areaIndex (0,1,9),true,(192687/1000000)⟩, ⟨areaIndex (3,5,9),true,(114449/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(10501/100000)⟩, ⟨areaIndex (1,7,8),true,(113033/1000000)⟩, ⟨areaIndex (0,7,8),true,(109957/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(163647/1000000)⟩, ⟨areaIndex (4,5,9),true,(13181/125000)⟩, ⟨areaIndex (0,4,8),true,(108603/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24693/200000)⟩, ⟨areaIndex (2,5,7),false,(245063/500000)⟩, ⟨areaIndex (1,3,8),false,(536631/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[132, 47, 113, 1, 131, 141, 101],⟨areaIndex (1,5,8),true,(157337/1000000)⟩⟩, .regular ⟨.polynomial 22,[51, 43, 110, 18, 25, 135, 12],⟨areaIndex (4,7,9),true,(91291/500000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 44, 111, 137, 8, 136, 13],⟨areaIndex (5,7,9),true,(46563/250000)⟩⟩, .regular ⟨.polynomial 57,[79, 134, 114, 20, 52, 135, 41],⟨areaIndex (3,5,8),true,(102341/500000)⟩⟩,
   .regular ⟨.polynomial 25,[115, 20, 113, 136, 1, 135, 42],⟨areaIndex (5,8,9),true,(47361/250000)⟩⟩, .regular ⟨.polynomial 28,[139, 124, 119, 46, 47, 126, 45],⟨areaIndex (1,7,9),true,(66547/500000)⟩⟩,
   .regular ⟨.polynomial 29,[47, 120, 125, 140, 143, 82, 98],⟨areaIndex (2,3,7),true,(54743/500000)⟩⟩, .regular ⟨.polynomial 33,[151, 116, 14, 12, 25, 118, 106],⟨areaIndex (4,7,8),true,(49029/500000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 117, 10, 11, 133, 119, 94],⟨areaIndex (3,7,8),true,(106609/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 14, 1],⟨areaIndex (0,4,7),true,(158309/500000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 15, 121],⟨areaIndex (0,5,7),true,(361487/1000000)⟩⟩, .regular ⟨.polynomial 60,[110, 151, 8],⟨areaIndex (0,5,7),false,(587243/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(587243/1000000)⟩, ⟨areaIndex (0,5,7),true,(361487/1000000)⟩, ⟨areaIndex (0,4,7),true,(158309/500000)⟩,
   ⟨areaIndex (3,7,8),true,(106609/1000000)⟩, ⟨areaIndex (4,7,8),true,(49029/500000)⟩, ⟨areaIndex (2,3,7),true,(54743/500000)⟩,
   ⟨areaIndex (1,7,9),true,(66547/500000)⟩, ⟨areaIndex (5,8,9),true,(47361/250000)⟩, ⟨areaIndex (3,5,8),true,(102341/500000)⟩,
   ⟨areaIndex (5,7,9),true,(46563/250000)⟩, ⟨areaIndex (4,7,9),true,(91291/500000)⟩, ⟨areaIndex (1,5,8),true,(157337/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[17, 152, 121],⟨areaIndex (0,8,9),true,(295957/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 144, 135],⟨areaIndex (1,2,4),true,(365147/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 18, 125],⟨areaIndex (1,5,7),true,(36337/100000)⟩⟩, .regular ⟨.polynomial 40,[19, 9, 124],⟨areaIndex (1,8,9),true,(339127/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[136, 19, 127],⟨areaIndex (2,5,7),true,(29101/100000)⟩⟩, .regular ⟨.polynomial 62,[0, 103, 46],⟨areaIndex (5,7,9),false,(91891/250000)⟩⟩,
   .regular ⟨.polynomial 63,[21, 47, 127],⟨areaIndex (2,8,9),true,(173803/500000)⟩⟩, .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 108] ⟨areaIndex (1,2,5),true,(10339/50000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 18, 160, 10, 177, 6, 157],⟨areaIndex (1,2,7),true,(30957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[122, 45, 8, 29, 178, 7, 158],⟨areaIndex (1,2,8),true,(38221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[10, 133, 27, 50, 129, 45],⟨areaIndex (0,1,8),false,(10593/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[11, 134, 28, 51, 168, 25, 137],⟨areaIndex (3,8,9),true,(15809/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15809/125000)⟩, ⟨areaIndex (0,1,8),false,(10593/40000)⟩, ⟨areaIndex (1,2,8),true,(38221/200000)⟩,
   ⟨areaIndex (1,2,7),true,(30957/250000)⟩, ⟨areaIndex (1,2,5),true,(10339/50000)⟩, ⟨areaIndex (2,8,9),true,(173803/500000)⟩,
   ⟨areaIndex (5,7,9),false,(91891/250000)⟩, ⟨areaIndex (2,5,7),true,(29101/100000)⟩, ⟨areaIndex (1,8,9),true,(339127/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(36337/100000)⟩, ⟨areaIndex (1,2,4),true,(365147/1000000)⟩, ⟨areaIndex (0,8,9),true,(295957/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 135, 29, 52, 42, 31, 22],⟨areaIndex (4,8,9),true,(109893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[118, 0, 9, 156, 121, 67],⟨areaIndex (1,3,8),false,(32459/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[119, 1, 10, 157, 119],⟨areaIndex (1,8,9),false,(27007/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[0, 136, 21, 31, 4, 132],⟨areaIndex (0,1,7),false,(303369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[1, 137, 22, 32, 163, 24, 30],⟨areaIndex (3,5,7),true,(249827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[69, 0, 12, 22, 186, 43, 184],⟨areaIndex (0,1,7),true,(34907/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 139],⟨areaIndex (0,4,9),true,(174477/250000)⟩⟩, .regular ⟨.polynomial 0,[22, 23],⟨areaIndex (1,3,4),true,(711517/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 141],⟨areaIndex (1,4,9),true,(174477/250000)⟩⟩, .regular ⟨.polynomial 46,[24, 144],⟨areaIndex (2,3,5),true,(706459/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 180, 168],⟨areaIndex (0,1,3),true,(72107/200000)⟩⟩, .regular ⟨.polynomial 48,[13, 166, 157],⟨areaIndex (1,2,4),true,(75421/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(75421/200000)⟩, ⟨areaIndex (0,1,3),true,(72107/200000)⟩, ⟨areaIndex (2,3,5),true,(706459/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(174477/250000)⟩, ⟨areaIndex (1,3,4),true,(711517/1000000)⟩, ⟨areaIndex (0,4,9),true,(174477/250000)⟩,
   ⟨areaIndex (0,1,7),true,(34907/200000)⟩, ⟨areaIndex (3,5,7),true,(249827/1000000)⟩, ⟨areaIndex (0,1,7),false,(303369/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(27007/50000)⟩, ⟨areaIndex (1,3,8),false,(32459/62500)⟩, ⟨areaIndex (4,8,9),true,(109893/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 64,[0, 78, 173, 4, 129],⟨areaIndex (1,2,3),true,(34813/250000)⟩⟩, .regular ⟨.polynomial 52,[193, 12, 6, 168, 130],⟨areaIndex (0,4,8),true,(111679/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[162, 40, 157, 155, 78],⟨areaIndex (4,5,9),true,(21273/200000)⟩⟩, .regular ⟨.polynomial 53,[28, 148, 179, 150, 21],⟨areaIndex (0,7,8),true,(114993/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 149, 34, 151, 22],⟨areaIndex (1,7,8),true,(125613/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 150, 70, 152, 23],⟨areaIndex (2,7,8),true,(2787/25000)⟩⟩,
   .regular ⟨.polynomial 16,[187, 3, 183, 157, 143],⟨areaIndex (3,5,9),true,(2869/25000)⟩⟩, .regular ⟨.polynomial 56,[0, 200, 162, 8, 133, 150, 83],⟨areaIndex (0,1,9),true,(10149/50000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 31, 157, 0, 175, 185, 145],⟨areaIndex (1,5,8),true,(159621/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 87, 154, 13, 20, 179, 19],⟨areaIndex (4,7,9),true,(96553/500000)⟩⟩,
   .regular ⟨.polynomial 23,[157, 88, 155, 181, 41, 180, 20],⟨areaIndex (5,7,9),true,(197071/1000000)⟩⟩, .regular ⟨.polynomial 24,[42, 203, 34, 179, 188, 178, 140],⟨areaIndex (0,5,8),true,(81091/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(81091/500000)⟩, ⟨areaIndex (5,7,9),true,(197071/1000000)⟩, ⟨areaIndex (4,7,9),true,(96553/500000)⟩,
   ⟨areaIndex (1,5,8),true,(159621/1000000)⟩, ⟨areaIndex (0,1,9),true,(10149/50000)⟩, ⟨areaIndex (3,5,9),true,(2869/25000)⟩,
   ⟨areaIndex (2,7,8),true,(2787/25000)⟩, ⟨areaIndex (1,7,8),true,(125613/1000000)⟩, ⟨areaIndex (0,7,8),true,(114993/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(21273/200000)⟩, ⟨areaIndex (0,4,8),true,(111679/1000000)⟩, ⟨areaIndex (1,2,3),true,(34813/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[159, 15, 157, 180, 1, 179, 86],⟨areaIndex (5,8,9),true,(38353/200000)⟩⟩, .regular ⟨.polynomial 28,[183, 168, 163, 29, 91, 32, 89],⟨areaIndex (1,7,9),true,(34279/250000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 161, 184, 2, 196, 5, 22],⟨areaIndex (3,5,8),true,(8367/40000)⟩⟩, .regular ⟨.polynomial 33,[195, 160, 12, 11, 20, 162, 150],⟨areaIndex (4,7,8),true,(99003/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 161, 9, 10, 177, 163, 138],⟨areaIndex (3,7,8),true,(107827/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 162, 187, 34, 32, 29, 26],⟨areaIndex (2,3,7),true,(112819/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 14, 2],⟨areaIndex (0,4,7),true,(13027/40000)⟩⟩, .regular ⟨.polynomial 67,[156, 195, 9],⟨areaIndex (0,4,7),false,(534889/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 16, 167],⟨areaIndex (0,5,7),true,(14807/40000)⟩⟩, .regular ⟨.polynomial 60,[156, 197, 10],⟨areaIndex (0,5,7),false,(72053/125000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 198, 167],⟨areaIndex (0,8,9),true,(300993/1000000)⟩⟩, .regular ⟨.polynomial 38,[190, 18, 7],⟨areaIndex (1,4,7),true,(19851/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(19851/62500)⟩, ⟨areaIndex (0,8,9),true,(300993/1000000)⟩, ⟨areaIndex (0,5,7),false,(72053/125000)⟩,
   ⟨areaIndex (0,5,7),true,(14807/40000)⟩, ⟨areaIndex (0,4,7),false,(534889/1000000)⟩, ⟨areaIndex (0,4,7),true,(13027/40000)⟩,
   ⟨areaIndex (2,3,7),true,(112819/1000000)⟩, ⟨areaIndex (3,7,8),true,(107827/1000000)⟩, ⟨areaIndex (4,7,8),true,(99003/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(8367/40000)⟩, ⟨areaIndex (1,7,9),true,(34279/250000)⟩, ⟨areaIndex (5,8,9),true,(38353/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[15, 19, 171],⟨areaIndex (1,5,7),true,(189117/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 11, 170],⟨areaIndex (1,8,9),true,(355729/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[182, 20, 173],⟨areaIndex (2,5,7),true,(7437/25000)⟩⟩, .regular ⟨.polynomial 62,[0, 149, 92],⟨areaIndex (5,7,9),false,(180547/500000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 93, 173],⟨areaIndex (2,8,9),true,(88519/250000)⟩⟩, .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [29, 154] ⟨areaIndex (1,2,5),true,(13347/62500)⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 14, 26, 28, 211, 181, 180],⟨areaIndex (3,8,9),true,(63713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[168, 21, 207, 12, 224, 31, 204],⟨areaIndex (1,2,7),true,(62591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[169, 43, 9, 30, 225, 32, 205],⟨areaIndex (1,2,8),true,(98579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 180, 29, 21, 38, 30, 23],⟨areaIndex (4,8,9),true,(226209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[163, 0, 8, 201, 166, 112],⟨areaIndex (1,3,8),false,(512987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[164, 1, 9, 202, 164],⟨areaIndex (1,8,9),false,(533717/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(533717/1000000)⟩, ⟨areaIndex (1,3,8),false,(512987/1000000)⟩, ⟨areaIndex (4,8,9),true,(226209/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(98579/500000)⟩, ⟨areaIndex (1,2,7),true,(62591/500000)⟩, ⟨areaIndex (3,8,9),true,(63713/500000)⟩,
   ⟨areaIndex (1,2,5),true,(13347/62500)⟩, ⟨areaIndex (2,8,9),true,(88519/250000)⟩, ⟨areaIndex (5,7,9),false,(180547/500000)⟩,
   ⟨areaIndex (2,5,7),true,(7437/25000)⟩, ⟨areaIndex (1,8,9),true,(355729/1000000)⟩, ⟨areaIndex (1,5,7),true,(189117/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 181, 22, 31, 207, 21, 29],⟨areaIndex (3,5,7),true,(253467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[113, 0, 10, 19, 230, 38, 228],⟨areaIndex (0,1,7),true,(90373/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 183],⟨areaIndex (0,4,9),true,(698853/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 23],⟨areaIndex (1,3,4),true,(8921/12500)⟩⟩,
   .regular ⟨.polynomial 45,[24, 185],⟨areaIndex (1,4,9),true,(698853/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 223, 211],⟨areaIndex (0,1,3),true,(183373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 209, 200],⟨areaIndex (1,2,4),true,(191579/500000)⟩⟩, .regular ⟨.polynomial 64,[0, 121, 216, 3, 172],⟨areaIndex (1,2,3),true,(70239/500000)⟩⟩,
   .regular ⟨.polynomial 52,[236, 10, 5, 211, 173],⟨areaIndex (0,4,8),true,(56411/500000)⟩⟩, .regular ⟨.polynomial 11,[205, 38, 200, 198, 121],⟨areaIndex (4,5,9),true,(5323/50000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 191, 222, 193, 18],⟨areaIndex (0,7,8),true,(119291/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 192, 33, 194, 19],⟨areaIndex (1,7,8),true,(16591/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(16591/125000)⟩, ⟨areaIndex (0,7,8),true,(119291/1000000)⟩, ⟨areaIndex (4,5,9),true,(5323/50000)⟩,
   ⟨areaIndex (0,4,8),true,(56411/500000)⟩, ⟨areaIndex (1,2,3),true,(70239/500000)⟩, ⟨areaIndex (1,2,4),true,(191579/500000)⟩,
   ⟨areaIndex (0,1,3),true,(183373/500000)⟩, ⟨areaIndex (1,4,9),true,(698853/1000000)⟩, ⟨areaIndex (1,3,4),true,(8921/12500)⟩,
   ⟨areaIndex (0,4,9),true,(698853/1000000)⟩, ⟨areaIndex (0,1,7),true,(90373/500000)⟩, ⟨areaIndex (3,5,7),true,(253467/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[21, 193, 113, 195, 20],⟨areaIndex (2,7,8),true,(14393/125000)⟩⟩, .regular ⟨.polynomial 16,[230, 3, 226, 200, 186],⟨areaIndex (3,5,9),true,(14349/125000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 243, 205, 8, 176, 193, 126],⟨areaIndex (0,1,9),true,(41547/200000)⟩⟩, .regular ⟨.polynomial 21,[219, 28, 200, 0, 218, 228, 188],⟨areaIndex (1,5,8),true,(80573/500000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 130, 197, 12, 18, 222, 17],⟨areaIndex (4,7,9),true,(197313/1000000)⟩⟩, .regular ⟨.polynomial 23,[200, 131, 198, 224, 40, 223, 18],⟨areaIndex (5,7,9),true,(99967/500000)⟩⟩,
   .regular ⟨.polynomial 24,[41, 246, 31, 222, 231, 221, 183],⟨areaIndex (0,5,8),true,(40877/250000)⟩⟩, .regular ⟨.polynomial 25,[202, 14, 200, 223, 1, 222, 129],⟨areaIndex (5,8,9),true,(24057/125000)⟩⟩,
   .regular ⟨.polynomial 28,[226, 211, 206, 26, 134, 29, 132],⟨areaIndex (1,7,9),true,(27761/200000)⟩⟩, .regular ⟨.polynomial 33,[237, 202, 11, 10, 18, 204, 192],⟨areaIndex (4,7,8),true,(19929/200000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 203, 209, 10, 136, 0, 187],⟨areaIndex (3,7,8),true,(21717/200000)⟩⟩, .regular ⟨.polynomial 66,[15, 204, 229, 30, 27, 28, 23],⟨areaIndex (2,3,7),true,(116063/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(116063/1000000)⟩, ⟨areaIndex (3,7,8),true,(21717/200000)⟩, ⟨areaIndex (4,7,8),true,(19929/200000)⟩,
   ⟨areaIndex (1,7,9),true,(27761/200000)⟩, ⟨areaIndex (5,8,9),true,(24057/125000)⟩, ⟨areaIndex (0,5,8),true,(40877/250000)⟩,
   ⟨areaIndex (5,7,9),true,(99967/500000)⟩, ⟨areaIndex (4,7,9),true,(197313/1000000)⟩, ⟨areaIndex (1,5,8),true,(80573/500000)⟩,
   ⟨areaIndex (0,1,9),true,(41547/200000)⟩, ⟨areaIndex (3,5,9),true,(14349/125000)⟩, ⟨areaIndex (2,7,8),true,(14393/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 69,[20, 205, 36, 29, 230, 26, 24],⟨areaIndex (3,4,7),true,(119803/500000)⟩⟩, .regular ⟨.polynomial 70,[232, 206, 36, 30, 231, 5, 25],⟨areaIndex (3,5,7),true,(16143/62500)⟩⟩,
   .regular ⟨.polynomial 58,[17, 15, 4],⟨areaIndex (0,4,7),true,(165879/500000)⟩⟩, .regular ⟨.polynomial 67,[200, 239, 10],⟨areaIndex (0,4,7),false,(265341/500000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 17, 211],⟨areaIndex (0,5,7),true,(375799/1000000)⟩⟩, .regular ⟨.polynomial 60,[200, 241, 11],⟨areaIndex (0,5,7),false,(573561/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 242, 211],⟨areaIndex (0,8,9),true,(305291/1000000)⟩⟩, .regular ⟨.polynomial 71,[199, 237, 6],⟨areaIndex (1,4,7),false,(255749/500000)⟩⟩,
   .regular ⟨.polynomial 38,[235, 20, 10],⟨areaIndex (1,4,7),true,(325373/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 21, 216],⟨areaIndex (1,5,7),true,(193437/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 13, 215],⟨areaIndex (1,8,9),true,(364533/1000000)⟩⟩, .regular ⟨.polynomial 61,[227, 22, 218],⟨areaIndex (2,5,7),true,(37643/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(37643/125000)⟩, ⟨areaIndex (1,8,9),true,(364533/1000000)⟩, ⟨areaIndex (1,5,7),true,(193437/500000)⟩,
   ⟨areaIndex (1,4,7),true,(325373/1000000)⟩, ⟨areaIndex (1,4,7),false,(255749/500000)⟩, ⟨areaIndex (0,8,9),true,(305291/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(573561/1000000)⟩, ⟨areaIndex (0,5,7),true,(375799/1000000)⟩, ⟨areaIndex (0,4,7),false,(265341/500000)⟩,
   ⟨areaIndex (0,4,7),true,(165879/500000)⟩, ⟨areaIndex (3,5,7),true,(16143/62500)⟩, ⟨areaIndex (3,4,7),true,(119803/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 62,[0, 194, 137],⟨areaIndex (5,7,9),false,(35743/100000)⟩⟩, .regular ⟨.polynomial 63,[24, 138, 218],⟨areaIndex (2,8,9),true,(17887/50000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [31, 199] ⟨areaIndex (1,2,5),true,(216979/1000000)⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 17, 28, 30, 256, 226, 225],⟨areaIndex (3,8,9),true,(31981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[213, 23, 252, 13, 269, 33, 249],⟨areaIndex (1,2,7),true,(31467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[214, 43, 10, 32, 270, 34, 250],⟨areaIndex (1,2,8),true,(3139/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 225, 31, 23, 39, 32, 25],⟨areaIndex (4,8,9),true,(228413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[208, 0, 8, 246, 211, 157],⟨areaIndex (1,3,8),false,(255403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[209, 1, 9, 247, 209],⟨areaIndex (1,8,9),false,(531513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 19, 9, 21, 274, 39, 272],⟨areaIndex (0,1,7),true,(183889/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 227],⟨areaIndex (0,4,9),true,(139899/200000)⟩⟩, .regular ⟨.polynomial 0,[24, 25],⟨areaIndex (1,3,4),true,(17877/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(17877/25000)⟩, ⟨areaIndex (0,4,9),true,(139899/200000)⟩, ⟨areaIndex (0,1,7),true,(183889/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(531513/1000000)⟩, ⟨areaIndex (1,3,8),false,(255403/500000)⟩, ⟨areaIndex (4,8,9),true,(228413/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3139/15625)⟩, ⟨areaIndex (1,2,7),true,(31467/250000)⟩, ⟨areaIndex (3,8,9),true,(31981/250000)⟩,
   ⟨areaIndex (1,2,5),true,(216979/1000000)⟩, ⟨areaIndex (2,8,9),true,(17887/50000)⟩, ⟨areaIndex (5,7,9),false,(35743/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[26, 229],⟨areaIndex (1,4,9),true,(139899/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 267, 255],⟨areaIndex (0,1,3),true,(369889/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 253, 244],⟨areaIndex (1,2,4),true,(24181/62500)⟩⟩, .regular ⟨.polynomial 64,[0, 165, 260, 3, 216],⟨areaIndex (1,2,3),true,(70621/500000)⟩⟩,
   .regular ⟨.polynomial 52,[280, 9, 5, 255, 217],⟨areaIndex (0,4,8),true,(113249/1000000)⟩⟩, .regular ⟨.polynomial 11,[249, 39, 244, 242, 165],⟨areaIndex (4,5,9),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 235, 266, 237, 17],⟨areaIndex (0,7,8),true,(121977/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 236, 34, 238, 18],⟨areaIndex (1,7,8),true,(17097/125000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 237, 157, 239, 19],⟨areaIndex (2,7,8),true,(58639/500000)⟩⟩, .regular ⟨.polynomial 16,[274, 3, 270, 244, 230],⟨areaIndex (3,5,9),true,(28699/250000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 287, 249, 8, 220, 237, 170],⟨areaIndex (0,1,9),true,(210141/1000000)⟩⟩, .regular ⟨.polynomial 21,[263, 28, 244, 0, 262, 272, 232],⟨areaIndex (1,5,8),true,(162261/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162261/1000000)⟩, ⟨areaIndex (0,1,9),true,(210141/1000000)⟩, ⟨areaIndex (3,5,9),true,(28699/250000)⟩,
   ⟨areaIndex (2,7,8),true,(58639/500000)⟩, ⟨areaIndex (1,7,8),true,(17097/125000)⟩, ⟨areaIndex (0,7,8),true,(121977/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(10647/100000)⟩, ⟨areaIndex (0,4,8),true,(113249/1000000)⟩, ⟨areaIndex (1,2,3),true,(70621/500000)⟩,
   ⟨areaIndex (1,2,4),true,(24181/62500)⟩, ⟨areaIndex (0,1,3),true,(369889/1000000)⟩, ⟨areaIndex (1,4,9),true,(139899/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[38, 174, 241, 12, 17, 266, 16],⟨areaIndex (4,7,9),true,(198987/1000000)⟩⟩, .regular ⟨.polynomial 23,[244, 175, 242, 268, 41, 267, 17],⟨areaIndex (5,7,9),true,(100457/500000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 290, 31, 266, 275, 265, 227],⟨areaIndex (0,5,8),true,(164431/1000000)⟩⟩, .regular ⟨.polynomial 25,[246, 14, 244, 267, 1, 266, 31],⟨areaIndex (5,8,9),true,(192971/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[270, 255, 250, 25, 178, 28, 176],⟨areaIndex (1,7,9),true,(3493/25000)⟩⟩, .regular ⟨.polynomial 33,[281, 246, 11, 10, 18, 248, 236],⟨areaIndex (4,7,8),true,(20009/200000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 247, 253, 10, 180, 0, 231],⟨areaIndex (3,7,8),true,(27311/250000)⟩⟩, .regular ⟨.polynomial 66,[15, 248, 273, 29, 26, 27, 22],⟨areaIndex (2,3,7),true,(117601/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 249, 35, 28, 274, 25, 23],⟨areaIndex (3,4,7),true,(48679/200000)⟩⟩, .regular ⟨.polynomial 70,[276, 250, 35, 29, 275, 5, 24],⟨areaIndex (3,5,7),true,(261883/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 15, 4],⟨areaIndex (0,4,7),true,(335271/1000000)⟩⟩, .regular ⟨.polynomial 67,[244, 283, 10],⟨areaIndex (0,4,7),false,(33063/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(33063/62500)⟩, ⟨areaIndex (0,4,7),true,(335271/1000000)⟩, ⟨areaIndex (3,5,7),true,(261883/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(48679/200000)⟩, ⟨areaIndex (2,3,7),true,(117601/1000000)⟩, ⟨areaIndex (3,7,8),true,(27311/250000)⟩,
   ⟨areaIndex (4,7,8),true,(20009/200000)⟩, ⟨areaIndex (1,7,9),true,(3493/25000)⟩, ⟨areaIndex (5,8,9),true,(192971/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(164431/1000000)⟩, ⟨areaIndex (5,7,9),true,(100457/500000)⟩, ⟨areaIndex (4,7,9),true,(198987/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[9, 17, 255],⟨areaIndex (0,5,7),true,(23713/62500)⟩⟩, .regular ⟨.polynomial 60,[244, 285, 11],⟨areaIndex (0,5,7),false,(572581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 286, 255],⟨areaIndex (0,8,9),true,(307977/1000000)⟩⟩, .regular ⟨.polynomial 71,[243, 281, 6],⟨areaIndex (1,4,7),false,(507709/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[279, 20, 10],⟨areaIndex (1,4,7),true,(329821/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 21, 260],⟨areaIndex (1,5,7),true,(392037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 13, 259],⟨areaIndex (1,8,9),true,(46187/125000)⟩⟩, .regular ⟨.polynomial 61,[271, 22, 262],⟨areaIndex (2,5,7),true,(151639/500000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 238, 181],⟨areaIndex (5,7,9),false,(11103/31250)⟩⟩, .regular ⟨.polynomial 63,[24, 182, 262],⟨areaIndex (2,8,9),true,(179937/500000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [31, 243] ⟨areaIndex (1,2,5),true,(27387/125000)⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 17, 28, 30, 300, 270, 269],⟨areaIndex (3,8,9),true,(5127/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5127/40000)⟩, ⟨areaIndex (1,2,5),true,(27387/125000)⟩, ⟨areaIndex (2,8,9),true,(179937/500000)⟩,
   ⟨areaIndex (5,7,9),false,(11103/31250)⟩, ⟨areaIndex (2,5,7),true,(151639/500000)⟩, ⟨areaIndex (1,8,9),true,(46187/125000)⟩,
   ⟨areaIndex (1,5,7),true,(392037/1000000)⟩, ⟨areaIndex (1,4,7),true,(329821/1000000)⟩, ⟨areaIndex (1,4,7),false,(507709/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(307977/1000000)⟩, ⟨areaIndex (0,5,7),false,(572581/1000000)⟩, ⟨areaIndex (0,5,7),true,(23713/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[257, 23, 296, 13, 313, 33, 293],⟨areaIndex (1,2,7),true,(126291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[258, 42, 10, 32, 314, 34, 294],⟨areaIndex (1,2,8),true,(12703/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 269, 31, 23, 39, 32, 25],⟨areaIndex (4,8,9),true,(229359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[252, 0, 8, 290, 255, 201],⟨areaIndex (1,3,8),false,(50987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[253, 1, 9, 291, 253],⟨areaIndex (1,8,9),false,(530567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[201, 19, 9, 21, 318, 39, 316],⟨areaIndex (0,1,7),true,(11599/62500)⟩⟩,
   .regular ⟨.polynomial 44,[24, 271],⟨areaIndex (0,4,9),true,(139979/200000)⟩⟩, .regular ⟨.polynomial 0,[24, 25],⟨areaIndex (1,3,4),true,(716139/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 273],⟨areaIndex (1,4,9),true,(139979/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 311, 299],⟨areaIndex (0,1,3),true,(5806/15625)⟩⟩,
   .regular ⟨.polynomial 48,[8, 297, 288],⟨areaIndex (1,2,4),true,(6082/15625)⟩⟩, .regular ⟨.polynomial 64,[0, 209, 304, 3, 260],⟨areaIndex (1,2,3),true,(70871/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(70871/500000)⟩, ⟨areaIndex (1,2,4),true,(6082/15625)⟩, ⟨areaIndex (0,1,3),true,(5806/15625)⟩,
   ⟨areaIndex (1,4,9),true,(139979/200000)⟩, ⟨areaIndex (1,3,4),true,(716139/1000000)⟩, ⟨areaIndex (0,4,9),true,(139979/200000)⟩,
   ⟨areaIndex (0,1,7),true,(11599/62500)⟩, ⟨areaIndex (1,8,9),false,(530567/1000000)⟩, ⟨areaIndex (1,3,8),false,(50987/100000)⟩,
   ⟨areaIndex (4,8,9),true,(229359/1000000)⟩, ⟨areaIndex (1,2,8),true,(12703/62500)⟩, ⟨areaIndex (1,2,7),true,(126291/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[324, 9, 5, 299, 261],⟨areaIndex (0,4,8),true,(22689/200000)⟩⟩, .regular ⟨.polynomial 11,[293, 39, 288, 286, 209],⟨areaIndex (4,5,9),true,(106471/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 279, 310, 281, 17],⟨areaIndex (0,7,8),true,(61827/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 280, 34, 282, 18],⟨areaIndex (1,7,8),true,(139189/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 281, 201, 283, 19],⟨areaIndex (2,7,8),true,(118541/1000000)⟩⟩, .regular ⟨.polynomial 56,[43, 330, 292, 7, 263, 280, 213],⟨areaIndex (0,1,9),true,(105719/500000)⟩⟩,
   .regular ⟨.polynomial 21,[306, 27, 287, 0, 305, 315, 275],⟨areaIndex (1,5,8),true,(32587/200000)⟩⟩, .regular ⟨.polynomial 22,[37, 217, 284, 11, 16, 309, 15],⟨areaIndex (4,7,9),true,(199827/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[287, 218, 285, 311, 40, 310, 16],⟨areaIndex (5,7,9),true,(201377/1000000)⟩⟩, .regular ⟨.polynomial 24,[41, 333, 30, 309, 318, 308, 270],⟨areaIndex (0,5,8),true,(165021/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[289, 13, 287, 310, 1, 309, 30],⟨areaIndex (5,8,9),true,(19457/100000)⟩⟩, .regular ⟨.polynomial 28,[313, 298, 293, 24, 221, 27, 219],⟨areaIndex (1,7,9),true,(28053/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(28053/200000)⟩, ⟨areaIndex (5,8,9),true,(19457/100000)⟩, ⟨areaIndex (0,5,8),true,(165021/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(201377/1000000)⟩, ⟨areaIndex (4,7,9),true,(199827/1000000)⟩, ⟨areaIndex (1,5,8),true,(32587/200000)⟩,
   ⟨areaIndex (0,1,9),true,(105719/500000)⟩, ⟨areaIndex (2,7,8),true,(118541/1000000)⟩, ⟨areaIndex (1,7,8),true,(139189/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61827/500000)⟩, ⟨areaIndex (4,5,9),true,(106471/1000000)⟩, ⟨areaIndex (0,4,8),true,(22689/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[324, 289, 10, 9, 17, 291, 279],⟨areaIndex (4,7,8),true,(50147/500000)⟩⟩, .regular ⟨.polynomial 68,[17, 290, 296, 9, 223, 0, 274],⟨areaIndex (3,7,8),true,(109663/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 291, 316, 28, 25, 26, 21],⟨areaIndex (2,3,7),true,(59217/500000)⟩⟩, .regular ⟨.polynomial 69,[19, 292, 34, 27, 317, 24, 22],⟨areaIndex (3,4,7),true,(245409/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[319, 293, 34, 28, 318, 5, 23],⟨areaIndex (3,5,7),true,(13203/50000)⟩⟩, .regular ⟨.polynomial 58,[16, 14, 4],⟨areaIndex (0,4,7),true,(337393/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[287, 326, 10],⟨areaIndex (0,4,7),false,(66021/125000)⟩⟩, .regular ⟨.polynomial 59,[9, 16, 298],⟨areaIndex (0,5,7),true,(15267/40000)⟩⟩,
   .regular ⟨.polynomial 60,[287, 328, 11],⟨areaIndex (0,5,7),false,(286059/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 329, 298],⟨areaIndex (0,8,9),true,(154827/500000)⟩⟩,
   .regular ⟨.polynomial 71,[286, 324, 6],⟨areaIndex (1,4,7),false,(101139/200000)⟩⟩, .regular ⟨.polynomial 38,[322, 19, 10],⟨areaIndex (1,4,7),true,(332483/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(332483/1000000)⟩, ⟨areaIndex (1,4,7),false,(101139/200000)⟩, ⟨areaIndex (0,8,9),true,(154827/500000)⟩,
   ⟨areaIndex (0,5,7),false,(286059/500000)⟩, ⟨areaIndex (0,5,7),true,(15267/40000)⟩, ⟨areaIndex (0,4,7),false,(66021/125000)⟩,
   ⟨areaIndex (0,4,7),true,(337393/1000000)⟩, ⟨areaIndex (3,5,7),true,(13203/50000)⟩, ⟨areaIndex (3,4,7),true,(245409/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(59217/500000)⟩, ⟨areaIndex (3,7,8),true,(109663/1000000)⟩, ⟨areaIndex (4,7,8),true,(50147/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[17, 20, 303],⟨areaIndex (1,5,7),true,(98781/250000)⟩⟩, .regular ⟨.polynomial 40,[21, 13, 302],⟨areaIndex (1,8,9),true,(186227/500000)⟩⟩,
   .regular ⟨.polynomial 61,[314, 21, 305],⟨areaIndex (2,5,7),true,(304541/1000000)⟩⟩, .regular ⟨.polynomial 62,[0, 281, 224],⟨areaIndex (5,7,9),false,(354033/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 225, 305],⟨areaIndex (2,8,9),true,(361137/1000000)⟩⟩, .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [30, 286] ⟨areaIndex (1,2,5),true,(55107/250000)⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 17, 27, 29, 343, 313, 312],⟨areaIndex (3,8,9),true,(128319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[300, 23, 339, 13, 356, 32, 336],⟨areaIndex (1,2,7),true,(63279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[301, 41, 10, 31, 357, 33, 337],⟨areaIndex (1,2,8),true,(40947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 312, 30, 23, 38, 31, 25],⟨areaIndex (4,8,9),true,(229861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[295, 0, 8, 333, 298, 244],⟨areaIndex (1,3,8),false,(509373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[296, 1, 9, 334, 296],⟨areaIndex (1,8,9),false,(106013/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(106013/200000)⟩, ⟨areaIndex (1,3,8),false,(509373/1000000)⟩, ⟨areaIndex (4,8,9),true,(229861/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(40947/200000)⟩, ⟨areaIndex (1,2,7),true,(63279/500000)⟩, ⟨areaIndex (3,8,9),true,(128319/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55107/250000)⟩, ⟨areaIndex (2,8,9),true,(361137/1000000)⟩, ⟨areaIndex (5,7,9),false,(354033/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(304541/1000000)⟩, ⟨areaIndex (1,8,9),true,(186227/500000)⟩, ⟨areaIndex (1,5,7),true,(98781/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[244, 19, 9, 21, 361, 38, 359],⟨areaIndex (0,1,7),true,(186539/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 314],⟨areaIndex (0,4,9),true,(43759/62500)⟩⟩,
   .regular ⟨.polynomial 0,[24, 25],⟨areaIndex (1,3,4),true,(716807/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 316],⟨areaIndex (1,4,9),true,(43759/62500)⟩⟩,
   .regular ⟨.polynomial 1,[3, 354, 342],⟨areaIndex (0,1,3),true,(372539/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 340, 331],⟨areaIndex (1,2,4),true,(78147/200000)⟩⟩,
   .regular ⟨.polynomial 64,[0, 252, 347, 3, 303],⟨areaIndex (1,2,3),true,(71029/500000)⟩⟩, .regular ⟨.polynomial 52,[367, 9, 5, 342, 304],⟨areaIndex (0,4,8),true,(56777/500000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 321, 352, 323, 16],⟨areaIndex (0,7,8),true,(124691/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 322, 33, 324, 17],⟨areaIndex (1,7,8),true,(140639/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 323, 243, 325, 18],⟨areaIndex (2,7,8),true,(1864/15625)⟩⟩, .regular ⟨.polynomial 56,[85, 372, 334, 6, 305, 322, 255],⟨areaIndex (0,1,9),true,(26521/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(26521/125000)⟩, ⟨areaIndex (2,7,8),true,(1864/15625)⟩, ⟨areaIndex (1,7,8),true,(140639/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124691/1000000)⟩, ⟨areaIndex (0,4,8),true,(56777/500000)⟩, ⟨areaIndex (1,2,3),true,(71029/500000)⟩,
   ⟨areaIndex (1,2,4),true,(78147/200000)⟩, ⟨areaIndex (0,1,3),true,(372539/1000000)⟩, ⟨areaIndex (1,4,9),true,(43759/62500)⟩,
   ⟨areaIndex (1,3,4),true,(716807/1000000)⟩, ⟨areaIndex (0,4,9),true,(43759/62500)⟩, ⟨areaIndex (0,1,7),true,(186539/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[348, 26, 329, 0, 347, 357, 317],⟨areaIndex (1,5,8),true,(81673/500000)⟩⟩, .regular ⟨.polynomial 22,[36, 259, 326, 10, 15, 351, 14],⟨areaIndex (4,7,9),true,(12519/62500)⟩⟩,
   .regular ⟨.polynomial 23,[329, 260, 327, 353, 39, 352, 15],⟨areaIndex (5,7,9),true,(40373/200000)⟩⟩, .regular ⟨.polynomial 24,[40, 375, 29, 351, 360, 350, 312],⟨areaIndex (0,5,8),true,(165597/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[331, 12, 329, 352, 1, 351, 29],⟨areaIndex (5,8,9),true,(4887/25000)⟩⟩, .regular ⟨.polynomial 28,[355, 340, 335, 23, 263, 26, 261],⟨areaIndex (1,7,9),true,(35149/250000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 331, 52, 9, 16, 333, 321],⟨areaIndex (4,7,8),true,(3139/31250)⟩⟩, .regular ⟨.polynomial 68,[16, 332, 338, 9, 265, 0, 316],⟨areaIndex (3,7,8),true,(109919/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 333, 358, 27, 24, 25, 20],⟨areaIndex (2,3,7),true,(118923/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 334, 33, 26, 359, 23, 21],⟨areaIndex (3,4,7),true,(246581/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[361, 335, 33, 27, 360, 5, 22],⟨areaIndex (3,5,7),true,(66331/250000)⟩⟩, .regular ⟨.polynomial 58,[15, 14, 4],⟨areaIndex (0,4,7),true,(338693/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(338693/1000000)⟩, ⟨areaIndex (3,5,7),true,(66331/250000)⟩, ⟨areaIndex (3,4,7),true,(246581/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(118923/1000000)⟩, ⟨areaIndex (3,7,8),true,(109919/1000000)⟩, ⟨areaIndex (4,7,8),true,(3139/31250)⟩,
   ⟨areaIndex (1,7,9),true,(35149/250000)⟩, ⟨areaIndex (5,8,9),true,(4887/25000)⟩, ⟨areaIndex (0,5,8),true,(165597/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(40373/200000)⟩, ⟨areaIndex (4,7,9),true,(12519/62500)⟩, ⟨areaIndex (1,5,8),true,(81673/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 67,[329, 368, 10],⟨areaIndex (0,4,7),false,(527691/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 16, 340],⟨areaIndex (0,5,7),true,(47911/125000)⟩⟩,
   .regular ⟨.polynomial 60,[329, 370, 11],⟨areaIndex (0,5,7),false,(57163/100000)⟩⟩, .regular ⟨.polynomial 36,[18, 371, 340],⟨areaIndex (0,8,9),true,(310691/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[328, 366, 6],⟨areaIndex (1,4,7),false,(504523/1000000)⟩⟩, .regular ⟨.polynomial 38,[364, 19, 10],⟨areaIndex (1,4,7),true,(334087/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 20, 345],⟨areaIndex (1,5,7),true,(79397/200000)⟩⟩, .regular ⟨.polynomial 40,[21, 13, 344],⟨areaIndex (1,8,9),true,(74847/200000)⟩⟩,
   .regular ⟨.polynomial 61,[356, 21, 347],⟨areaIndex (2,5,7),true,(19081/62500)⟩⟩, .regular ⟨.polynomial 62,[0, 323, 266],⟨areaIndex (5,7,9),false,(176639/500000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 267, 347],⟨areaIndex (2,8,9),true,(90473/250000)⟩⟩, .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [29, 328] ⟨areaIndex (1,2,5),true,(22127/100000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22127/100000)⟩, ⟨areaIndex (2,8,9),true,(90473/250000)⟩, ⟨areaIndex (5,7,9),false,(176639/500000)⟩,
   ⟨areaIndex (2,5,7),true,(19081/62500)⟩, ⟨areaIndex (1,8,9),true,(74847/200000)⟩, ⟨areaIndex (1,5,7),true,(79397/200000)⟩,
   ⟨areaIndex (1,4,7),true,(334087/1000000)⟩, ⟨areaIndex (1,4,7),false,(504523/1000000)⟩, ⟨areaIndex (0,8,9),true,(310691/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(57163/100000)⟩, ⟨areaIndex (0,5,7),true,(47911/125000)⟩, ⟨areaIndex (0,4,7),false,(527691/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[11, 17, 27, 28, 385, 355, 354],⟨areaIndex (3,8,9),true,(25681/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[342, 23, 381, 13, 398, 31, 378],⟨areaIndex (1,2,7),true,(63363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[343, 40, 10, 30, 399, 32, 379],⟨areaIndex (1,2,8),true,(25709/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 354, 30, 23, 37, 73, 25],⟨areaIndex (4,8,9),true,(230239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[337, 0, 8, 375, 340, 286],⟨areaIndex (1,3,8),false,(508999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[338, 1, 9, 376, 338],⟨areaIndex (1,8,9),false,(529687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 19, 9, 21, 403, 37, 401],⟨areaIndex (0,1,7),true,(46773/250000)⟩⟩, .regular ⟨.polynomial 44,[24, 356],⟨areaIndex (0,4,9),true,(350149/500000)⟩⟩,
   .regular ⟨.polynomial 0,[24, 25],⟨areaIndex (1,3,4),true,(717217/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 358],⟨areaIndex (1,4,9),true,(350149/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 396, 384],⟨areaIndex (0,1,3),true,(93273/250000)⟩⟩, .regular ⟨.polynomial 48,[8, 382, 373],⟨areaIndex (1,2,4),true,(48959/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(48959/125000)⟩, ⟨areaIndex (0,1,3),true,(93273/250000)⟩, ⟨areaIndex (1,4,9),true,(350149/500000)⟩,
   ⟨areaIndex (1,3,4),true,(717217/1000000)⟩, ⟨areaIndex (0,4,9),true,(350149/500000)⟩, ⟨areaIndex (0,1,7),true,(46773/250000)⟩,
   ⟨areaIndex (1,8,9),false,(529687/1000000)⟩, ⟨areaIndex (1,3,8),false,(508999/1000000)⟩, ⟨areaIndex (4,8,9),true,(230239/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25709/125000)⟩, ⟨areaIndex (1,2,7),true,(63363/500000)⟩, ⟨areaIndex (3,8,9),true,(25681/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 64,[0, 294, 389, 3, 345],⟨areaIndex (1,2,3),true,(8891/62500)⟩⟩, .regular ⟨.polynomial 52,[409, 9, 5, 384, 346],⟨areaIndex (0,4,8),true,(3551/31250)⟩⟩,
   .regular ⟨.polynomial 53,[24, 363, 394, 365, 16],⟨areaIndex (0,7,8),true,(62691/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 364, 33, 366, 17],⟨areaIndex (1,7,8),true,(141517/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 365, 285, 367, 18],⟨areaIndex (2,7,8),true,(119749/1000000)⟩⟩, .regular ⟨.polynomial 56,[127, 414, 376, 6, 347, 364, 297],⟨areaIndex (0,1,9),true,(13287/62500)⟩⟩,
   .regular ⟨.polynomial 21,[390, 26, 371, 0, 389, 399, 359],⟨areaIndex (1,5,8),true,(81799/500000)⟩⟩, .regular ⟨.polynomial 22,[36, 301, 368, 10, 15, 393, 14],⟨areaIndex (4,7,9),true,(200637/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[371, 302, 369, 395, 39, 394, 15],⟨areaIndex (5,7,9),true,(10109/50000)⟩⟩, .regular ⟨.polynomial 24,[40, 417, 29, 393, 402, 392, 354],⟨areaIndex (0,5,8),true,(8297/50000)⟩⟩,
   .regular ⟨.polynomial 25,[373, 12, 371, 394, 1, 393, 29],⟨areaIndex (5,8,9),true,(196021/1000000)⟩⟩, .regular ⟨.polynomial 28,[397, 382, 377, 23, 305, 26, 303],⟨areaIndex (1,7,9),true,(70399/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(70399/500000)⟩, ⟨areaIndex (5,8,9),true,(196021/1000000)⟩, ⟨areaIndex (0,5,8),true,(8297/50000)⟩,
   ⟨areaIndex (5,7,9),true,(10109/50000)⟩, ⟨areaIndex (4,7,9),true,(200637/1000000)⟩, ⟨areaIndex (1,5,8),true,(81799/500000)⟩,
   ⟨areaIndex (0,1,9),true,(13287/62500)⟩, ⟨areaIndex (2,7,8),true,(119749/1000000)⟩, ⟨areaIndex (1,7,8),true,(141517/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(62691/500000)⟩, ⟨areaIndex (0,4,8),true,(3551/31250)⟩, ⟨areaIndex (1,2,3),true,(8891/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[408, 373, 94, 9, 16, 375, 363],⟨areaIndex (4,7,8),true,(2011/20000)⟩⟩, .regular ⟨.polynomial 68,[16, 374, 380, 9, 307, 0, 358],⟨areaIndex (3,7,8),true,(110077/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 375, 400, 27, 24, 25, 20],⟨areaIndex (2,3,7),true,(29809/250000)⟩⟩, .regular ⟨.polynomial 69,[18, 376, 33, 26, 401, 23, 21],⟨areaIndex (3,4,7),true,(123669/500000)⟩⟩,
   .regular ⟨.polynomial 70,[403, 377, 33, 27, 402, 5, 22],⟨areaIndex (3,5,7),true,(66531/250000)⟩⟩, .regular ⟨.polynomial 58,[15, 14, 4],⟨areaIndex (0,4,7),true,(84891/250000)⟩⟩,
   .regular ⟨.polynomial 67,[371, 410, 10],⟨areaIndex (0,4,7),false,(263679/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 16, 382],⟨areaIndex (0,5,7),true,(192161/500000)⟩⟩,
   .regular ⟨.polynomial 60,[371, 412, 11],⟨areaIndex (0,5,7),false,(114263/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 413, 382],⟨areaIndex (0,8,9),true,(155691/500000)⟩⟩,
   .regular ⟨.polynomial 71,[370, 408, 6],⟨areaIndex (1,4,7),false,(251883/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 19, 386],⟨areaIndex (1,5,7),true,(79623/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(79623/200000)⟩, ⟨areaIndex (1,4,7),false,(251883/500000)⟩, ⟨areaIndex (0,8,9),true,(155691/500000)⟩,
   ⟨areaIndex (0,5,7),false,(114263/200000)⟩, ⟨areaIndex (0,5,7),true,(192161/500000)⟩, ⟨areaIndex (0,4,7),false,(263679/500000)⟩,
   ⟨areaIndex (0,4,7),true,(84891/250000)⟩, ⟨areaIndex (3,5,7),true,(66531/250000)⟩, ⟨areaIndex (3,4,7),true,(123669/500000)⟩,
   ⟨areaIndex (2,3,7),true,(29809/250000)⟩, ⟨areaIndex (3,7,8),true,(110077/1000000)⟩, ⟨areaIndex (4,7,8),true,(2011/20000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[20, 12, 385],⟨areaIndex (1,8,9),true,(75063/200000)⟩⟩, .regular ⟨.polynomial 61,[397, 20, 388],⟨areaIndex (2,5,7),true,(305749/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 364, 307],⟨areaIndex (5,7,9),false,(14113/40000)⟩⟩, .regular ⟨.polynomial 63,[22, 308, 388],⟨areaIndex (2,8,9),true,(72469/200000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [28, 369] ⟨areaIndex (1,2,5),true,(221801/1000000)⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 16, 26, 27, 426, 396, 395],⟨areaIndex (3,8,9),true,(8029/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[383, 22, 422, 12, 439, 30, 419],⟨areaIndex (1,2,7),true,(7927/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[384, 39, 9, 29, 440, 31, 420],⟨areaIndex (1,2,8),true,(103139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 395, 29, 22, 36, 114, 24],⟨areaIndex (4,8,9),true,(115243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[378, 0, 8, 416, 381, 327],⟨areaIndex (1,3,8),false,(101751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[379, 1, 9, 417, 379],⟨areaIndex (1,8,9),false,(3309/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[327, 18, 9, 20, 444, 36, 442],⟨areaIndex (0,1,7),true,(93709/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(93709/500000)⟩, ⟨areaIndex (1,8,9),false,(3309/6250)⟩, ⟨areaIndex (1,3,8),false,(101751/200000)⟩,
   ⟨areaIndex (4,8,9),true,(115243/500000)⟩, ⟨areaIndex (1,2,8),true,(103139/500000)⟩, ⟨areaIndex (1,2,7),true,(7927/62500)⟩,
   ⟨areaIndex (3,8,9),true,(8029/62500)⟩, ⟨areaIndex (1,2,5),true,(221801/1000000)⟩, ⟨areaIndex (2,8,9),true,(72469/200000)⟩,
   ⟨areaIndex (5,7,9),false,(14113/40000)⟩, ⟨areaIndex (2,5,7),true,(305749/1000000)⟩, ⟨areaIndex (1,8,9),true,(75063/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[23, 397],⟨areaIndex (0,4,9),true,(1751/2500)⟩⟩, .regular ⟨.polynomial 0,[23, 24],⟨areaIndex (1,3,4),true,(717477/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 399],⟨areaIndex (1,4,9),true,(1751/2500)⟩⟩, .regular ⟨.polynomial 1,[3, 437, 425],⟨areaIndex (0,1,3),true,(186709/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 423, 414],⟨areaIndex (1,2,4),true,(196139/500000)⟩⟩, .regular ⟨.polynomial 64,[0, 335, 430, 3, 386],⟨areaIndex (1,2,3),true,(142383/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 403, 434, 405, 15],⟨areaIndex (0,7,8),true,(25163/200000)⟩⟩, .regular ⟨.polynomial 54,[19, 404, 31, 406, 16],⟨areaIndex (1,7,8),true,(2841/20000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 405, 325, 407, 17],⟨areaIndex (2,7,8),true,(60011/500000)⟩⟩, .regular ⟨.polynomial 22,[32, 339, 406, 7, 12, 431, 11],⟨areaIndex (4,7,9),true,(100427/500000)⟩⟩,
   .regular ⟨.polynomial 23,[409, 340, 407, 433, 35, 432, 12],⟨areaIndex (5,7,9),true,(1619/8000)⟩⟩, .regular ⟨.polynomial 24,[36, 455, 25, 431, 440, 430, 392],⟨areaIndex (0,5,8),true,(83079/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(83079/500000)⟩, ⟨areaIndex (5,7,9),true,(1619/8000)⟩, ⟨areaIndex (4,7,9),true,(100427/500000)⟩,
   ⟨areaIndex (2,7,8),true,(60011/500000)⟩, ⟨areaIndex (1,7,8),true,(2841/20000)⟩, ⟨areaIndex (0,7,8),true,(25163/200000)⟩,
   ⟨areaIndex (1,2,3),true,(142383/1000000)⟩, ⟨areaIndex (1,2,4),true,(196139/500000)⟩, ⟨areaIndex (0,1,3),true,(186709/500000)⟩,
   ⟨areaIndex (1,4,9),true,(1751/2500)⟩, ⟨areaIndex (1,3,4),true,(717477/1000000)⟩, ⟨areaIndex (0,4,9),true,(1751/2500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[411, 9, 409, 432, 1, 431, 25],⟨areaIndex (5,8,9),true,(19637/100000)⟩⟩, .regular ⟨.polynomial 28,[435, 420, 415, 20, 343, 23, 341],⟨areaIndex (1,7,9),true,(140923/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 411, 436, 22, 19, 20, 15],⟨areaIndex (2,3,7),true,(119433/1000000)⟩⟩, .regular ⟨.polynomial 70,[438, 412, 27, 21, 437, 2, 16],⟨areaIndex (3,5,7),true,(266627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 9, 415],⟨areaIndex (0,5,7),true,(384973/1000000)⟩⟩, .regular ⟨.polynomial 60,[404, 445, 6],⟨areaIndex (0,5,7),false,(7139/12500)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 415],⟨areaIndex (1,8,9),true,(375973/1000000)⟩⟩, .regular ⟨.polynomial 61,[427, 10, 418],⟨areaIndex (2,5,7),true,(153011/500000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 394, 337],⟨areaIndex (5,7,9),false,(44069/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[3, 420, 14, 9, 20, 139, 11],⟨areaIndex (4,8,9),true,(57661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[403, 0, 3, 441, 406, 352],⟨areaIndex (1,3,8),false,(254299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[351, 7, 3, 8, 468, 19, 466],⟨areaIndex (0,1,7),true,(187613/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(187613/1000000)⟩, ⟨areaIndex (1,3,8),false,(254299/500000)⟩, ⟨areaIndex (4,8,9),true,(57661/250000)⟩,
   ⟨areaIndex (5,7,9),false,(44069/125000)⟩, ⟨areaIndex (2,5,7),true,(153011/500000)⟩, ⟨areaIndex (1,8,9),true,(375973/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(7139/12500)⟩, ⟨areaIndex (0,5,7),true,(384973/1000000)⟩, ⟨areaIndex (3,5,7),true,(266627/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119433/1000000)⟩, ⟨areaIndex (1,7,9),true,(140923/1000000)⟩, ⟨areaIndex (5,8,9),true,(19637/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 1,[0, 458, 446],⟨areaIndex (0,1,3),true,(373613/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 422, 453, 424, 4],⟨areaIndex (0,7,8),true,(31521/250000)⟩⟩,
   .regular ⟨.polynomial 23,[425, 356, 423, 449, 13, 448, 3],⟨areaIndex (5,7,9),true,(101251/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 455, 424],⟨areaIndex (0,8,9),true,(78021/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(78021/250000)⟩, ⟨areaIndex (5,7,9),true,(101251/500000)⟩, ⟨areaIndex (0,7,8),true,(31521/250000)⟩,
   ⟨areaIndex (0,1,3),true,(373613/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(373613/1000000)⟩, ⟨areaIndex (0,3,5),false,(173299/200000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(31521/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(78021/250000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(101251/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmmStage2
