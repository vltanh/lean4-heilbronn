module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(440217/1000000)), ((21139/200000),(15481/50000)), ((169413/250000),(881577/1000000)), ((78933/100000),(907/1000)), ((52327/125000),(666489/1000000)), ((78933/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((70797/100000),(866201/1000000)), ((50709/100000),(667311/1000000)), ((22093/100000),(415317/1000000)), ((282217/500000),(807849/1000000)), ((822787/1000000),(1)), ((119863/1000000),(5417/25000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(244321682647/500000000000)⟩, ⟨areaIndex (3,5,9),false,(803617809/1000000000)⟩, ⟨areaIndex (2,5,7),false,(160188408443/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(234244591/250000000)⟩, ⟨areaIndex (2,3,4),false,(139323413/250000000)⟩, ⟨areaIndex (1,4,5),false,(666489/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,7,9),false,(68431/125000)⟩, ⟨areaIndex (0,4,5),false,(586601628993/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(586443015959/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(1024719641/3125000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(52327/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(78933/100000)⟩, ⟨areaIndex (1,5,9),true,(44217009017/100000000000)⟩, ⟨areaIndex (1,5,7),true,(4714348113/10000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(78933/100000)⟩, ⟨areaIndex (1,3,4),true,(366699817/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(583204209/3125000000)⟩, ⟨areaIndex (1,2,5),true,(907808433/3125000000)⟩,
   ⟨areaIndex (0,5,9),true,(287245637931/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(554158340013/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(30619239693/125000000000)⟩, ⟨areaIndex (0,3,5),true,(349113/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(248677265113/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(173632279557/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(140904987297/250000000000)⟩, ⟨areaIndex (0,2,3),true,(143382162871/250000000000)⟩, ⟨areaIndex (0,1,9),true,(98621718181/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(143202649823/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(38124462913/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (244321682647/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (803617809/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (160188408443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (234244591/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (139323413/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (666489/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (68431/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (586601628993/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (586443015959/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (1024719641/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (52327/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (78933/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (44217009017/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (4714348113/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (78933/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (366699817/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (583204209/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (907808433/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (287245637931/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (554158340013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (30619239693/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (349113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (248677265113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (173632279557/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (140904987297/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (143382162871/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (98621718181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (143202649823/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (38124462913/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (5,7,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 5 0 2 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 5 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 5 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 0 1 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 5 0 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 3 5 2 4 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 1 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-1),[(0,3,8),(3,7,8)]), ((-1023/1000),[(0,3,8)]), ((1023/1000),[(0,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 4 3 5 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 8 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 2 3 5 7 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 9 0 3 4 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,4,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 7 2 3 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 0 4 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,5,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 8 1 2 3 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 8 1 3 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 8 1 2 3 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 9 1 3 4 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 9 1 4 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 8 9 0 2 3 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,5,7) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 3 4 5 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 4 8 0 1 3 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 3 8 0 1 2 5

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 3 2 4 7 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 15],⟨areaIndex (3,7,8),false,(25471/125000)⟩⟩, .regular ⟨.polynomial 1,[38, 34, 30],⟨areaIndex (1,2,3),true,(2981/8000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 35, 31],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 2,[3, 18, 16],⟨areaIndex (7,8,9),false,(75661/250000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 32, 40, 34, 12],⟨areaIndex (2,5,9),true,(144703/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 25, 49, 33, 8],⟨areaIndex (0,3,9),true,(459451/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[40, 35, 39, 36, 14],⟨areaIndex (3,5,7),true,(211549/1000000)⟩⟩, .regular ⟨.polynomial 6,[55, 25, 49, 34, 17],⟨areaIndex (2,4,8),true,(155723/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 25, 49, 26, 18],⟨areaIndex (4,8,9),true,(139843/1000000)⟩⟩, .regular ⟨.polynomial 8,[49, 22, 48, 24, 9],⟨areaIndex (0,5,8),true,(107769/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 23, 41, 25, 10],⟨areaIndex (1,5,8),true,(173879/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 26, 37, 4, 13],⟨areaIndex (3,5,8),true,(145269/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(145269/1000000)⟩, ⟨areaIndex (1,5,8),true,(173879/1000000)⟩, ⟨areaIndex (0,5,8),true,(107769/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(139843/1000000)⟩, ⟨areaIndex (2,4,8),true,(155723/1000000)⟩, ⟨areaIndex (3,5,7),true,(211549/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(459451/1000000)⟩, ⟨areaIndex (2,5,9),true,(144703/1000000)⟩, ⟨areaIndex (7,8,9),false,(75661/250000)⟩,
   ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,2,3),true,(2981/8000)⟩, ⟨areaIndex (3,7,8),false,(25471/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 26, 7, 5, 13],⟨areaIndex (2,5,7),true,(78033/250000)⟩⟩, .regular ⟨.polynomial 12,[43, 26, 8, 1, 14],⟨areaIndex (2,5,8),true,(1836/15625)⟩⟩,
   .regular ⟨.polynomial 13,[7, 27, 34, 29, 14],⟨areaIndex (3,5,8),true,(86173/500000)⟩⟩, .regular ⟨.polynomial 14,[61, 31, 56, 40, 24],⟨areaIndex (2,4,9),true,(54969/500000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 36, 47, 44, 22],⟨areaIndex (2,5,9),true,(150103/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 59, 32, 65, 3, 60, 27],⟨areaIndex (2,7,8),true,(187909/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 59, 31, 61, 32, 60, 28],⟨areaIndex (7,8,9),true,(42731/250000)⟩⟩, .regular ⟨.polynomial 17,[34, 60, 32, 62, 33, 61, 15],⟨areaIndex (0,4,5),true,(165647/500000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 9, 12, 72, 62, 58, 25],⟨areaIndex (0,2,8),true,(104653/500000)⟩⟩, .regular ⟨.polynomial 19,[66, 10, 43, 73, 63, 55, 26],⟨areaIndex (0,3,8),true,(93997/500000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 53, 13, 74, 63, 11, 27],⟨areaIndex (0,8,9),true,(45157/200000)⟩⟩, .regular ⟨.polynomial 21,[76, 8, 65, 57, 74, 47, 34],⟨areaIndex (1,4,8),true,(121273/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(121273/1000000)⟩, ⟨areaIndex (0,8,9),true,(45157/200000)⟩, ⟨areaIndex (0,3,8),true,(93997/500000)⟩,
   ⟨areaIndex (0,2,8),true,(104653/500000)⟩, ⟨areaIndex (0,4,5),true,(165647/500000)⟩, ⟨areaIndex (7,8,9),true,(42731/250000)⟩,
   ⟨areaIndex (2,7,8),true,(187909/1000000)⟩, ⟨areaIndex (2,5,9),true,(150103/1000000)⟩, ⟨areaIndex (2,4,9),true,(54969/500000)⟩,
   ⟨areaIndex (3,5,8),true,(86173/500000)⟩, ⟨areaIndex (2,5,8),true,(1836/15625)⟩, ⟨areaIndex (2,5,7),true,(78033/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[72, 9, 66, 54, 3, 48, 35],⟨areaIndex (2,4,8),true,(215887/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 45, 2, 49, 66, 10, 36],⟨areaIndex (4,8,9),true,(205703/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 56, 51, 50, 10, 19, 27],⟨areaIndex (2,4,7),true,(131049/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 41, 56, 58, 60, 10, 28],⟨areaIndex (1,2,7),true,(197909/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 18, 13],⟨areaIndex (0,3,5),true,(468109/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 62, 58],⟨areaIndex (1,2,3),true,(383909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 19, 48],⟨areaIndex (1,4,5),true,(48519/125000)⟩⟩, .regular ⟨.polynomial 29,[60, 4, 54],⟨areaIndex (2,3,4),true,(317049/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 18, 50],⟨areaIndex (2,4,5),true,(426391/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 15, 48],⟨areaIndex (2,5,7),true,(398413/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[52, 8, 47],⟨areaIndex (4,5,9),true,(391703/1000000)⟩⟩, .regular ⟨.polynomial 33,[50, 48, 16],⟨areaIndex (5,7,9),true,(89231/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(89231/250000)⟩, ⟨areaIndex (4,5,9),true,(391703/1000000)⟩, ⟨areaIndex (2,5,7),true,(398413/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(426391/1000000)⟩, ⟨areaIndex (2,3,4),true,(317049/1000000)⟩, ⟨areaIndex (1,4,5),true,(48519/125000)⟩,
   ⟨areaIndex (1,2,3),true,(383909/1000000)⟩, ⟨areaIndex (0,3,5),true,(468109/1000000)⟩, ⟨areaIndex (1,2,7),true,(197909/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(131049/1000000)⟩, ⟨areaIndex (4,8,9),true,(205703/1000000)⟩, ⟨areaIndex (2,4,8),true,(215887/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[57],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [16, 37] ⟨areaIndex (0,7,8),true,(37637/250000)⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (1,2,5),true,(383909/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20],⟨areaIndex (0,2,5),true,(165647/500000)⟩⟩, .regular ⟨.polynomial 39,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 40,[10],⟨areaIndex (2,4,5),false,(682951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 61, 33, 85, 92, 11, 73],⟨areaIndex (2,3,8),true,(216293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 62, 34, 86, 91, 17, 10],⟨areaIndex (2,7,8),true,(41543/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 63, 35, 87, 39, 66, 65],⟨areaIndex (3,8,9),true,(186701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[54, 75, 79, 18, 15, 13, 70],⟨areaIndex (4,5,7),true,(44307/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[52, 65, 36, 23, 80, 70, 40],⟨areaIndex (3,7,8),true,(11457/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11457/100000)⟩, ⟨areaIndex (4,5,7),true,(44307/250000)⟩, ⟨areaIndex (3,8,9),true,(186701/500000)⟩,
   ⟨areaIndex (2,7,8),true,(41543/200000)⟩, ⟨areaIndex (2,3,8),true,(216293/500000)⟩, ⟨areaIndex (2,4,5),false,(682951/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(165647/500000)⟩, ⟨areaIndex (1,2,5),true,(383909/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(37637/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[52, 71, 21, 77, 7, 19, 28],⟨areaIndex (0,5,7),true,(181733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 34, 35, 5, 16, 73],⟨areaIndex (4,5,8),true,(9307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 0, 36, 25, 75, 66, 14],⟨areaIndex (7,8,9),true,(44107/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 15, 70, 44, 21, 11, 87],⟨areaIndex (1,2,7),true,(129641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[14, 16, 71, 45, 14],⟨areaIndex (5,7,9),false,(120647/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[15, 66, 7, 38, 107, 105, 103],⟨areaIndex (0,1,8),true,(26441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[16, 67, 8, 39, 103, 13, 100],⟨areaIndex (0,2,8),true,(8213/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[17, 68, 9, 40, 85, 38],⟨areaIndex (2,5,8),true,(31531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[3, 5, 69, 71, 7, 95],⟨areaIndex (0,5,8),true,(125399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 6, 70, 72, 81, 80, 78],⟨areaIndex (3,4,8),true,(32211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[5, 7, 71, 73, 51, 78],⟨areaIndex (3,5,8),true,(174509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[6, 8, 72, 74, 12, 24],⟨areaIndex (4,5,8),true,(109639/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(109639/1000000)⟩, ⟨areaIndex (3,5,8),true,(174509/1000000)⟩, ⟨areaIndex (3,4,8),true,(32211/250000)⟩,
   ⟨areaIndex (0,5,8),true,(125399/1000000)⟩, ⟨areaIndex (2,5,8),true,(31531/250000)⟩, ⟨areaIndex (0,2,8),true,(8213/31250)⟩,
   ⟨areaIndex (0,1,8),true,(26441/250000)⟩, ⟨areaIndex (5,7,9),false,(120647/250000)⟩, ⟨areaIndex (1,2,7),true,(129641/500000)⟩,
   ⟨areaIndex (7,8,9),true,(44107/250000)⟩, ⟨areaIndex (4,5,8),true,(9307/100000)⟩, ⟨areaIndex (0,5,7),true,(181733/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[7, 9, 73, 75, 23, 76],⟨areaIndex (4,8,9),false,(87881/250000)⟩⟩, .regular ⟨.polynomial 0,[13, 76],⟨areaIndex (3,5,9),true,(35721/50000)⟩⟩,
   .regular ⟨.polynomial 0,[24, 77],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 41,[41, 6, 4],⟨areaIndex (0,3,5),true,(243951/500000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 25, 79],⟨areaIndex (0,5,7),true,(368947/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 98, 94],⟨areaIndex (1,2,3),true,(222641/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 21, 81],⟨areaIndex (2,5,7),true,(426839/1000000)⟩⟩, .regular ⟨.polynomial 44,[29, 8, 80],⟨areaIndex (3,8,9),false,(129907/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 42, 81],⟨areaIndex (4,5,9),true,(204171/500000)⟩⟩, .regular ⟨.polynomial 2,[84, 82, 18],⟨areaIndex (5,7,9),true,(90607/250000)⟩⟩,
   .regular ⟨.polynomial 46,[118, 95, 116, 43, 82],⟨areaIndex (2,4,9),true,(55081/500000)⟩⟩, .regular ⟨.polynomial 3,[31, 99, 107, 101, 79],⟨areaIndex (2,5,9),true,(7861/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7861/50000)⟩, ⟨areaIndex (2,4,9),true,(55081/500000)⟩, ⟨areaIndex (5,7,9),true,(90607/250000)⟩,
   ⟨areaIndex (4,5,9),true,(204171/500000)⟩, ⟨areaIndex (3,8,9),false,(129907/250000)⟩, ⟨areaIndex (2,5,7),true,(426839/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(222641/500000)⟩, ⟨areaIndex (0,5,7),true,(368947/1000000)⟩, ⟨areaIndex (0,3,5),true,(243951/500000)⟩,
   ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (3,5,9),true,(35721/50000)⟩, ⟨areaIndex (4,8,9),false,(87881/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[101, 10, 100, 65, 30],⟨areaIndex (3,7,9),true,(18989/200000)⟩⟩, .regular ⟨.polynomial 48,[115, 94, 114, 15, 12],⟨areaIndex (0,3,4),true,(4327/15625)⟩⟩,
   .regular ⟨.polynomial 49,[33, 12, 10, 2, 32],⟨areaIndex (0,5,9),true,(86381/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 88, 0, 90, 22],⟨areaIndex (0,5,8),true,(68843/500000)⟩⟩,
   .regular ⟨.polynomial 50,[110, 89, 107, 17, 38],⟨areaIndex (1,5,8),true,(23911/125000)⟩⟩, .regular ⟨.polynomial 12,[107, 90, 5, 18, 39],⟨areaIndex (2,5,8),true,(64057/500000)⟩⟩,
   .regular ⟨.polynomial 13,[71, 91, 16, 93, 25],⟨areaIndex (3,5,8),true,(44611/250000)⟩⟩, .regular ⟨.polynomial 51,[32, 92, 10, 94, 26],⟨areaIndex (4,5,8),true,(22569/200000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 122, 95, 128, 2, 123, 90],⟨areaIndex (2,7,8),true,(8421/40000)⟩⟩, .regular ⟨.polynomial 52,[2, 122, 94, 7, 19, 123, 13],⟨areaIndex (0,4,5),true,(367727/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[97, 123, 95, 125, 12, 124, 92],⟨areaIndex (7,8,9),true,(3683/20000)⟩⟩, .regular ⟨.polynomial 53,[51, 7, 107, 28, 113, 125, 40],⟨areaIndex (0,3,8),true,(207193/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(207193/1000000)⟩, ⟨areaIndex (7,8,9),true,(3683/20000)⟩, ⟨areaIndex (0,4,5),true,(367727/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(8421/40000)⟩, ⟨areaIndex (4,5,8),true,(22569/200000)⟩, ⟨areaIndex (3,5,8),true,(44611/250000)⟩,
   ⟨areaIndex (2,5,8),true,(64057/500000)⟩, ⟨areaIndex (1,5,8),true,(23911/125000)⟩, ⟨areaIndex (0,5,8),true,(68843/500000)⟩,
   ⟨areaIndex (0,5,9),true,(86381/250000)⟩, ⟨areaIndex (0,3,4),true,(4327/15625)⟩, ⟨areaIndex (3,7,9),true,(18989/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[22, 29, 12, 0, 112, 8, 42],⟨areaIndex (0,8,9),true,(51409/200000)⟩⟩, .regular ⟨.polynomial 55,[78, 121, 15, 19, 12, 45, 47],⟨areaIndex (1,2,7),true,(138163/500000)⟩⟩,
   .regular ⟨.polynomial 21,[139, 7, 128, 120, 32, 110, 97],⟨areaIndex (1,4,8),true,(61807/500000)⟩⟩, .regular ⟨.polynomial 22,[135, 8, 129, 117, 32, 111, 98],⟨areaIndex (2,4,8),true,(112723/500000)⟩⟩,
   .regular ⟨.polynomial 23,[130, 26, 3, 112, 129, 9, 99],⟨areaIndex (4,8,9),true,(215003/1000000)⟩⟩, .regular ⟨.polynomial 24,[105, 119, 114, 113, 18, 82, 51],⟨areaIndex (2,4,7),true,(133853/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 103, 32, 15, 132, 28, 53],⟨areaIndex (0,3,8),true,(9097/40000)⟩⟩, .regular ⟨.polynomial 57,[25, 21, 125, 116, 51, 18, 49],⟨areaIndex (1,7,9),true,(74763/250000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 16, 13],⟨areaIndex (0,3,5),true,(108711/200000)⟩⟩, .regular ⟨.polynomial 58,[135, 134, 32],⟨areaIndex (0,8,9),true,(147817/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 127, 123],⟨areaIndex (1,2,3),true,(231163/500000)⟩⟩, .regular ⟨.polynomial 59,[128, 3, 22],⟨areaIndex (1,3,9),true,(486997/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(486997/1000000)⟩, ⟨areaIndex (1,2,3),true,(231163/500000)⟩, ⟨areaIndex (0,8,9),true,(147817/500000)⟩,
   ⟨areaIndex (0,3,5),true,(108711/200000)⟩, ⟨areaIndex (1,7,9),true,(74763/250000)⟩, ⟨areaIndex (0,3,8),true,(9097/40000)⟩,
   ⟨areaIndex (2,4,7),true,(133853/1000000)⟩, ⟨areaIndex (4,8,9),true,(215003/1000000)⟩, ⟨areaIndex (2,4,8),true,(112723/500000)⟩,
   ⟨areaIndex (1,4,8),true,(61807/500000)⟩, ⟨areaIndex (1,2,7),true,(138163/500000)⟩, ⟨areaIndex (0,8,9),true,(51409/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[9, 19, 16],⟨areaIndex (1,4,5),true,(427747/1000000)⟩⟩, .regular ⟨.polynomial 29,[126, 7, 120],⟨areaIndex (2,3,4),true,(319853/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 20, 18],⟨areaIndex (2,4,5),true,(93281/200000)⟩⟩, .regular ⟨.polynomial 31,[21, 18, 114],⟨areaIndex (2,5,7),true,(431639/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[123, 27, 116],⟨areaIndex (3,4,9),true,(56189/200000)⟩⟩, .regular ⟨.polynomial 61,[94, 63, 28],⟨areaIndex (5,7,9),false,(480643/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 13, 115],⟨areaIndex (4,5,9),true,(26303/62500)⟩⟩, .regular ⟨.polynomial 33,[118, 116, 20],⟨areaIndex (5,7,9),true,(7403/20000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(74899/125000)⟩⟩, .support 36 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 42] ⟨areaIndex (0,7,8),true,(46447/250000)⟩,
   .regular ⟨.polynomial 37,[11],⟨areaIndex (1,2,5),true,(231163/500000)⟩⟩, .regular ⟨.polynomial 38,[25],⟨areaIndex (0,2,5),true,(367727/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(367727/1000000)⟩, ⟨areaIndex (1,2,5),true,(231163/500000)⟩, ⟨areaIndex (0,7,8),true,(46447/250000)⟩,
   ⟨areaIndex (4,5,9),false,(74899/125000)⟩, ⟨areaIndex (5,7,9),true,(7403/20000)⟩, ⟨areaIndex (4,5,9),true,(26303/62500)⟩,
   ⟨areaIndex (5,7,9),false,(480643/1000000)⟩, ⟨areaIndex (3,4,9),true,(56189/200000)⟩, ⟨areaIndex (2,5,7),true,(431639/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(93281/200000)⟩, ⟨areaIndex (2,3,4),true,(319853/1000000)⟩, ⟨areaIndex (1,4,5),true,(427747/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[10],⟨areaIndex (2,4,5),false,(680147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[119, 29, 33, 151, 158, 11, 139],⟨areaIndex (2,3,8),true,(443083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[120, 30, 34, 152, 157, 20, 10],⟨areaIndex (2,7,8),true,(111059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[119, 140, 144, 25, 14, 12, 135],⟨areaIndex (4,5,7),true,(23487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[120, 141, 145, 26, 25, 24, 54],⟨areaIndex (4,7,8),true,(69671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[119, 40, 21, 146, 166, 39, 154],⟨areaIndex (0,4,7),true,(50861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[119, 34, 37, 27, 147, 137, 107],⟨areaIndex (3,7,8),true,(114987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[120, 35, 38, 28, 19, 14, 53],⟨areaIndex (3,8,9),true,(99057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[74, 37, 38, 6, 171, 170, 168],⟨areaIndex (0,1,8),true,(106789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[75, 38, 39, 7, 9, 24],⟨areaIndex (0,5,8),true,(37281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 38, 40, 30, 143, 134, 14],⟨areaIndex (7,8,9),true,(36973/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[81, 15, 46, 112, 168, 11, 165],⟨areaIndex (0,2,7),true,(70421/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(70421/200000)⟩, ⟨areaIndex (7,8,9),true,(36973/200000)⟩, ⟨areaIndex (0,5,8),true,(37281/250000)⟩,
   ⟨areaIndex (0,1,8),true,(106789/1000000)⟩, ⟨areaIndex (3,8,9),true,(99057/250000)⟩, ⟨areaIndex (3,7,8),true,(114987/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(50861/200000)⟩, ⟨areaIndex (4,7,8),true,(69671/500000)⟩, ⟨areaIndex (4,5,7),true,(23487/125000)⟩,
   ⟨areaIndex (2,7,8),true,(111059/500000)⟩, ⟨areaIndex (2,3,8),true,(443083/1000000)⟩, ⟨areaIndex (2,4,5),false,(680147/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[82, 16, 47, 113, 25, 13, 156],⟨areaIndex (1,2,7),true,(311223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[83, 17, 48, 114, 83],⟨areaIndex (3,5,7),false,(161021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[84, 135, 6, 43, 171, 14, 168],⟨areaIndex (0,2,8),true,(144033/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[21, 4, 136, 138, 147, 146, 22],⟨areaIndex (3,4,8),true,(25873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[22, 5, 137, 139, 117, 62],⟨areaIndex (3,5,8),true,(89583/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[23, 6, 138, 140, 3, 52],⟨areaIndex (3,7,8),false,(179047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[24, 7, 139, 141, 14, 23],⟨areaIndex (4,5,8),true,(58893/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[25, 8, 140, 142, 22, 143],⟨areaIndex (4,8,9),false,(174661/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 143],⟨areaIndex (3,5,9),true,(714837/1000000)⟩⟩, .regular ⟨.polynomial 41,[38, 11, 4],⟨areaIndex (0,3,5),true,(111143/200000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 24, 145],⟨areaIndex (0,5,7),true,(53489/125000)⟩⟩, .regular ⟨.polynomial 1,[10, 164, 160],⟨areaIndex (1,2,3),true,(497223/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(497223/1000000)⟩, ⟨areaIndex (0,5,7),true,(53489/125000)⟩, ⟨areaIndex (0,3,5),true,(111143/200000)⟩,
   ⟨areaIndex (3,5,9),true,(714837/1000000)⟩, ⟨areaIndex (4,8,9),false,(174661/500000)⟩, ⟨areaIndex (4,5,8),true,(58893/500000)⟩,
   ⟨areaIndex (3,7,8),false,(179047/1000000)⟩, ⟨areaIndex (3,5,8),true,(89583/500000)⟩, ⟨areaIndex (3,4,8),true,(25873/200000)⟩,
   ⟨areaIndex (0,2,8),true,(144033/500000)⟩, ⟨areaIndex (3,5,7),false,(161021/500000)⟩, ⟨areaIndex (1,2,7),true,(311223/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[94, 7, 145],⟨areaIndex (3,8,9),false,(514971/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 44, 146],⟨areaIndex (4,5,9),true,(425789/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 147, 15],⟨areaIndex (5,7,9),true,(74173/200000)⟩⟩, .regular ⟨.polynomial 3,[28, 163, 171, 165, 143],⟨areaIndex (2,5,9),true,(167729/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[165, 7, 164, 129, 94],⟨areaIndex (3,7,9),true,(94987/1000000)⟩⟩, .regular ⟨.polynomial 48,[179, 36, 178, 13, 9],⟨areaIndex (0,3,4),true,(140009/500000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 9, 8, 2, 96],⟨areaIndex (0,5,9),true,(49073/125000)⟩⟩, .regular ⟨.polynomial 8,[8, 152, 0, 154, 37],⟨areaIndex (0,5,8),true,(79379/500000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 11, 174, 4, 98],⟨areaIndex (1,5,9),true,(510343/1000000)⟩⟩, .regular ⟨.polynomial 50,[175, 154, 0, 16, 103],⟨areaIndex (1,5,8),true,(209421/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[172, 155, 6, 17, 104],⟨areaIndex (2,5,8),true,(131437/1000000)⟩⟩, .regular ⟨.polynomial 13,[136, 156, 14, 158, 41],⟨areaIndex (3,5,8),true,(179247/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(179247/1000000)⟩, ⟨areaIndex (2,5,8),true,(131437/1000000)⟩, ⟨areaIndex (1,5,8),true,(209421/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(510343/1000000)⟩, ⟨areaIndex (0,5,8),true,(79379/500000)⟩, ⟨areaIndex (0,5,9),true,(49073/125000)⟩,
   ⟨areaIndex (0,3,4),true,(140009/500000)⟩, ⟨areaIndex (3,7,9),true,(94987/1000000)⟩, ⟨areaIndex (2,5,9),true,(167729/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(74173/200000)⟩, ⟨areaIndex (4,5,9),true,(425789/1000000)⟩, ⟨areaIndex (3,8,9),false,(514971/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[32, 157, 10, 159, 42],⟨areaIndex (4,5,8),true,(59371/500000)⟩⟩, .regular ⟨.polynomial 52,[1, 186, 158, 7, 16, 187, 12],⟨areaIndex (0,4,5),true,(7451/20000)⟩⟩,
   .regular ⟨.polynomial 17,[161, 187, 159, 32, 11, 188, 156],⟨areaIndex (7,8,9),true,(186971/1000000)⟩⟩, .regular ⟨.polynomial 55,[140, 183, 12, 15, 10, 40, 109],⟨areaIndex (1,2,7),true,(63011/200000)⟩⟩,
   .regular ⟨.polynomial 21,[201, 4, 190, 182, 31, 172, 159],⟨areaIndex (1,4,8),true,(123853/1000000)⟩⟩, .regular ⟨.polynomial 22,[197, 5, 191, 179, 26, 173, 160],⟨areaIndex (2,4,8),true,(228629/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 21, 56, 174, 191, 6, 161],⟨areaIndex (4,8,9),true,(21963/100000)⟩⟩, .regular ⟨.polynomial 63,[181, 167, 15, 174, 179, 39, 113],⟨areaIndex (2,4,7),true,(33819/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 165, 28, 13, 194, 23, 47],⟨areaIndex (0,3,8),true,(3737/15625)⟩⟩, .regular ⟨.polynomial 64,[39, 166, 40, 14, 195, 18, 48],⟨areaIndex (0,7,8),true,(188327/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 19, 188, 179, 47, 17, 112],⟨areaIndex (1,7,9),true,(166331/500000)⟩⟩, .regular ⟨.polynomial 65,[15, 1, 170],⟨areaIndex (0,5,7),true,(88017/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(88017/200000)⟩, ⟨areaIndex (1,7,9),true,(166331/500000)⟩, ⟨areaIndex (0,7,8),true,(188327/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3737/15625)⟩, ⟨areaIndex (2,4,7),true,(33819/250000)⟩, ⟨areaIndex (4,8,9),true,(21963/100000)⟩,
   ⟨areaIndex (2,4,8),true,(228629/1000000)⟩, ⟨areaIndex (1,4,8),true,(123853/1000000)⟩, ⟨areaIndex (1,2,7),true,(63011/200000)⟩,
   ⟨areaIndex (7,8,9),true,(186971/1000000)⟩, ⟨areaIndex (0,4,5),true,(7451/20000)⟩, ⟨areaIndex (4,5,8),true,(59371/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[8, 189, 185],⟨areaIndex (1,2,3),true,(100211/200000)⟩⟩, .regular ⟨.polynomial 59,[190, 2, 20],⟨areaIndex (1,3,9),true,(520649/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 16, 13],⟨areaIndex (1,4,5),true,(28251/62500)⟩⟩, .regular ⟨.polynomial 29,[188, 7, 182],⟨areaIndex (2,3,4),true,(80319/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 17, 15],⟨areaIndex (2,4,5),true,(59851/125000)⟩⟩, .regular ⟨.polynomial 31,[18, 50, 176],⟨areaIndex (2,5,7),true,(89311/200000)⟩⟩,
   .regular ⟨.polynomial 60,[185, 25, 178],⟨areaIndex (3,4,9),true,(280987/1000000)⟩⟩, .regular ⟨.polynomial 61,[156, 125, 26],⟨areaIndex (5,7,9),false,(480601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 13, 177],⟨areaIndex (4,5,9),true,(107843/250000)⟩⟩, .regular ⟨.polynomial 33,[180, 178, 18],⟨areaIndex (5,7,9),true,(372971/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(11983/20000)⟩⟩, .support 36 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 41] ⟨areaIndex (0,7,8),true,(49327/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(49327/250000)⟩, ⟨areaIndex (4,5,9),false,(11983/20000)⟩, ⟨areaIndex (5,7,9),true,(372971/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(107843/250000)⟩, ⟨areaIndex (5,7,9),false,(480601/1000000)⟩, ⟨areaIndex (3,4,9),true,(280987/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(89311/200000)⟩, ⟨areaIndex (2,4,5),true,(59851/125000)⟩, ⟨areaIndex (2,3,4),true,(80319/250000)⟩,
   ⟨areaIndex (1,4,5),true,(28251/62500)⟩, ⟨areaIndex (1,3,9),true,(520649/1000000)⟩, ⟨areaIndex (1,2,3),true,(100211/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[11],⟨areaIndex (1,2,5),true,(100211/200000)⟩⟩, .regular ⟨.polynomial 38,[23],⟨areaIndex (0,2,5),true,(7451/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[180, 25, 30, 212, 219, 10, 200],⟨areaIndex (2,3,8),true,(446543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[181, 26, 31, 213, 51, 19, 9],⟨areaIndex (2,7,8),true,(228517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[180, 201, 205, 24, 13, 11, 196],⟨areaIndex (4,5,7),true,(19281/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[179, 36, 18, 206, 226, 35, 214],⟨areaIndex (0,4,7),true,(5243/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[179, 29, 32, 25, 207, 197, 167],⟨areaIndex (3,7,8),true,(115029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[180, 30, 33, 26, 17, 12, 46],⟨areaIndex (3,8,9),true,(404307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[181, 31, 34, 27, 21, 192, 10],⟨areaIndex (7,8,9),true,(7509/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[135, 33, 34, 6, 232, 231, 229],⟨areaIndex (0,1,8),true,(53573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[140, 12, 41, 171, 227, 8, 224],⟨areaIndex (0,2,7),true,(44303/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[141, 13, 42, 172, 22, 10, 215],⟨areaIndex (1,2,7),true,(335591/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(335591/1000000)⟩, ⟨areaIndex (0,2,7),true,(44303/125000)⟩, ⟨areaIndex (0,1,8),true,(53573/500000)⟩,
   ⟨areaIndex (7,8,9),true,(7509/40000)⟩, ⟨areaIndex (3,8,9),true,(404307/1000000)⟩, ⟨areaIndex (3,7,8),true,(115029/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5243/20000)⟩, ⟨areaIndex (4,5,7),true,(19281/100000)⟩, ⟨areaIndex (2,7,8),true,(228517/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(446543/1000000)⟩, ⟨areaIndex (0,2,5),true,(7451/20000)⟩, ⟨areaIndex (1,2,5),true,(100211/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[142, 14, 43, 173, 142],⟨areaIndex (3,5,7),false,(319179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[143, 194, 5, 37, 211, 45],⟨areaIndex (2,5,8),true,(65727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[18, 5, 195, 197, 26, 43],⟨areaIndex (0,5,8),true,(161127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[19, 6, 196, 198, 207, 206, 20],⟨areaIndex (3,4,8),true,(4043/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[20, 7, 197, 199, 177, 55],⟨areaIndex (3,5,8),true,(89631/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[21, 8, 198, 200, 4, 48],⟨areaIndex (3,7,8),false,(22159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[22, 9, 199, 201, 13, 21],⟨areaIndex (4,5,8),true,(7549/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[23, 10, 200, 202, 20, 203],⟨areaIndex (4,8,9),false,(174637/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 203],⟨areaIndex (3,5,9),true,(714879/1000000)⟩⟩, .regular ⟨.polynomial 41,[36, 6, 4],⟨areaIndex (0,3,5),true,(579557/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 22, 205],⟨areaIndex (0,5,7),true,(90287/200000)⟩⟩, .regular ⟨.polynomial 1,[11, 224, 220],⟨areaIndex (1,2,3),true,(521591/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(521591/1000000)⟩, ⟨areaIndex (0,5,7),true,(90287/200000)⟩, ⟨areaIndex (0,3,5),true,(579557/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(714879/1000000)⟩, ⟨areaIndex (4,8,9),false,(174637/500000)⟩, ⟨areaIndex (4,5,8),true,(7549/62500)⟩,
   ⟨areaIndex (3,7,8),false,(22159/125000)⟩, ⟨areaIndex (3,5,8),true,(89631/500000)⟩, ⟨areaIndex (3,4,8),true,(4043/31250)⟩,
   ⟨areaIndex (0,5,8),true,(161127/1000000)⟩, ⟨areaIndex (2,5,8),true,(65727/500000)⟩, ⟨areaIndex (3,5,7),false,(319179/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[10, 20, 207],⟨areaIndex (2,5,7),true,(452971/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 42, 206],⟨areaIndex (4,5,9),true,(216707/500000)⟩⟩,
   .regular ⟨.polynomial 2,[209, 207, 17],⟨areaIndex (5,7,9),true,(14949/40000)⟩⟩, .regular ⟨.polynomial 66,[26, 220, 231, 2, 192],⟨areaIndex (2,5,9),true,(87327/500000)⟩⟩,
   .regular ⟨.polynomial 47,[225, 7, 224, 189, 154],⟨areaIndex (3,7,9),true,(5937/62500)⟩⟩, .regular ⟨.polynomial 48,[239, 34, 238, 13, 9],⟨areaIndex (0,3,4),true,(56017/200000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 9, 8, 2, 156],⟨areaIndex (0,5,9),true,(405237/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 212, 0, 214, 35],⟨areaIndex (0,5,8),true,(41443/250000)⟩⟩,
   .regular ⟨.polynomial 62,[31, 11, 234, 4, 158],⟨areaIndex (1,5,9),true,(136729/250000)⟩⟩, .regular ⟨.polynomial 50,[235, 214, 0, 16, 163],⟨areaIndex (1,5,8),true,(217813/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[232, 215, 6, 17, 164],⟨areaIndex (2,5,8),true,(66517/500000)⟩⟩, .regular ⟨.polynomial 13,[196, 216, 14, 218, 39],⟨areaIndex (3,5,8),true,(17927/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(17927/100000)⟩, ⟨areaIndex (2,5,8),true,(66517/500000)⟩, ⟨areaIndex (1,5,8),true,(217813/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(136729/250000)⟩, ⟨areaIndex (0,5,8),true,(41443/250000)⟩, ⟨areaIndex (0,5,9),true,(405237/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(56017/200000)⟩, ⟨areaIndex (3,7,9),true,(5937/62500)⟩, ⟨areaIndex (2,5,9),true,(87327/500000)⟩,
   ⟨areaIndex (5,7,9),true,(14949/40000)⟩, ⟨areaIndex (4,5,9),true,(216707/500000)⟩, ⟨areaIndex (2,5,7),true,(452971/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[31, 217, 10, 219, 40],⟨areaIndex (4,5,8),true,(121179/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 221, 230, 11, 41],⟨areaIndex (2,4,9),true,(23533/200000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 247, 219, 32, 11, 248, 216],⟨areaIndex (7,8,9),true,(47167/250000)⟩⟩, .regular ⟨.polynomial 68,[15, 7, 237, 29, 38, 54, 214],⟨areaIndex (0,2,8),true,(146881/500000)⟩⟩,
   .regular ⟨.polynomial 21,[261, 4, 250, 242, 30, 232, 219],⟨areaIndex (1,4,8),true,(61947/500000)⟩⟩, .regular ⟨.polynomial 22,[257, 5, 251, 239, 1, 233, 220],⟨areaIndex (2,4,8),true,(45849/200000)⟩⟩,
   .regular ⟨.polynomial 63,[240, 226, 14, 233, 238, 37, 172],⟨areaIndex (2,4,7),true,(68337/500000)⟩⟩, .regular ⟨.polynomial 69,[22, 2, 10, 27, 53, 6, 218],⟨areaIndex (4,8,9),true,(112313/500000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 225, 28, 13, 254, 23, 45],⟨areaIndex (0,3,8),true,(120971/500000)⟩⟩, .regular ⟨.polynomial 57,[21, 18, 247, 238, 44, 16, 171],⟨areaIndex (1,7,9),true,(34833/100000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 46, 229],⟨areaIndex (0,5,7),true,(5701/12500)⟩⟩, .regular ⟨.polynomial 59,[248, 1, 18],⟨areaIndex (1,3,9),true,(268161/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(268161/500000)⟩, ⟨areaIndex (0,5,7),true,(5701/12500)⟩, ⟨areaIndex (1,7,9),true,(34833/100000)⟩,
   ⟨areaIndex (0,3,8),true,(120971/500000)⟩, ⟨areaIndex (4,8,9),true,(112313/500000)⟩, ⟨areaIndex (2,4,7),true,(68337/500000)⟩,
   ⟨areaIndex (2,4,8),true,(45849/200000)⟩, ⟨areaIndex (1,4,8),true,(61947/500000)⟩, ⟨areaIndex (0,2,8),true,(146881/500000)⟩,
   ⟨areaIndex (7,8,9),true,(47167/250000)⟩, ⟨areaIndex (2,4,9),true,(23533/200000)⟩, ⟨areaIndex (4,5,8),true,(121179/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[7, 14, 11],⟨areaIndex (1,4,5),true,(231443/500000)⟩⟩, .regular ⟨.polynomial 29,[246, 6, 240],⟨areaIndex (2,3,4),true,(161337/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 15, 13],⟨areaIndex (2,4,5),true,(241729/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 47, 234],⟨areaIndex (2,5,7),true,(454551/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[243, 23, 236],⟨areaIndex (3,4,9),true,(8781/31250)⟩⟩, .regular ⟨.polynomial 32,[16, 9, 234],⟨areaIndex (4,5,9),true,(87761/200000)⟩⟩,
   .regular ⟨.polynomial 33,[237, 235, 15],⟨areaIndex (5,7,9),true,(93667/250000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(119829/200000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [11, 38] ⟨areaIndex (0,7,8),true,(12501/62500)⟩, .regular ⟨.polynomial 37,[33],⟨areaIndex (1,2,5),true,(521591/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (2,4,5),false,(338663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[237, 22, 27, 269, 281, 262, 261],⟨areaIndex (1,3,8),true,(3353/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(3353/10000)⟩, ⟨areaIndex (2,4,5),false,(338663/500000)⟩, ⟨areaIndex (1,2,5),true,(521591/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12501/62500)⟩, ⟨areaIndex (4,5,9),false,(119829/200000)⟩, ⟨areaIndex (5,7,9),true,(93667/250000)⟩,
   ⟨areaIndex (4,5,9),true,(87761/200000)⟩, ⟨areaIndex (3,4,9),true,(8781/31250)⟩, ⟨areaIndex (2,5,7),true,(454551/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(241729/500000)⟩, ⟨areaIndex (2,3,4),true,(161337/500000)⟩, ⟨areaIndex (1,4,5),true,(231443/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[238, 23, 28, 270, 277, 10, 258],⟨areaIndex (2,3,8),true,(224239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[239, 24, 29, 271, 50, 18, 9],⟨areaIndex (2,7,8),true,(58013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[238, 259, 263, 50, 13, 11, 254],⟨areaIndex (4,5,7),true,(19489/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[239, 260, 264, 51, 22, 21, 47],⟨areaIndex (4,7,8),true,(70331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[240, 261, 265, 52, 31, 36, 194],⟨areaIndex (5,7,9),false,(479481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[240, 29, 31, 5, 269, 261, 37],⟨areaIndex (2,8,9),true,(2413/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[239, 29, 32, 25, 267, 257, 227],⟨areaIndex (3,7,8),true,(115037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[240, 30, 33, 26, 19, 14, 46],⟨areaIndex (3,8,9),true,(40807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[241, 31, 34, 27, 22, 252, 13],⟨areaIndex (7,8,9),true,(95891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[195, 33, 34, 8, 292, 291, 289],⟨areaIndex (0,1,8),true,(53659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[200, 15, 41, 231, 46, 12, 274],⟨areaIndex (1,2,7),true,(174363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[201, 252, 3, 35, 269, 43],⟨areaIndex (2,5,8),true,(33259/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33259/250000)⟩, ⟨areaIndex (1,2,7),true,(174363/500000)⟩, ⟨areaIndex (0,1,8),true,(53659/500000)⟩,
   ⟨areaIndex (7,8,9),true,(95891/500000)⟩, ⟨areaIndex (3,8,9),true,(40807/100000)⟩, ⟨areaIndex (3,7,8),true,(115037/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(2413/20000)⟩, ⟨areaIndex (5,7,9),false,(479481/1000000)⟩, ⟨areaIndex (4,7,8),true,(70331/500000)⟩,
   ⟨areaIndex (4,5,7),true,(19489/100000)⟩, ⟨areaIndex (2,7,8),true,(58013/250000)⟩, ⟨areaIndex (2,3,8),true,(224239/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[7, 3, 253, 255, 25, 41],⟨areaIndex (0,5,8),true,(8353/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[8, 4, 254, 256, 14, 30, 35],⟨areaIndex (2,4,8),false,(365247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[9, 5, 255, 257, 266, 265, 21],⟨areaIndex (3,4,8),true,(64731/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 6, 256, 258, 236, 54],⟨areaIndex (3,5,8),true,(179689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[11, 7, 257, 259, 13, 22],⟨areaIndex (4,5,8),true,(122911/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 260],⟨areaIndex (3,5,9),true,(714887/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 5, 2],⟨areaIndex (0,3,5),true,(588691/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 22, 262],⟨areaIndex (0,5,7),true,(115019/250000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 281, 277],⟨areaIndex (1,2,3),true,(267363/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 19, 264],⟨areaIndex (2,5,7),true,(57261/125000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 38, 263],⟨areaIndex (4,5,9),true,(440537/1000000)⟩⟩, .regular ⟨.polynomial 2,[266, 264, 14],⟨areaIndex (5,7,9),true,(188891/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(188891/500000)⟩, ⟨areaIndex (4,5,9),true,(440537/1000000)⟩, ⟨areaIndex (2,5,7),true,(57261/125000)⟩,
   ⟨areaIndex (1,2,3),true,(267363/500000)⟩, ⟨areaIndex (0,5,7),true,(115019/250000)⟩, ⟨areaIndex (0,3,5),true,(588691/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(714887/1000000)⟩, ⟨areaIndex (4,5,8),true,(122911/1000000)⟩, ⟨areaIndex (3,5,8),true,(179689/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64731/500000)⟩, ⟨areaIndex (2,4,8),false,(365247/1000000)⟩, ⟨areaIndex (0,5,8),true,(8353/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 66,[26, 277, 288, 2, 249],⟨areaIndex (2,5,9),true,(3587/20000)⟩⟩, .regular ⟨.polynomial 70,[301, 10, 295, 35, 11],⟨areaIndex (0,3,4),true,(56387/200000)⟩⟩,
   .regular ⟨.polynomial 71,[306, 284, 7, 28, 261],⟨areaIndex (0,2,5),true,(4803/12500)⟩⟩, .regular ⟨.polynomial 49,[0, 9, 8, 2, 213],⟨areaIndex (0,5,9),true,(419261/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 269, 0, 271, 23],⟨areaIndex (0,5,8),true,(34111/200000)⟩⟩, .regular ⟨.polynomial 62,[31, 11, 291, 4, 215],⟨areaIndex (1,5,9),true,(283597/500000)⟩⟩,
   .regular ⟨.polynomial 50,[292, 271, 0, 14, 220],⟨areaIndex (1,5,8),true,(222739/1000000)⟩⟩, .regular ⟨.polynomial 12,[289, 272, 6, 15, 221],⟨areaIndex (2,5,8),true,(134201/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[253, 273, 14, 275, 27],⟨areaIndex (3,5,8),true,(179691/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 274, 10, 276, 28],⟨areaIndex (4,5,8),true,(123247/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 278, 287, 11, 29],⟨areaIndex (2,4,9),true,(120233/1000000)⟩⟩, .regular ⟨.polynomial 21,[316, 2, 305, 297, 25, 287, 274],⟨areaIndex (1,4,8),true,(123981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(123981/1000000)⟩, ⟨areaIndex (2,4,9),true,(120233/1000000)⟩, ⟨areaIndex (4,5,8),true,(123247/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(179691/1000000)⟩, ⟨areaIndex (2,5,8),true,(134201/1000000)⟩, ⟨areaIndex (1,5,8),true,(222739/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(283597/500000)⟩, ⟨areaIndex (0,5,8),true,(34111/200000)⟩, ⟨areaIndex (0,5,9),true,(419261/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4803/12500)⟩, ⟨areaIndex (0,3,4),true,(56387/200000)⟩, ⟨areaIndex (2,5,9),true,(3587/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 63,[294, 280, 11, 287, 292, 33, 226],⟨areaIndex (2,4,7),true,(5499/40000)⟩⟩, .regular ⟨.polynomial 72,[16, 3, 295, 1, 39, 22, 272],⟨areaIndex (2,4,8),true,(233587/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 2, 8, 23, 50, 4, 273],⟨areaIndex (4,8,9),true,(230427/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 280, 24, 11, 309, 21, 43],⟨areaIndex (0,3,8),true,(6133/25000)⟩⟩,
   .regular ⟨.polynomial 73,[303, 16, 291, 10, 301, 17, 230],⟨areaIndex (1,4,7),true,(147529/500000)⟩⟩, .regular ⟨.polynomial 74,[0, 282, 37, 11, 5, 17, 45],⟨areaIndex (1,7,8),true,(128567/500000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 18, 304, 295, 44, 73, 228],⟨areaIndex (1,7,9),true,(71657/200000)⟩⟩, .regular ⟨.polynomial 75,[320, 284, 24, 37, 16, 35, 229],⟨areaIndex (0,8,9),true,(309989/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 47, 287],⟨areaIndex (0,5,7),true,(463571/1000000)⟩⟩, .regular ⟨.polynomial 59,[306, 2, 76],⟨areaIndex (1,3,9),true,(546277/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 15, 12],⟨areaIndex (1,4,5),true,(469967/1000000)⟩⟩, .regular ⟨.polynomial 29,[304, 10, 298],⟨areaIndex (2,3,4),true,(12939/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12939/40000)⟩, ⟨areaIndex (1,4,5),true,(469967/1000000)⟩, ⟨areaIndex (1,3,9),true,(546277/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(463571/1000000)⟩, ⟨areaIndex (0,8,9),true,(309989/1000000)⟩, ⟨areaIndex (1,7,9),true,(71657/200000)⟩,
   ⟨areaIndex (1,7,8),true,(128567/500000)⟩, ⟨areaIndex (1,4,7),true,(147529/500000)⟩, ⟨areaIndex (0,3,8),true,(6133/25000)⟩,
   ⟨areaIndex (4,8,9),true,(230427/1000000)⟩, ⟨areaIndex (2,4,8),true,(233587/1000000)⟩, ⟨areaIndex (2,4,7),true,(5499/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[10, 16, 14],⟨areaIndex (2,4,5),true,(98207/200000)⟩⟩, .regular ⟨.polynomial 31,[17, 47, 292],⟨areaIndex (2,5,7),true,(459253/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 11, 291],⟨areaIndex (4,5,9),true,(223337/500000)⟩⟩, .regular ⟨.polynomial 37,[30],⟨areaIndex (1,2,5),true,(267363/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (2,4,5),false,(27061/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[291, 19, 24, 323, 335, 316, 315],⟨areaIndex (1,3,8),true,(10523/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[292, 20, 25, 324, 331, 6, 312],⟨areaIndex (2,3,8),true,(112467/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[291, 312, 316, 44, 8, 6, 307],⟨areaIndex (4,5,7),true,(98427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[292, 313, 317, 45, 20, 18, 41],⟨areaIndex (4,7,8),true,(70711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[293, 314, 318, 46, 27, 32, 247],⟨areaIndex (5,7,9),false,(95227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[293, 25, 27, 4, 322, 314, 33],⟨areaIndex (2,8,9),true,(24473/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[293, 90, 16, 320, 49, 19, 15],⟨areaIndex (0,7,8),true,(51083/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(51083/250000)⟩, ⟨areaIndex (2,8,9),true,(24473/200000)⟩, ⟨areaIndex (5,7,9),false,(95227/200000)⟩,
   ⟨areaIndex (4,7,8),true,(70711/500000)⟩, ⟨areaIndex (4,5,7),true,(98427/500000)⟩, ⟨areaIndex (2,3,8),true,(112467/250000)⟩,
   ⟨areaIndex (1,3,8),true,(10523/31250)⟩, ⟨areaIndex (2,4,5),false,(27061/40000)⟩, ⟨areaIndex (1,2,5),true,(267363/500000)⟩,
   ⟨areaIndex (4,5,9),true,(223337/500000)⟩, ⟨areaIndex (2,5,7),true,(459253/1000000)⟩, ⟨areaIndex (2,4,5),true,(98207/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[293, 26, 29, 24, 49, 23, 10],⟨areaIndex (2,7,8),true,(59099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[294, 27, 30, 25, 322, 312, 282],⟨areaIndex (3,7,8),true,(28763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[295, 28, 31, 26, 16, 69, 44],⟨areaIndex (3,8,9),true,(205381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[296, 29, 32, 27, 20, 307, 39],⟨areaIndex (7,8,9),true,(195031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[250, 31, 32, 9, 347, 346, 344],⟨areaIndex (0,1,8),true,(26861/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[255, 41, 96, 286, 44, 13, 329],⟨areaIndex (1,2,7),true,(358311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[256, 307, 3, 33, 328, 36],⟨areaIndex (1,5,8),true,(11137/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 3, 308, 310, 22, 39],⟨areaIndex (0,5,8),true,(172437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[10, 4, 309, 311, 15, 31, 33],⟨areaIndex (2,4,8),false,(90477/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 5, 310, 312, 321, 320, 76],⟨areaIndex (3,4,8),true,(129719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 6, 311, 313, 291, 52],⟨areaIndex (3,5,8),true,(90477/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 7, 312, 314, 15, 20],⟨areaIndex (4,5,8),true,(25139/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(25139/200000)⟩, ⟨areaIndex (3,5,8),true,(90477/500000)⟩, ⟨areaIndex (3,4,8),true,(129719/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(90477/250000)⟩, ⟨areaIndex (0,5,8),true,(172437/1000000)⟩, ⟨areaIndex (1,5,8),true,(11137/50000)⟩,
   ⟨areaIndex (1,2,7),true,(358311/1000000)⟩, ⟨areaIndex (0,1,8),true,(26861/250000)⟩, ⟨areaIndex (7,8,9),true,(195031/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(205381/500000)⟩, ⟨areaIndex (3,7,8),true,(28763/250000)⟩, ⟨areaIndex (2,7,8),true,(59099/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[10, 315],⟨areaIndex (3,5,9),true,(357451/500000)⟩⟩, .regular ⟨.polynomial 41,[33, 5, 2],⟨areaIndex (0,3,5),true,(598711/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 14, 317],⟨areaIndex (0,5,7),true,(469769/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 336, 332],⟨areaIndex (1,2,3),true,(544311/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[9, 34, 319],⟨areaIndex (1,5,7),true,(286437/500000)⟩⟩, .regular ⟨.polynomial 43,[45, 16, 320],⟨areaIndex (2,5,7),true,(463597/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 39, 319],⟨areaIndex (4,5,9),true,(224561/500000)⟩⟩, .regular ⟨.polynomial 2,[322, 320, 15],⟨areaIndex (5,7,9),true,(381031/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 333, 344, 2, 305],⟨areaIndex (2,5,9),true,(182763/1000000)⟩⟩, .regular ⟨.polynomial 47,[338, 8, 337, 302, 267],⟨areaIndex (3,7,9),true,(47497/500000)⟩⟩,
   .regular ⟨.polynomial 70,[358, 12, 352, 34, 13],⟨areaIndex (0,3,4),true,(142571/500000)⟩⟩, .regular ⟨.polynomial 71,[363, 341, 9, 31, 318],⟨areaIndex (0,2,5),true,(19873/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(19873/50000)⟩, ⟨areaIndex (0,3,4),true,(142571/500000)⟩, ⟨areaIndex (3,7,9),true,(47497/500000)⟩,
   ⟨areaIndex (2,5,9),true,(182763/1000000)⟩, ⟨areaIndex (5,7,9),true,(381031/1000000)⟩, ⟨areaIndex (4,5,9),true,(224561/500000)⟩,
   ⟨areaIndex (2,5,7),true,(463597/1000000)⟩, ⟨areaIndex (1,5,7),true,(286437/500000)⟩, ⟨areaIndex (1,2,3),true,(544311/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(469769/1000000)⟩, ⟨areaIndex (0,3,5),true,(598711/1000000)⟩, ⟨areaIndex (3,5,9),true,(357451/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[0, 11, 10, 3, 270],⟨areaIndex (0,5,9),true,(433921/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 326, 0, 328, 27],⟨areaIndex (0,5,8),true,(176511/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[34, 13, 348, 5, 272],⟨areaIndex (1,5,9),true,(23221/40000)⟩⟩, .regular ⟨.polynomial 50,[349, 328, 0, 16, 277],⟨areaIndex (1,5,8),true,(45343/200000)⟩⟩,
   .regular ⟨.polynomial 12,[346, 329, 7, 17, 278],⟨areaIndex (2,5,8),true,(67637/500000)⟩⟩, .regular ⟨.polynomial 13,[310, 330, 16, 332, 31],⟨areaIndex (3,5,8),true,(45239/250000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 331, 11, 333, 32],⟨areaIndex (4,5,8),true,(126173/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 335, 344, 12, 33],⟨areaIndex (2,4,9),true,(123421/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[344, 49, 13, 353, 99, 15, 282],⟨areaIndex (1,4,7),true,(299899/1000000)⟩⟩, .regular ⟨.polynomial 63,[351, 337, 12, 344, 349, 37, 283],⟨areaIndex (2,4,7),true,(13811/100000)⟩⟩,
   .regular ⟨.polynomial 78,[376, 3, 356, 364, 374, 24, 333],⟨areaIndex (1,4,8),true,(62219/500000)⟩⟩, .regular ⟨.polynomial 72,[19, 4, 353, 0, 43, 25, 330],⟨areaIndex (2,4,8),true,(238609/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(238609/1000000)⟩, ⟨areaIndex (1,4,8),true,(62219/500000)⟩, ⟨areaIndex (2,4,7),true,(13811/100000)⟩,
   ⟨areaIndex (1,4,7),true,(299899/1000000)⟩, ⟨areaIndex (2,4,9),true,(123421/1000000)⟩, ⟨areaIndex (4,5,8),true,(126173/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(45239/250000)⟩, ⟨areaIndex (2,5,8),true,(67637/500000)⟩, ⟨areaIndex (1,5,8),true,(45343/200000)⟩,
   ⟨areaIndex (1,5,9),true,(23221/40000)⟩, ⟨areaIndex (0,5,8),true,(176511/1000000)⟩, ⟨areaIndex (0,5,9),true,(433921/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 69,[23, 1, 9, 26, 50, 5, 331],⟨areaIndex (4,8,9),true,(117753/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 338, 27, 12, 367, 24, 101],⟨areaIndex (0,3,8),true,(124587/500000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 339, 41, 11, 3, 18, 102],⟨areaIndex (1,7,8),true,(131357/500000)⟩⟩, .regular ⟨.polynomial 57,[23, 19, 361, 352, 47, 17, 285],⟨areaIndex (1,7,9),true,(365603/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[377, 341, 26, 41, 16, 37, 286],⟨areaIndex (0,8,9),true,(159791/500000)⟩⟩, .regular ⟨.polynomial 65,[15, 41, 344],⟨areaIndex (0,5,7),true,(473843/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[363, 2, 20],⟨areaIndex (1,3,9),true,(553597/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 15, 12],⟨areaIndex (1,4,5),true,(238663/500000)⟩⟩,
   .regular ⟨.polynomial 79,[16, 5, 347],⟨areaIndex (1,5,7),true,(582429/1000000)⟩⟩, .regular ⟨.polynomial 29,[362, 11, 356],⟨areaIndex (2,3,4),true,(32411/100000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 17, 15],⟨areaIndex (2,4,5),true,(62507/125000)⟩⟩, .regular ⟨.polynomial 31,[18, 46, 350],⟨areaIndex (2,5,7),true,(46467/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(46467/100000)⟩, ⟨areaIndex (2,4,5),true,(62507/125000)⟩, ⟨areaIndex (2,3,4),true,(32411/100000)⟩,
   ⟨areaIndex (1,5,7),true,(582429/1000000)⟩, ⟨areaIndex (1,4,5),true,(238663/500000)⟩, ⟨areaIndex (1,3,9),true,(553597/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(473843/1000000)⟩, ⟨areaIndex (0,8,9),true,(159791/500000)⟩, ⟨areaIndex (1,7,9),true,(365603/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(131357/500000)⟩, ⟨areaIndex (0,3,8),true,(124587/500000)⟩, ⟨areaIndex (4,8,9),true,(117753/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[359, 26, 352],⟨areaIndex (3,4,9),true,(140497/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 12, 350],⟨areaIndex (4,5,9),true,(454679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (4,5,9),false,(599143/1000000)⟩⟩, .regular ⟨.polynomial 37,[35],⟨areaIndex (1,2,5),true,(544311/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(67589/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[351, 22, 27, 383, 395, 376, 375],⟨areaIndex (1,3,8),true,(84631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[350, 371, 375, 48, 10, 7, 366],⟨areaIndex (4,5,7),true,(199049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[351, 372, 376, 49, 20, 19, 45],⟨areaIndex (4,7,8),true,(2226/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[352, 373, 377, 50, 29, 35, 306],⟨areaIndex (5,7,9),false,(473891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[352, 27, 29, 3, 381, 373, 36],⟨areaIndex (2,8,9),true,(15461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[352, 36, 18, 379, 53, 20, 17],⟨areaIndex (0,7,8),true,(5227/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[352, 28, 31, 24, 43, 13, 377],⟨areaIndex (2,3,8),true,(90531/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(90531/200000)⟩, ⟨areaIndex (0,7,8),true,(5227/25000)⟩, ⟨areaIndex (2,8,9),true,(15461/125000)⟩,
   ⟨areaIndex (5,7,9),false,(473891/1000000)⟩, ⟨areaIndex (4,7,8),true,(2226/15625)⟩, ⟨areaIndex (4,5,7),true,(199049/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(84631/250000)⟩, ⟨areaIndex (2,4,5),false,(67589/100000)⟩, ⟨areaIndex (1,2,5),true,(544311/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(599143/1000000)⟩, ⟨areaIndex (4,5,9),true,(454679/1000000)⟩, ⟨areaIndex (3,4,9),true,(140497/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[353, 29, 32, 25, 54, 26, 12],⟨areaIndex (2,7,8),true,(240767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[354, 30, 33, 26, 382, 372, 342],⟨areaIndex (3,7,8),true,(115133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[355, 31, 34, 27, 19, 13, 49],⟨areaIndex (3,8,9),true,(206807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[356, 32, 35, 28, 23, 367, 43],⟨areaIndex (7,8,9),true,(198383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[310, 34, 35, 4, 407, 406, 404],⟨areaIndex (0,1,8),true,(107559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[315, 45, 43, 346, 49, 13, 389],⟨areaIndex (1,2,7),true,(91483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 2, 367, 369, 24, 41],⟨areaIndex (0,5,8),true,(89073/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,3, true⟩,[10, 3, 368, 370, 362, 388, 24],⟨areaIndex (1,3,8),false,(5933/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[11, 4, 369, 371, 23, 41],⟨areaIndex (1,5,8),true,(228227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[12, 5, 370, 372, 16, 35, 37],⟨areaIndex (2,4,8),false,(179641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[13, 6, 371, 373, 382, 381, 21],⟨areaIndex (3,4,8),true,(129893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[14, 7, 372, 374, 352, 58],⟨areaIndex (3,5,8),true,(181813/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(181813/1000000)⟩, ⟨areaIndex (3,4,8),true,(129893/1000000)⟩, ⟨areaIndex (2,4,8),false,(179641/500000)⟩,
   ⟨areaIndex (1,5,8),true,(228227/1000000)⟩, ⟨areaIndex (1,3,8),false,(5933/12500)⟩, ⟨areaIndex (0,5,8),true,(89073/500000)⟩,
   ⟨areaIndex (1,2,7),true,(91483/250000)⟩, ⟨areaIndex (0,1,8),true,(107559/1000000)⟩, ⟨areaIndex (7,8,9),true,(198383/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(206807/500000)⟩, ⟨areaIndex (3,7,8),true,(115133/1000000)⟩, ⟨areaIndex (2,7,8),true,(240767/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[15, 8, 373, 375, 17, 22],⟨areaIndex (4,5,8),true,(32073/250000)⟩⟩, .regular ⟨.polynomial 0,[11, 376],⟨areaIndex (3,5,9),true,(714983/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 7, 2],⟨areaIndex (0,3,5),true,(609133/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 16, 378],⟨areaIndex (0,5,7),true,(240113/500000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 397, 393],⟨areaIndex (1,2,3),true,(137983/250000)⟩⟩, .regular ⟨.polynomial 76,[8, 38, 380],⟨areaIndex (1,5,7),true,(583941/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 17, 381],⟨areaIndex (2,5,7),true,(469041/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 42, 380],⟨areaIndex (4,5,9),true,(228399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[383, 381, 16],⟨areaIndex (5,7,9),true,(384383/1000000)⟩⟩, .regular ⟨.polynomial 66,[29, 394, 405, 2, 366],⟨areaIndex (2,5,9),true,(37103/200000)⟩⟩,
   .regular ⟨.polynomial 47,[399, 8, 398, 363, 328],⟨areaIndex (3,7,9),true,(47501/500000)⟩⟩, .regular ⟨.polynomial 70,[419, 12, 413, 37, 13],⟨areaIndex (0,3,4),true,(17979/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(17979/62500)⟩, ⟨areaIndex (3,7,9),true,(47501/500000)⟩, ⟨areaIndex (2,5,9),true,(37103/200000)⟩,
   ⟨areaIndex (5,7,9),true,(384383/1000000)⟩, ⟨areaIndex (4,5,9),true,(228399/500000)⟩, ⟨areaIndex (2,5,7),true,(469041/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(583941/1000000)⟩, ⟨areaIndex (1,2,3),true,(137983/250000)⟩, ⟨areaIndex (0,5,7),true,(240113/500000)⟩,
   ⟨areaIndex (0,3,5),true,(609133/1000000)⟩, ⟨areaIndex (3,5,9),true,(714983/1000000)⟩, ⟨areaIndex (4,5,8),true,(32073/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 71,[424, 402, 9, 32, 379],⟨areaIndex (0,2,5),true,(81797/200000)⟩⟩, .regular ⟨.polynomial 49,[0, 11, 10, 3, 331],⟨areaIndex (0,5,9),true,(44699/100000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 387, 0, 389, 29],⟨areaIndex (0,5,8),true,(181963/1000000)⟩⟩, .regular ⟨.polynomial 62,[35, 13, 409, 5, 333],⟨areaIndex (1,5,9),true,(147631/250000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 389, 0, 391, 31],⟨areaIndex (1,5,8),true,(115243/500000)⟩⟩, .regular ⟨.polynomial 12,[407, 390, 7, 17, 339],⟨areaIndex (2,5,8),true,(136109/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[371, 391, 16, 393, 33],⟨areaIndex (3,5,8),true,(181829/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 392, 11, 394, 34],⟨areaIndex (4,5,8),true,(32177/250000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 396, 405, 12, 35],⟨areaIndex (2,4,9),true,(31513/250000)⟩⟩, .regular ⟨.polynomial 77,[405, 53, 13, 414, 44, 15, 343],⟨areaIndex (1,4,7),true,(305623/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[437, 3, 42, 56, 434, 34, 26],⟨areaIndex (0,2,5),true,(410069/1000000)⟩⟩, .regular ⟨.polynomial 63,[413, 399, 13, 406, 411, 40, 345],⟨areaIndex (2,4,7),true,(27739/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27739/200000)⟩, ⟨areaIndex (0,2,5),true,(410069/1000000)⟩, ⟨areaIndex (1,4,7),true,(305623/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(31513/250000)⟩, ⟨areaIndex (4,5,8),true,(32177/250000)⟩, ⟨areaIndex (3,5,8),true,(181829/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(136109/1000000)⟩, ⟨areaIndex (1,5,8),true,(115243/500000)⟩, ⟨areaIndex (1,5,9),true,(147631/250000)⟩,
   ⟨areaIndex (0,5,8),true,(181963/1000000)⟩, ⟨areaIndex (0,5,9),true,(44699/100000)⟩, ⟨areaIndex (0,2,5),true,(81797/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 78,[438, 4, 418, 426, 436, 25, 395],⟨areaIndex (1,4,8),true,(25001/200000)⟩⟩, .regular ⟨.polynomial 72,[20, 5, 415, 0, 45, 26, 392],⟨areaIndex (2,4,8),true,(242797/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[24, 1, 10, 27, 55, 6, 393],⟨areaIndex (4,8,9),true,(239689/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 400, 28, 13, 429, 25, 48],⟨areaIndex (0,3,8),true,(252539/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 401, 44, 12, 3, 19, 49],⟨areaIndex (1,7,8),true,(268051/1000000)⟩⟩, .regular ⟨.polynomial 57,[24, 20, 423, 414, 49, 18, 347],⟨areaIndex (1,7,9),true,(185927/500000)⟩⟩,
   .regular ⟨.polynomial 75,[439, 403, 27, 44, 7, 39, 348],⟨areaIndex (0,8,9),true,(82219/250000)⟩⟩, .regular ⟨.polynomial 65,[16, 44, 406],⟨areaIndex (0,5,7),true,(484043/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[425, 2, 21],⟨areaIndex (1,3,9),true,(34991/62500)⟩⟩, .regular ⟨.polynomial 28,[8, 16, 13],⟨areaIndex (1,4,5),true,(484199/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 5, 409],⟨areaIndex (1,5,7),true,(591537/1000000)⟩⟩, .regular ⟨.polynomial 29,[424, 11, 418],⟨areaIndex (2,3,4),true,(64939/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64939/200000)⟩, ⟨areaIndex (1,5,7),true,(591537/1000000)⟩, ⟨areaIndex (1,4,5),true,(484199/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(34991/62500)⟩, ⟨areaIndex (0,5,7),true,(484043/1000000)⟩, ⟨areaIndex (0,8,9),true,(82219/250000)⟩,
   ⟨areaIndex (1,7,9),true,(185927/500000)⟩, ⟨areaIndex (1,7,8),true,(268051/1000000)⟩, ⟨areaIndex (0,3,8),true,(252539/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(239689/1000000)⟩, ⟨areaIndex (2,4,8),true,(242797/1000000)⟩, ⟨areaIndex (1,4,8),true,(25001/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[10, 18, 16],⟨areaIndex (2,4,5),true,(253807/500000)⟩⟩, .regular ⟨.polynomial 31,[19, 48, 412],⟨areaIndex (2,5,7),true,(117469/250000)⟩⟩,
   .regular ⟨.polynomial 60,[421, 27, 414],⟨areaIndex (3,4,9),true,(140501/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 12, 412],⟨areaIndex (4,5,9),true,(461397/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (4,5,9),false,(119827/200000)⟩⟩, .regular ⟨.polynomial 37,[36],⟨areaIndex (1,2,5),true,(137983/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(135061/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[413, 23, 28, 445, 457, 438, 437],⟨areaIndex (1,3,8),true,(1063/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[412, 433, 437, 50, 10, 7, 428],⟨areaIndex (4,5,7),true,(200983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[413, 434, 438, 51, 20, 19, 46],⟨areaIndex (4,7,8),true,(143367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[414, 435, 439, 52, 30, 36, 368],⟨areaIndex (5,7,9),false,(236091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[414, 28, 30, 3, 443, 435, 37],⟨areaIndex (2,8,9),true,(62391/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(62391/500000)⟩, ⟨areaIndex (5,7,9),false,(236091/500000)⟩, ⟨areaIndex (4,7,8),true,(143367/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(200983/1000000)⟩, ⟨areaIndex (1,3,8),true,(1063/3125)⟩, ⟨areaIndex (2,4,5),false,(135061/200000)⟩,
   ⟨areaIndex (1,2,5),true,(137983/250000)⟩, ⟨areaIndex (4,5,9),false,(119827/200000)⟩, ⟨areaIndex (4,5,9),true,(461397/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(140501/500000)⟩, ⟨areaIndex (2,5,7),true,(117469/250000)⟩, ⟨areaIndex (2,4,5),true,(253807/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[414, 37, 18, 441, 55, 20, 17],⟨areaIndex (0,7,8),true,(213383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[414, 29, 32, 24, 44, 13, 439],⟨areaIndex (2,3,8),true,(455723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[415, 30, 33, 25, 56, 26, 12],⟨areaIndex (2,7,8),true,(61173/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[416, 31, 34, 26, 444, 434, 404],⟨areaIndex (3,7,8),true,(57617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[417, 32, 35, 27, 19, 13, 50],⟨areaIndex (3,8,9),true,(52031/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[418, 33, 36, 28, 23, 429, 44],⟨areaIndex (7,8,9),true,(201501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[372, 35, 36, 4, 469, 468, 466],⟨areaIndex (0,1,8),true,(107649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[377, 46, 44, 408, 50, 13, 451],⟨areaIndex (1,2,7),true,(149/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[378, 429, 3, 37, 446, 46],⟨areaIndex (2,5,8),true,(136113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 3, 430, 432, 25, 43],⟨areaIndex (0,5,8),true,(91687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,3, true⟩,[11, 4, 431, 433, 425, 451, 25],⟨areaIndex (1,3,8),false,(235771/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[12, 5, 432, 434, 24, 43],⟨areaIndex (1,5,8),true,(14551/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(14551/62500)⟩, ⟨areaIndex (1,3,8),false,(235771/500000)⟩, ⟨areaIndex (0,5,8),true,(91687/500000)⟩,
   ⟨areaIndex (2,5,8),true,(136113/1000000)⟩, ⟨areaIndex (1,2,7),true,(149/400)⟩, ⟨areaIndex (0,1,8),true,(107649/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(201501/1000000)⟩, ⟨areaIndex (3,8,9),true,(52031/125000)⟩, ⟨areaIndex (3,7,8),true,(57617/500000)⟩,
   ⟨areaIndex (2,7,8),true,(61173/250000)⟩, ⟨areaIndex (2,3,8),true,(455723/1000000)⟩, ⟨areaIndex (0,7,8),true,(213383/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[13, 6, 433, 435, 17, 36, 39],⟨areaIndex (2,4,8),false,(89287/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[14, 7, 434, 436, 445, 444, 22],⟨areaIndex (3,4,8),true,(32507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 8, 435, 437, 415, 60],⟨areaIndex (3,5,8),true,(182487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[16, 9, 436, 438, 18, 23],⟨areaIndex (4,5,8),true,(130461/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 439],⟨areaIndex (3,5,9),true,(178771/250000)⟩⟩, .regular ⟨.polynomial 41,[37, 7, 2],⟨areaIndex (0,3,5),true,(773/1250)⟩⟩,
   .regular ⟨.polynomial 42,[8, 17, 441],⟨areaIndex (0,5,7),true,(489757/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 460, 456],⟨areaIndex (1,2,3),true,(1117/2000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 39, 443],⟨areaIndex (1,5,7),true,(593867/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 18, 444],⟨areaIndex (2,5,7),true,(94761/200000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 43, 443],⟨areaIndex (4,5,9),true,(9263/20000)⟩⟩, .regular ⟨.polynomial 2,[446, 444, 17],⟨areaIndex (5,7,9),true,(387501/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(387501/1000000)⟩, ⟨areaIndex (4,5,9),true,(9263/20000)⟩, ⟨areaIndex (2,5,7),true,(94761/200000)⟩,
   ⟨areaIndex (1,5,7),true,(593867/1000000)⟩, ⟨areaIndex (1,2,3),true,(1117/2000)⟩, ⟨areaIndex (0,5,7),true,(489757/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(773/1250)⟩, ⟨areaIndex (3,5,9),true,(178771/250000)⟩, ⟨areaIndex (4,5,8),true,(130461/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(182487/1000000)⟩, ⟨areaIndex (3,4,8),true,(32507/250000)⟩, ⟨areaIndex (2,4,8),false,(89287/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 66,[30, 457, 468, 2, 429],⟨areaIndex (2,5,9),true,(93891/500000)⟩⟩, .regular ⟨.polynomial 47,[462, 8, 461, 426, 391],⟨areaIndex (3,7,9),true,(95013/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[482, 12, 476, 38, 13],⟨areaIndex (0,3,4),true,(72437/250000)⟩⟩, .regular ⟨.polynomial 71,[487, 465, 9, 33, 442],⟨areaIndex (0,2,5),true,(418839/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 11, 10, 3, 394],⟨areaIndex (0,5,9),true,(229123/500000)⟩⟩, .regular ⟨.polynomial 8,[10, 450, 0, 452, 30],⟨areaIndex (0,5,8),true,(46679/250000)⟩⟩,
   .regular ⟨.polynomial 62,[36, 13, 472, 5, 396],⟨areaIndex (1,5,9),true,(299283/500000)⟩⟩, .regular ⟨.polynomial 9,[10, 452, 0, 454, 32],⟨areaIndex (1,5,8),true,(234859/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[470, 453, 7, 17, 402],⟨areaIndex (2,5,8),true,(136793/1000000)⟩⟩, .regular ⟨.polynomial 13,[434, 454, 16, 456, 34],⟨areaIndex (3,5,8),true,(182507/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 455, 11, 457, 35],⟨areaIndex (4,5,8),true,(65403/500000)⟩⟩, .regular ⟨.polynomial 67,[10, 459, 468, 12, 36],⟨areaIndex (2,4,9),true,(64103/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(64103/500000)⟩, ⟨areaIndex (4,5,8),true,(65403/500000)⟩, ⟨areaIndex (3,5,8),true,(182507/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(136793/1000000)⟩, ⟨areaIndex (1,5,8),true,(234859/1000000)⟩, ⟨areaIndex (1,5,9),true,(299283/500000)⟩,
   ⟨areaIndex (0,5,8),true,(46679/250000)⟩, ⟨areaIndex (0,5,9),true,(229123/500000)⟩, ⟨areaIndex (0,2,5),true,(418839/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(72437/250000)⟩, ⟨areaIndex (3,7,9),true,(95013/1000000)⟩, ⟨areaIndex (2,5,9),true,(93891/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 77,[468, 54, 13, 477, 45, 15, 406],⟨areaIndex (1,4,7),true,(310661/1000000)⟩⟩, .regular ⟨.polynomial 80,[500, 3, 43, 57, 497, 35, 26],⟨areaIndex (0,2,5),true,(421467/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[476, 462, 13, 469, 474, 41, 408],⟨areaIndex (2,4,7),true,(139191/1000000)⟩⟩, .regular ⟨.polynomial 78,[501, 4, 481, 489, 499, 25, 458],⟨areaIndex (1,4,8),true,(62737/500000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 5, 478, 0, 46, 26, 455],⟨areaIndex (2,4,8),true,(246283/1000000)⟩⟩, .regular ⟨.polynomial 69,[24, 1, 10, 27, 56, 6, 456],⟨areaIndex (4,8,9),true,(243177/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 463, 28, 13, 492, 25, 49],⟨areaIndex (0,3,8),true,(10217/40000)⟩⟩, .regular ⟨.polynomial 74,[6, 464, 45, 12, 3, 19, 50],⟨areaIndex (1,7,8),true,(54521/200000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 20, 486, 477, 50, 18, 410],⟨areaIndex (1,7,9),true,(188681/500000)⟩⟩, .regular ⟨.polynomial 75,[502, 466, 27, 45, 7, 40, 411],⟨areaIndex (0,8,9),true,(337307/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 45, 469],⟨areaIndex (0,5,7),true,(493099/1000000)⟩⟩, .regular ⟨.polynomial 59,[488, 2, 21],⟨areaIndex (1,3,9),true,(4523/8000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(4523/8000)⟩, ⟨areaIndex (0,5,7),true,(493099/1000000)⟩, ⟨areaIndex (0,8,9),true,(337307/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(188681/500000)⟩, ⟨areaIndex (1,7,8),true,(54521/200000)⟩, ⟨areaIndex (0,3,8),true,(10217/40000)⟩,
   ⟨areaIndex (4,8,9),true,(243177/1000000)⟩, ⟨areaIndex (2,4,8),true,(246283/1000000)⟩, ⟨areaIndex (1,4,8),true,(62737/500000)⟩,
   ⟨areaIndex (2,4,7),true,(139191/1000000)⟩, ⟨areaIndex (0,2,5),true,(421467/1000000)⟩, ⟨areaIndex (1,4,7),true,(310661/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 28,[8, 16, 13],⟨areaIndex (1,4,5),true,(491139/1000000)⟩⟩, .regular ⟨.polynomial 79,[17, 5, 472],⟨areaIndex (1,5,7),true,(37529/62500)⟩⟩,
   .regular ⟨.polynomial 29,[487, 11, 481],⟨areaIndex (2,3,4),true,(325191/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 18, 16],⟨areaIndex (2,4,5),true,(256941/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 49, 475],⟨areaIndex (2,5,7),true,(94897/200000)⟩⟩, .regular ⟨.polynomial 60,[484, 27, 477],⟨areaIndex (3,4,9),true,(281013/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 12, 475],⟨areaIndex (4,5,9),true,(466983/1000000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (4,5,9),false,(149781/250000)⟩⟩,
   .regular ⟨.polynomial 37,[36],⟨areaIndex (1,2,5),true,(1117/2000)⟩⟩, .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(674809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[476, 23, 28, 508, 520, 501, 500],⟨areaIndex (1,3,8),true,(341587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[475, 496, 500, 51, 10, 7, 491],⟨areaIndex (4,5,7),true,(202753/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(202753/1000000)⟩, ⟨areaIndex (1,3,8),true,(341587/1000000)⟩, ⟨areaIndex (2,4,5),false,(674809/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1117/2000)⟩, ⟨areaIndex (4,5,9),false,(149781/250000)⟩, ⟨areaIndex (4,5,9),true,(466983/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(281013/1000000)⟩, ⟨areaIndex (2,5,7),true,(94897/200000)⟩, ⟨areaIndex (2,4,5),true,(256941/500000)⟩,
   ⟨areaIndex (2,3,4),true,(325191/1000000)⟩, ⟨areaIndex (1,5,7),true,(37529/62500)⟩, ⟨areaIndex (1,4,5),true,(491139/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[476, 497, 501, 52, 29, 35, 430],⟨areaIndex (5,7,9),false,(470801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[476, 27, 29, 2, 505, 497, 36],⟨areaIndex (2,8,9),true,(125697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[476, 36, 17, 503, 55, 19, 16],⟨areaIndex (0,7,8),true,(27151/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[476, 28, 31, 23, 43, 12, 501],⟨areaIndex (2,3,8),true,(458359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[477, 29, 32, 24, 56, 25, 11],⟨areaIndex (2,7,8),true,(248103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[478, 30, 33, 25, 506, 496, 466],⟨areaIndex (3,7,8),true,(57659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[479, 31, 34, 26, 18, 12, 49],⟨areaIndex (3,8,9),true,(20927/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[480, 32, 35, 27, 22, 491, 43],⟨areaIndex (7,8,9),true,(51063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[434, 34, 35, 4, 531, 530, 528],⟨areaIndex (0,1,8),true,(107723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[439, 45, 43, 470, 49, 12, 513],⟨areaIndex (1,2,7),true,(7567/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[440, 491, 3, 36, 508, 45],⟨areaIndex (2,5,8),true,(68399/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[10, 3, 492, 494, 24, 42],⟨areaIndex (0,5,8),true,(46981/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(46981/250000)⟩, ⟨areaIndex (2,5,8),true,(68399/500000)⟩, ⟨areaIndex (1,2,7),true,(7567/20000)⟩,
   ⟨areaIndex (0,1,8),true,(107723/1000000)⟩, ⟨areaIndex (7,8,9),true,(51063/250000)⟩, ⟨areaIndex (3,8,9),true,(20927/50000)⟩,
   ⟨areaIndex (3,7,8),true,(57659/500000)⟩, ⟨areaIndex (2,7,8),true,(248103/1000000)⟩, ⟨areaIndex (2,3,8),true,(458359/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(27151/125000)⟩, ⟨areaIndex (2,8,9),true,(125697/1000000)⟩, ⟨areaIndex (5,7,9),false,(470801/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,1,3, true⟩,[11, 4, 493, 495, 487, 513, 24],⟨areaIndex (1,3,8),false,(46893/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[12, 5, 494, 496, 23, 42],⟨areaIndex (1,5,8),true,(236851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[13, 6, 495, 497, 16, 35, 38],⟨areaIndex (2,4,8),false,(355391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[14, 7, 496, 498, 507, 506, 21],⟨areaIndex (3,4,8),true,(130139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 8, 497, 499, 477, 59],⟨areaIndex (3,5,8),true,(183043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[16, 9, 498, 500, 17, 22],⟨areaIndex (4,5,8),true,(16537/125000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 501],⟨areaIndex (3,5,9),true,(22349/31250)⟩⟩, .regular ⟨.polynomial 41,[36, 7, 2],⟨areaIndex (0,3,5),true,(78299/125000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 17, 503],⟨areaIndex (0,5,7),true,(124533/250000)⟩⟩, .regular ⟨.polynomial 1,[11, 522, 518],⟨areaIndex (1,2,3),true,(11287/20000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 38, 505],⟨areaIndex (1,5,7),true,(75307/125000)⟩⟩, .regular ⟨.polynomial 43,[12, 18, 506],⟨areaIndex (2,5,7),true,(477901/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(477901/1000000)⟩, ⟨areaIndex (1,5,7),true,(75307/125000)⟩, ⟨areaIndex (1,2,3),true,(11287/20000)⟩,
   ⟨areaIndex (0,5,7),true,(124533/250000)⟩, ⟨areaIndex (0,3,5),true,(78299/125000)⟩, ⟨areaIndex (3,5,9),true,(22349/31250)⟩,
   ⟨areaIndex (4,5,8),true,(16537/125000)⟩, ⟨areaIndex (3,5,8),true,(183043/1000000)⟩, ⟨areaIndex (3,4,8),true,(130139/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(355391/1000000)⟩, ⟨areaIndex (1,5,8),true,(236851/1000000)⟩, ⟨areaIndex (1,3,8),false,(46893/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[6, 42, 505],⟨areaIndex (4,5,9),true,(468473/1000000)⟩⟩, .regular ⟨.polynomial 2,[508, 506, 17],⟨areaIndex (5,7,9),true,(97563/250000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 519, 530, 2, 491],⟨areaIndex (2,5,9),true,(94867/500000)⟩⟩, .regular ⟨.polynomial 47,[524, 8, 523, 488, 453],⟨areaIndex (3,7,9),true,(95021/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[544, 12, 538, 37, 13],⟨areaIndex (0,3,4),true,(145743/500000)⟩⟩, .regular ⟨.polynomial 71,[549, 527, 9, 32, 504],⟨areaIndex (0,2,5),true,(427449/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 11, 10, 3, 456],⟨areaIndex (0,5,9),true,(117019/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 512, 0, 514, 30],⟨areaIndex (0,5,8),true,(9543/50000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 13, 534, 5, 458],⟨areaIndex (1,5,9),true,(121099/200000)⟩⟩, .regular ⟨.polynomial 9,[10, 514, 0, 516, 32],⟨areaIndex (1,5,8),true,(238613/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[532, 515, 7, 17, 464],⟨areaIndex (2,5,8),true,(6869/50000)⟩⟩, .regular ⟨.polynomial 13,[496, 516, 16, 518, 34],⟨areaIndex (3,5,8),true,(183059/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(183059/1000000)⟩, ⟨areaIndex (2,5,8),true,(6869/50000)⟩, ⟨areaIndex (1,5,8),true,(238613/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(121099/200000)⟩, ⟨areaIndex (0,5,8),true,(9543/50000)⟩, ⟨areaIndex (0,5,9),true,(117019/250000)⟩,
   ⟨areaIndex (0,2,5),true,(427449/1000000)⟩, ⟨areaIndex (0,3,4),true,(145743/500000)⟩, ⟨areaIndex (3,7,9),true,(95021/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(94867/500000)⟩, ⟨areaIndex (5,7,9),true,(97563/250000)⟩, ⟨areaIndex (4,5,9),true,(468473/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 51,[36, 517, 11, 519, 35],⟨areaIndex (4,5,8),true,(132591/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 521, 530, 12, 36],⟨areaIndex (2,4,9),true,(130019/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[522, 16, 531, 541, 0, 539, 512],⟨areaIndex (2,4,7),true,(140181/1000000)⟩⟩, .regular ⟨.polynomial 80,[562, 3, 42, 56, 559, 35, 26],⟨areaIndex (0,2,5),true,(215711/500000)⟩⟩,
   .regular ⟨.polynomial 78,[562, 3, 542, 550, 560, 24, 519],⟨areaIndex (1,4,8),true,(7867/62500)⟩⟩, .regular ⟨.polynomial 56,[12, 522, 25, 10, 551, 22, 45],⟨areaIndex (0,3,8),true,(64483/250000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 16, 544, 535, 45, 14, 468],⟨areaIndex (1,7,9),true,(191133/500000)⟩⟩, .regular ⟨.polynomial 75,[560, 524, 23, 41, 3, 36, 469],⟨areaIndex (0,8,9),true,(172349/500000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 41, 527],⟨areaIndex (0,5,7),true,(125267/250000)⟩⟩, .regular ⟨.polynomial 59,[546, 2, 17],⟨areaIndex (1,3,9),true,(570287/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[543, 7, 537],⟨areaIndex (2,3,4),true,(326181/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 42, 530],⟨areaIndex (2,5,7),true,(478483/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(478483/1000000)⟩, ⟨areaIndex (2,3,4),true,(326181/1000000)⟩, ⟨areaIndex (1,3,9),true,(570287/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(125267/250000)⟩, ⟨areaIndex (0,8,9),true,(172349/500000)⟩, ⟨areaIndex (1,7,9),true,(191133/500000)⟩,
   ⟨areaIndex (0,3,8),true,(64483/250000)⟩, ⟨areaIndex (1,4,8),true,(7867/62500)⟩, ⟨areaIndex (0,2,5),true,(215711/500000)⟩,
   ⟨areaIndex (2,4,7),true,(140181/1000000)⟩, ⟨areaIndex (2,4,9),true,(130019/1000000)⟩, ⟨areaIndex (4,5,8),true,(132591/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 60,[539, 20, 532],⟨areaIndex (3,4,9),true,(281021/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (4,5,9),false,(149779/250000)⟩⟩,
   .regular ⟨.polynomial 37,[28],⟨areaIndex (1,2,5),true,(11287/20000)⟩⟩, .regular ⟨.polynomial 40,[4],⟨areaIndex (2,4,5),false,(673819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[528, 549, 553, 42, 19, 25, 482],⟨areaIndex (5,7,9),false,(46961/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[527, 25, 10, 554, 44, 11, 9],⟨areaIndex (0,7,8),true,(220599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[527, 17, 20, 13, 32, 7, 552],⟨areaIndex (2,3,8),true,(461031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[528, 18, 21, 14, 45, 16, 7],⟨areaIndex (2,7,8),true,(251453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[529, 19, 22, 15, 557, 547, 517],⟨areaIndex (3,7,8),true,(28847/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[530, 20, 23, 16, 11, 8, 38],⟨areaIndex (3,8,9),true,(420559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[531, 21, 24, 17, 15, 542, 32],⟨areaIndex (7,8,9),true,(51671/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[485, 23, 24, 4, 582, 581, 579],⟨areaIndex (0,1,8),true,(53893/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(53893/500000)⟩, ⟨areaIndex (7,8,9),true,(51671/250000)⟩, ⟨areaIndex (3,8,9),true,(420559/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(28847/250000)⟩, ⟨areaIndex (2,7,8),true,(251453/1000000)⟩, ⟨areaIndex (2,3,8),true,(461031/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(220599/1000000)⟩, ⟨areaIndex (5,7,9),false,(46961/100000)⟩, ⟨areaIndex (2,4,5),false,(673819/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11287/20000)⟩, ⟨areaIndex (4,5,9),false,(149779/250000)⟩, ⟨areaIndex (3,4,9),true,(281021/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[490, 34, 32, 521, 38, 9, 564],⟨areaIndex (1,2,7),true,(383589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[491, 542, 3, 25, 559, 34],⟨areaIndex (2,5,8),true,(17173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 3, 543, 545, 17, 31],⟨areaIndex (0,5,8),true,(95963/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[10, 4, 544, 546, 11, 24, 25],⟨areaIndex (2,4,8),false,(88357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 5, 545, 547, 556, 555, 15],⟨areaIndex (3,4,8),true,(26047/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 6, 546, 548, 526, 46],⟨areaIndex (3,5,8),true,(183523/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 549],⟨areaIndex (3,5,9),true,(357619/500000)⟩⟩, .regular ⟨.polynomial 41,[25, 4, 1],⟨areaIndex (0,3,5),true,(633381/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 14, 551],⟨areaIndex (0,5,7),true,(20221/40000)⟩⟩, .regular ⟨.polynomial 1,[8, 570, 566],⟨areaIndex (1,2,3),true,(569589/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 14, 553],⟨areaIndex (2,5,7),true,(481837/1000000)⟩⟩, .regular ⟨.polynomial 66,[20, 564, 575, 0, 536],⟨areaIndex (2,5,9),true,(95763/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(95763/500000)⟩, ⟨areaIndex (2,5,7),true,(481837/1000000)⟩, ⟨areaIndex (1,2,3),true,(569589/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(20221/40000)⟩, ⟨areaIndex (0,3,5),true,(633381/1000000)⟩, ⟨areaIndex (3,5,9),true,(357619/500000)⟩,
   ⟨areaIndex (3,5,8),true,(183523/1000000)⟩, ⟨areaIndex (3,4,8),true,(26047/200000)⟩, ⟨areaIndex (2,4,8),false,(88357/250000)⟩,
   ⟨areaIndex (0,5,8),true,(95963/500000)⟩, ⟨areaIndex (2,5,8),true,(17173/125000)⟩, ⟨areaIndex (1,2,7),true,(383589/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 70,[588, 7, 582, 25, 8],⟨areaIndex (0,3,4),true,(293519/1000000)⟩⟩, .regular ⟨.polynomial 71,[593, 571, 5, 22, 548],⟨areaIndex (0,2,5),true,(435133/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 7, 6, 2, 500],⟨areaIndex (0,5,9),true,(238441/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 556, 0, 558, 22],⟨areaIndex (0,5,8),true,(24319/125000)⟩⟩,
   .regular ⟨.polynomial 68,[6, 0, 574, 16, 25, 34, 551],⟨areaIndex (0,2,8),true,(344847/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 558, 12, 2, 587, 10, 27],⟨areaIndex (0,3,8),true,(260251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[554, 575, 579, 17, 18, 1, 0],⟨areaIndex (0,7,8),true,(13989/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13989/62500)⟩, ⟨areaIndex (0,3,8),true,(260251/1000000)⟩, ⟨areaIndex (0,2,8),true,(344847/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24319/125000)⟩, ⟨areaIndex (0,5,9),true,(238441/500000)⟩, ⟨areaIndex (0,2,5),true,(435133/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(293519/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(13989/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmmStage1
