module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(57267/200000)), ((21139/200000),(348863/1000000)), ((6889/15625),(881577/1000000)), ((83193/200000),(907/1000)), ((151703/1000000),(110913/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((434859/1000000),(907/1000)), ((105311/250000),(866561/1000000)), ((215631/1000000),(167049/250000)), ((589/1600),(693999/1000000)), ((827841/1000000),(1)), ((119863/1000000),(740663/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(579767594583/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(57100511/100000000)⟩, ⟨areaIndex (4,5,8),false,(185783346411/500000000000)⟩,
   ⟨areaIndex (3,4,8),false,(4240578903/8000000000)⟩, ⟨areaIndex (2,4,5),false,(153858508161/250000000000)⟩, ⟨areaIndex (2,3,9),false,(214888401/488281250)⟩,
   ⟨areaIndex (2,3,5),false,(14984323/15625000)⟩, ⟨areaIndex (1,5,9),false,(194517875157/200000000000)⟩, ⟨areaIndex (1,4,9),false,(111098792887/125000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(21879182057/25000000000)⟩,
   ⟨areaIndex (1,2,9),false,(287333544883/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(97618635081/200000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(417608719147/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(85857514407/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(210595090161/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(166699797741/200000000000)⟩, ⟨areaIndex (0,1,5),false,(307047234231/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(22216217247/100000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(17892401113/125000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(14218923771/125000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(454267549/1953125000)⟩,
   ⟨areaIndex (0,2,4),true,(71617984469/200000000000)⟩, ⟨areaIndex (0,2,3),true,(3912706053/15625000000)⟩, ⟨areaIndex (0,1,9),true,(99227505783/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13901207113/125000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (579767594583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (57100511/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (185783346411/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (4240578903/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (153858508161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (214888401/488281250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (14984323/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194517875157/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (111098792887/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (21879182057/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (287333544883/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (97618635081/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (417608719147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (85857514407/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (210595090161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (166699797741/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (307047234231/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (22216217247/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (17892401113/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (14218923771/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (454267549/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (71617984469/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3912706053/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (99227505783/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13901207113/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,7) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 3 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 0 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 9 1 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 1 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 8 4 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 8 1 4 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,4,5)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,4,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .affine (2,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (1,5,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,5,9) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,5,9) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 8 0 1 3 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,3,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,5,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,3,4,5)

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 62, 40],⟨areaIndex (0,4,7),false,(324609/500000)⟩⟩, .regular ⟨.polynomial 1,[18, 61, 31],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 58, 31],⟨areaIndex (0,5,7),true,(299751/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 49, 40],⟨areaIndex (2,5,7),false,(772997/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 60, 66, 63, 3],⟨areaIndex (0,3,8),true,(112737/1000000)⟩⟩, .regular ⟨.polynomial 5,[60, 57, 59, 58, 13],⟨areaIndex (1,2,3),true,(101811/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 41, 69, 51, 12],⟨areaIndex (0,3,9),true,(70077/500000)⟩⟩, .regular ⟨.polynomial 7,[71, 41, 2, 47, 10],⟨areaIndex (0,3,7),true,(7077/50000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 47, 72, 58, 19],⟨areaIndex (0,4,8),true,(109201/1000000)⟩⟩, .regular ⟨.polynomial 9,[73, 39, 69, 47, 26],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 46, 73, 52, 16],⟨areaIndex (0,5,8),true,(134967/1000000)⟩⟩, .regular ⟨.polynomial 11,[71, 39, 8, 41, 9],⟨areaIndex (4,5,7),true,(105923/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(105923/1000000)⟩, ⟨areaIndex (0,5,8),true,(134967/1000000)⟩, ⟨areaIndex (3,4,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,4,8),true,(109201/1000000)⟩, ⟨areaIndex (0,3,7),true,(7077/50000)⟩, ⟨areaIndex (0,3,9),true,(70077/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101811/1000000)⟩, ⟨areaIndex (0,3,8),true,(112737/1000000)⟩, ⟨areaIndex (2,5,7),false,(772997/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(299751/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(324609/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 68, 51, 81, 62, 4, 11],⟨areaIndex (1,3,8),true,(159657/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 55, 47, 78, 69, 60, 9],⟨areaIndex (0,3,8),true,(128507/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 46, 44, 0, 72, 48, 17],⟨areaIndex (0,7,9),true,(24157/125000)⟩⟩, .regular ⟨.polynomial 15,[49, 73, 71, 53, 1, 45, 15],⟨areaIndex (0,3,7),true,(29371/200000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 65, 64, 54, 3, 46, 16],⟨areaIndex (1,3,7),true,(37963/250000)⟩⟩, .regular ⟨.polynomial 17,[89, 48, 70, 73, 88, 51, 37],⟨areaIndex (1,7,8),true,(10649/100000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 47, 65, 74, 83, 52, 37],⟨areaIndex (2,7,8),true,(124367/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 75, 77, 53, 12, 50, 39],⟨areaIndex (7,8,9),true,(25809/250000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 4, 10],⟨areaIndex (0,4,7),false,(585551/1000000)⟩⟩, .regular ⟨.polynomial 21,[40, 5, 58],⟨areaIndex (0,5,7),false,(320141/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 78, 53],⟨areaIndex (0,4,7),true,(295201/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 79, 52],⟨areaIndex (0,5,7),true,(320967/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(320967/1000000)⟩, ⟨areaIndex (0,4,7),true,(295201/1000000)⟩, ⟨areaIndex (0,5,7),false,(320141/500000)⟩,
   ⟨areaIndex (0,4,7),false,(585551/1000000)⟩, ⟨areaIndex (7,8,9),true,(25809/250000)⟩, ⟨areaIndex (2,7,8),true,(124367/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(10649/100000)⟩, ⟨areaIndex (1,3,7),true,(37963/250000)⟩, ⟨areaIndex (0,3,7),true,(29371/200000)⟩,
   ⟨areaIndex (0,7,9),true,(24157/125000)⟩, ⟨areaIndex (0,3,8),true,(128507/1000000)⟩, ⟨areaIndex (1,3,8),true,(159657/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[74, 6, 55],⟨areaIndex (1,4,7),true,(29249/100000)⟩⟩, .regular ⟨.polynomial 25,[15, 59, 56],⟨areaIndex (3,4,8),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 56, 54],⟨areaIndex (4,5,9),true,(291923/1000000)⟩⟩, .regular ⟨.polynomial 27,[58, 57, 7],⟨areaIndex (4,8,9),true,(72309/250000)⟩⟩,
   .regular ⟨.polynomial 28,[92],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(708077/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[71],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 31 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [24, 2] ⟨areaIndex (1,3,9),true,(98231/1000000)⟩,
   .regular ⟨.polynomial 32,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[80],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[54, 24, 11, 18, 107, 28, 89],⟨areaIndex (1,2,7),true,(64409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[55, 25, 12, 19, 103, 3, 84],⟨areaIndex (1,7,9),true,(101553/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101553/500000)⟩, ⟨areaIndex (1,2,7),true,(64409/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(98231/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(708077/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,8,9),true,(72309/250000)⟩,
   ⟨areaIndex (4,5,9),true,(291923/1000000)⟩, ⟨areaIndex (3,4,8),true,(72203/250000)⟩, ⟨areaIndex (1,4,7),true,(29249/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[55, 73, 12, 20, 103, 83],⟨areaIndex (2,3,7),true,(142257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[16, 68, 93, 28, 101, 21],⟨areaIndex (0,3,8),true,(137611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[17, 69, 94, 29, 96, 23],⟨areaIndex (0,8,9),true,(29253/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[18, 70, 95, 30, 112, 94, 4],⟨areaIndex (1,2,8),true,(129221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[19, 71, 96, 31, 112, 93, 23],⟨areaIndex (1,3,8),true,(47501/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[20, 72, 97, 32, 109, 90, 5],⟨areaIndex (1,8,9),true,(26633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[59, 72, 27, 19, 107, 46, 12],⟨areaIndex (2,5,7),false,(29417/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[60, 73, 28, 20, 107, 81],⟨areaIndex (3,4,7),true,(26131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[22, 73, 100, 33, 111, 91, 7],⟨areaIndex (2,3,8),true,(119053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[56, 19, 95, 4, 116, 109],⟨areaIndex (0,4,8),true,(6903/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 20, 96, 5, 116, 109, 107],⟨areaIndex (0,5,8),true,(31373/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[58, 21, 97, 6, 55, 85],⟨areaIndex (4,8,9),false,(271629/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(271629/500000)⟩, ⟨areaIndex (0,5,8),true,(31373/200000)⟩, ⟨areaIndex (0,4,8),true,(6903/62500)⟩,
   ⟨areaIndex (2,3,8),true,(119053/500000)⟩, ⟨areaIndex (3,4,7),true,(26131/250000)⟩, ⟨areaIndex (2,5,7),false,(29417/50000)⟩,
   ⟨areaIndex (1,8,9),true,(26633/125000)⟩, ⟨areaIndex (1,3,8),true,(47501/200000)⟩, ⟨areaIndex (1,2,8),true,(129221/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(29253/200000)⟩, ⟨areaIndex (0,3,8),true,(137611/1000000)⟩, ⟨areaIndex (2,3,7),true,(142257/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[56, 78, 12, 23, 116, 65],⟨areaIndex (0,7,9),false,(244009/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, false⟩,[57, 79, 13, 24, 100, 22],⟨areaIndex (4,5,7),true,(22209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[58, 22, 8, 100, 122, 70, 43],⟨areaIndex (0,3,8),false,(82433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 87, 93, 6, 124, 123, 121],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[19, 88, 94, 7, 19],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 82, 34, 95, 98, 88, 86],⟨areaIndex (3,8,9),true,(132317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[57, 85, 88, 10, 118, 16],⟨areaIndex (0,3,7),true,(29779/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[58, 86, 89, 11, 48, 113, 16],⟨areaIndex (0,7,9),true,(23853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[59, 87, 90, 12, 22, 58],⟨areaIndex (4,5,7),false,(294873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[58, 85, 87, 7, 61, 27],⟨areaIndex (2,5,7),false,(9026/15625)⟩⟩,
   .regular ⟨.polynomial 33,[114, 38],⟨areaIndex (0,4,9),true,(351543/500000)⟩⟩, .regular ⟨.polynomial 34,[41, 93],⟨areaIndex (1,3,4),true,(35317/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(35317/50000)⟩, ⟨areaIndex (0,4,9),true,(351543/500000)⟩, ⟨areaIndex (2,5,7),false,(9026/15625)⟩,
   ⟨areaIndex (4,5,7),false,(294873/1000000)⟩, ⟨areaIndex (0,7,9),true,(23853/100000)⟩, ⟨areaIndex (0,3,7),true,(29779/200000)⟩,
   ⟨areaIndex (3,8,9),true,(132317/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(82433/200000)⟩, ⟨areaIndex (4,5,7),true,(22209/200000)⟩, ⟨areaIndex (0,7,9),false,(244009/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[42, 94],⟨areaIndex (1,3,5),true,(35317/50000)⟩⟩, .regular ⟨.polynomial 36,[43, 41],⟨areaIndex (1,4,9),true,(22393/31250)⟩⟩,
   .regular ⟨.polynomial 37,[43, 96],⟨areaIndex (2,3,5),true,(724217/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 119, 94],⟨areaIndex (0,4,7),true,(4632/15625)⟩⟩,
   .regular ⟨.polynomial 1,[81, 8, 94],⟨areaIndex (0,4,7),false,(548607/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 121, 94],⟨areaIndex (0,5,7),true,(68573/200000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 116, 109],⟨areaIndex (1,2,4),true,(315221/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 101, 98],⟨areaIndex (3,4,8),true,(72631/250000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 98, 96],⟨areaIndex (4,5,9),true,(59409/200000)⟩⟩, .regular ⟨.polynomial 42,[142, 132, 139, 136, 40],⟨areaIndex (0,2,5),true,(287027/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 126, 15, 24, 5],⟨areaIndex (0,3,8),true,(147623/1000000)⟩⟩, .regular ⟨.polynomial 43,[144, 10, 141, 65, 42],⟨areaIndex (1,2,5),true,(122807/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(122807/500000)⟩, ⟨areaIndex (0,3,8),true,(147623/1000000)⟩, ⟨areaIndex (0,2,5),true,(287027/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(59409/200000)⟩, ⟨areaIndex (3,4,8),true,(72631/250000)⟩, ⟨areaIndex (1,2,4),true,(315221/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(68573/200000)⟩, ⟨areaIndex (0,4,7),false,(548607/1000000)⟩, ⟨areaIndex (0,4,7),true,(4632/15625)⟩,
   ⟨areaIndex (2,3,5),true,(724217/1000000)⟩, ⟨areaIndex (1,4,9),true,(22393/31250)⟩, ⟨areaIndex (1,3,5),true,(35317/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[0, 117, 126, 9, 42],⟨areaIndex (1,2,3),true,(127379/1000000)⟩⟩, .regular ⟨.polynomial 6,[140, 108, 136, 118, 40],⟨areaIndex (0,3,9),true,(37047/250000)⟩⟩,
   .regular ⟨.polynomial 7,[138, 108, 3, 30, 77],⟨areaIndex (0,3,7),true,(15087/100000)⟩⟩, .regular ⟨.polynomial 8,[146, 7, 139, 125, 86],⟨areaIndex (0,4,8),true,(22133/200000)⟩⟩,
   .regular ⟨.polynomial 9,[140, 106, 12, 114, 93],⟨areaIndex (3,4,7),true,(6541/62500)⟩⟩, .regular ⟨.polynomial 10,[7, 113, 140, 119, 44],⟨areaIndex (0,5,8),true,(159451/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 106, 12, 108, 29],⟨areaIndex (4,5,7),true,(121831/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 113, 135, 115, 28],⟨areaIndex (5,7,8),true,(98931/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[123, 116, 122, 12, 27],⟨areaIndex (4,5,8),true,(99001/1000000)⟩⟩, .regular ⟨.polynomial 47,[109, 5, 111, 3, 12, 137, 24],⟨areaIndex (0,8,9),true,(44719/250000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 124, 116, 12, 138, 19, 24],⟨areaIndex (0,3,8),true,(46773/250000)⟩⟩, .regular ⟨.polynomial 48,[58, 29, 113, 42, 21, 117, 86],⟨areaIndex (1,7,9),true,(120201/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(120201/500000)⟩, ⟨areaIndex (0,3,8),true,(46773/250000)⟩, ⟨areaIndex (0,8,9),true,(44719/250000)⟩,
   ⟨areaIndex (4,5,8),true,(99001/1000000)⟩, ⟨areaIndex (5,7,8),true,(98931/1000000)⟩, ⟨areaIndex (4,5,7),true,(121831/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(159451/1000000)⟩, ⟨areaIndex (3,4,7),true,(6541/62500)⟩, ⟨areaIndex (0,4,8),true,(22133/200000)⟩,
   ⟨areaIndex (0,3,7),true,(15087/100000)⟩, ⟨areaIndex (0,3,9),true,(37047/250000)⟩, ⟨areaIndex (1,2,3),true,(127379/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[118, 25, 140, 122, 1, 114, 36],⟨areaIndex (0,3,7),true,(168309/1000000)⟩⟩, .regular ⟨.polynomial 16,[119, 23, 67, 123, 44, 115, 37],⟨areaIndex (1,3,7),true,(90779/500000)⟩⟩,
   .regular ⟨.polynomial 17,[158, 117, 26, 142, 157, 120, 106],⟨areaIndex (1,7,8),true,(13483/125000)⟩⟩, .regular ⟨.polynomial 18,[154, 7, 24, 143, 17, 121, 106],⟨areaIndex (2,7,8),true,(27/200)⟩⟩,
   .regular ⟨.polynomial 19,[126, 144, 29, 122, 14, 119, 108],⟨areaIndex (7,8,9),true,(105143/1000000)⟩⟩, .regular ⟨.polynomial 21,[108, 4, 126],⟨areaIndex (0,5,7),false,(154707/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 146, 121],⟨areaIndex (0,4,7),true,(59333/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 147, 11],⟨areaIndex (0,5,7),true,(175691/500000)⟩⟩,
   .regular ⟨.polynomial 24,[142, 5, 123],⟨areaIndex (1,4,7),true,(36733/125000)⟩⟩, .regular ⟨.polynomial 49,[136, 135, 12],⟨areaIndex (2,4,5),true,(285001/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 128, 125],⟨areaIndex (3,4,8),true,(9083/31250)⟩⟩, .regular ⟨.polynomial 50,[132, 129, 15],⟨areaIndex (3,5,8),true,(284931/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(284931/1000000)⟩, ⟨areaIndex (3,4,8),true,(9083/31250)⟩, ⟨areaIndex (2,4,5),true,(285001/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(36733/125000)⟩, ⟨areaIndex (0,5,7),true,(175691/500000)⟩, ⟨areaIndex (0,4,7),true,(59333/200000)⟩,
   ⟨areaIndex (0,5,7),false,(154707/250000)⟩, ⟨areaIndex (7,8,9),true,(105143/1000000)⟩, ⟨areaIndex (2,7,8),true,(27/200)⟩,
   ⟨areaIndex (1,7,8),true,(13483/125000)⟩, ⟨areaIndex (1,3,7),true,(90779/500000)⟩, ⟨areaIndex (0,3,7),true,(168309/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[17, 126, 124],⟨areaIndex (4,5,9),true,(307831/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(692169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(275783/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(714999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[120, 5, 24, 17, 173, 27, 33],⟨areaIndex (1,2,8),true,(147333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[120, 138, 9, 16, 168, 38],⟨areaIndex (2,3,7),true,(20619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[121, 6, 24, 19, 120, 3],⟨areaIndex (4,5,8),false,(86469/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[38, 134, 159, 27, 175, 43, 17],⟨areaIndex (1,3,8),true,(50281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[121, 134, 48, 13, 34, 108, 6],⟨areaIndex (2,5,7),false,(283953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[122, 135, 49, 14, 169, 143],⟨areaIndex (3,4,7),true,(52339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[16, 26, 162, 28, 173, 43, 4],⟨areaIndex (2,3,8),true,(262663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[118, 12, 157, 3, 178, 171],⟨areaIndex (0,4,8),true,(55341/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(55341/500000)⟩, ⟨areaIndex (2,3,8),true,(262663/1000000)⟩, ⟨areaIndex (3,4,7),true,(52339/500000)⟩,
   ⟨areaIndex (2,5,7),false,(283953/500000)⟩, ⟨areaIndex (1,3,8),true,(50281/200000)⟩, ⟨areaIndex (4,5,8),false,(86469/250000)⟩,
   ⟨areaIndex (2,3,7),true,(20619/125000)⟩, ⟨areaIndex (1,2,8),true,(147333/1000000)⟩, ⟨areaIndex (2,3,4),false,(714999/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(275783/1000000)⟩, ⟨areaIndex (2,5,9),false,(692169/1000000)⟩, ⟨areaIndex (4,5,9),true,(307831/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[119, 13, 158, 4, 116, 146],⟨areaIndex (4,8,9),false,(264571/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[117, 139, 25, 16, 181, 129, 35],⟨areaIndex (0,3,7),false,(20343/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[118, 140, 26, 17, 178, 127],⟨areaIndex (0,7,9),false,(486657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[78, 15, 153, 4, 41, 174],⟨areaIndex (0,5,8),true,(10083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[79, 16, 154, 5, 79],⟨areaIndex (2,3,8),false,(529069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[80, 17, 155, 6, 13, 14],⟨areaIndex (3,4,8),false,(128623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[9, 34, 26, 156, 159, 149, 147],⟨areaIndex (3,8,9),true,(27443/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 146, 149, 9, 41, 56, 33],⟨areaIndex (0,7,9),true,(50947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 147, 150, 10, 17, 13],⟨areaIndex (4,5,7),false,(135343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[118, 145, 147, 38, 121, 19],⟨areaIndex (2,5,7),false,(283469/500000)⟩⟩,
   .regular ⟨.polynomial 33,[174, 29],⟨areaIndex (0,4,9),true,(704993/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 153],⟨areaIndex (1,3,4),true,(353857/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(353857/500000)⟩, ⟨areaIndex (0,4,9),true,(704993/1000000)⟩, ⟨areaIndex (2,5,7),false,(283469/500000)⟩,
   ⟨areaIndex (4,5,7),false,(135343/500000)⟩, ⟨areaIndex (0,7,9),true,(50947/200000)⟩, ⟨areaIndex (3,8,9),true,(27443/200000)⟩,
   ⟨areaIndex (3,4,8),false,(128623/250000)⟩, ⟨areaIndex (2,3,8),false,(529069/1000000)⟩, ⟨areaIndex (0,5,8),true,(10083/62500)⟩,
   ⟨areaIndex (0,7,9),false,(486657/1000000)⟩, ⟨areaIndex (0,3,7),false,(20343/50000)⟩, ⟨areaIndex (4,8,9),false,(264571/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[33, 154],⟨areaIndex (1,3,5),true,(353857/500000)⟩⟩, .regular ⟨.polynomial 36,[34, 32],⟨areaIndex (1,4,9),true,(719857/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 156],⟨areaIndex (2,3,5),true,(14697/20000)⟩⟩, .regular ⟨.polynomial 52,[142, 40, 11],⟨areaIndex (3,5,8),false,(531717/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 180, 155],⟨areaIndex (0,4,7),true,(148341/500000)⟩⟩, .regular ⟨.polynomial 1,[142, 9, 155],⟨areaIndex (0,4,7),false,(266201/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 182, 46],⟨areaIndex (0,5,7),true,(353259/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 177, 170],⟨areaIndex (1,2,4),true,(333333/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 162, 159],⟨areaIndex (3,4,8),true,(145339/500000)⟩⟩, .regular ⟨.polynomial 53,[100, 146, 200, 55, 193],⟨areaIndex (0,1,9),false,(182163/500000)⟩⟩,
   .regular ⟨.polynomial 43,[203, 9, 200, 57, 101],⟨areaIndex (1,2,5),true,(126901/500000)⟩⟩, .regular ⟨.polynomial 54,[204, 9, 202, 185, 145],⟨areaIndex (0,1,9),true,(49807/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(49807/500000)⟩, ⟨areaIndex (1,2,5),true,(126901/500000)⟩, ⟨areaIndex (0,1,9),false,(182163/500000)⟩,
   ⟨areaIndex (3,4,8),true,(145339/500000)⟩, ⟨areaIndex (1,2,4),true,(333333/1000000)⟩, ⟨areaIndex (0,5,7),true,(353259/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(266201/500000)⟩, ⟨areaIndex (0,4,7),true,(148341/500000)⟩, ⟨areaIndex (3,5,8),false,(531717/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(14697/20000)⟩, ⟨areaIndex (1,4,9),true,(719857/1000000)⟩, ⟨areaIndex (1,3,5),true,(353857/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[1, 177, 186, 9, 34],⟨areaIndex (1,2,3),true,(26567/200000)⟩⟩, .regular ⟨.polynomial 55,[10, 167, 26, 170, 9],⟨areaIndex (2,3,7),true,(17447/100000)⟩⟩,
   .regular ⟨.polynomial 8,[205, 5, 198, 184, 145],⟨areaIndex (0,4,8),true,(22137/200000)⟩⟩, .regular ⟨.polynomial 56,[15, 165, 42, 173, 143],⟨areaIndex (3,4,7),true,(104801/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 170, 192, 173, 26],⟨areaIndex (5,7,8),true,(20401/200000)⟩⟩, .regular ⟨.polynomial 11,[12, 165, 10, 167, 26],⟨areaIndex (4,5,7),true,(124203/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[181, 42, 180, 9, 25],⟨areaIndex (4,5,8),true,(5059/50000)⟩⟩, .regular ⟨.polynomial 47,[167, 4, 169, 27, 42, 195, 22],⟨areaIndex (0,8,9),true,(199217/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[55, 182, 174, 70, 196, 17, 22],⟨areaIndex (0,3,8),true,(195237/1000000)⟩⟩, .regular ⟨.polynomial 48,[48, 26, 171, 37, 19, 175, 27],⟨areaIndex (1,7,9),true,(253939/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[176, 23, 198, 180, 1, 172, 33],⟨areaIndex (0,3,7),true,(87283/500000)⟩⟩, .regular ⟨.polynomial 16,[177, 21, 56, 181, 39, 173, 34],⟨areaIndex (1,3,7),true,(189663/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(189663/1000000)⟩, ⟨areaIndex (0,3,7),true,(87283/500000)⟩, ⟨areaIndex (1,7,9),true,(253939/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(195237/1000000)⟩, ⟨areaIndex (0,8,9),true,(199217/1000000)⟩, ⟨areaIndex (4,5,8),true,(5059/50000)⟩,
   ⟨areaIndex (4,5,7),true,(124203/1000000)⟩, ⟨areaIndex (5,7,8),true,(20401/200000)⟩, ⟨areaIndex (3,4,7),true,(104801/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(22137/200000)⟩, ⟨areaIndex (2,3,7),true,(17447/100000)⟩, ⟨areaIndex (1,2,3),true,(26567/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[216, 175, 24, 200, 215, 178, 164],⟨areaIndex (1,7,8),true,(108017/1000000)⟩⟩, .regular ⟨.polynomial 18,[212, 8, 22, 201, 75, 179, 164],⟨areaIndex (2,7,8),true,(136999/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[184, 202, 27, 180, 72, 177, 166],⟨areaIndex (7,8,9),true,(21071/200000)⟩⟩, .regular ⟨.polynomial 58,[211, 166, 48],⟨areaIndex (0,4,5),false,(2887/6250)⟩⟩,
   .regular ⟨.polynomial 21,[167, 5, 185],⟨areaIndex (0,5,7),false,(612571/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 205, 180],⟨areaIndex (0,4,7),true,(59337/200000)⟩⟩,
   .regular ⟨.polynomial 24,[200, 5, 181],⟨areaIndex (1,4,7),true,(294017/1000000)⟩⟩, .regular ⟨.polynomial 49,[194, 193, 12],⟨areaIndex (2,4,5),true,(14359/50000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 186, 183],⟨areaIndex (3,4,8),true,(290801/1000000)⟩⟩, .regular ⟨.polynomial 50,[190, 187, 16],⟨areaIndex (3,5,8),true,(57601/200000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 184, 182],⟨areaIndex (4,5,9),true,(310203/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(689797/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(689797/1000000)⟩, ⟨areaIndex (4,5,9),true,(310203/1000000)⟩, ⟨areaIndex (3,5,8),true,(57601/200000)⟩,
   ⟨areaIndex (3,4,8),true,(290801/1000000)⟩, ⟨areaIndex (2,4,5),true,(14359/50000)⟩, ⟨areaIndex (1,4,7),true,(294017/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(59337/200000)⟩, ⟨areaIndex (0,5,7),false,(612571/1000000)⟩, ⟨areaIndex (0,4,5),false,(2887/6250)⟩,
   ⟨areaIndex (7,8,9),true,(21071/200000)⟩, ⟨areaIndex (2,7,8),true,(136999/1000000)⟩, ⟨areaIndex (1,7,8),true,(108017/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(5303/20000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(35641/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[178, 5, 23, 17, 231, 25, 30],⟨areaIndex (1,2,8),true,(77229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[178, 5, 47, 18, 11, 2],⟨areaIndex (4,5,8),false,(323387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[34, 191, 216, 25, 232, 40, 16],⟨areaIndex (1,3,8),true,(256383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[178, 191, 45, 11, 91, 165, 5],⟨areaIndex (2,5,7),false,(282529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 25, 218, 50, 229, 39, 28],⟨areaIndex (2,3,8),true,(4253/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[174, 10, 213, 2, 234, 227],⟨areaIndex (0,4,8),true,(1107/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[175, 11, 214, 3, 172, 202],⟨areaIndex (4,8,9),false,(524087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[173, 195, 23, 14, 237, 185, 91],⟨areaIndex (0,3,7),false,(406691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[174, 196, 24, 15, 34, 183],⟨areaIndex (0,7,9),false,(97293/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[175, 197, 25, 16, 47, 205],⟨areaIndex (3,4,7),true,(104817/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(104817/1000000)⟩, ⟨areaIndex (0,7,9),false,(97293/200000)⟩, ⟨areaIndex (0,3,7),false,(406691/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(524087/1000000)⟩, ⟨areaIndex (0,4,8),true,(1107/10000)⟩, ⟨areaIndex (2,3,8),true,(4253/15625)⟩,
   ⟨areaIndex (2,5,7),false,(282529/500000)⟩, ⟨areaIndex (1,3,8),true,(256383/1000000)⟩, ⟨areaIndex (4,5,8),false,(323387/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(77229/500000)⟩, ⟨areaIndex (2,3,4),false,(35641/50000)⟩, ⟨areaIndex (3,4,5),false,(5303/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[135, 14, 210, 5, 98, 231],⟨areaIndex (0,5,8),true,(162301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[136, 15, 211, 6, 136],⟨areaIndex (2,3,8),false,(105199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[137, 16, 212, 7, 12, 13],⟨areaIndex (3,4,8),false,(63173/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[9, 34, 25, 213, 216, 206, 204],⟨areaIndex (3,8,9),true,(27619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 203, 206, 4, 98, 53, 32],⟨areaIndex (0,7,9),true,(261233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 204, 207, 5, 16, 13],⟨areaIndex (4,5,7),false,(126581/500000)⟩⟩,
   .regular ⟨.polynomial 33,[230, 27],⟨areaIndex (0,4,9),true,(141041/200000)⟩⟩, .regular ⟨.polynomial 34,[30, 209],⟨areaIndex (1,3,4),true,(707867/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 210],⟨areaIndex (1,3,5),true,(707867/1000000)⟩⟩, .regular ⟨.polynomial 36,[32, 30],⟨areaIndex (1,4,9),true,(360111/500000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 212],⟨areaIndex (2,3,5),true,(736849/1000000)⟩⟩, .regular ⟨.polynomial 52,[198, 38, 10],⟨areaIndex (3,5,8),false,(522599/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(522599/1000000)⟩, ⟨areaIndex (2,3,5),true,(736849/1000000)⟩, ⟨areaIndex (1,4,9),true,(360111/500000)⟩,
   ⟨areaIndex (1,3,5),true,(707867/1000000)⟩, ⟨areaIndex (1,3,4),true,(707867/1000000)⟩, ⟨areaIndex (0,4,9),true,(141041/200000)⟩,
   ⟨areaIndex (4,5,7),false,(126581/500000)⟩, ⟨areaIndex (0,7,9),true,(261233/1000000)⟩, ⟨areaIndex (3,8,9),true,(27619/200000)⟩,
   ⟨areaIndex (3,4,8),false,(63173/125000)⟩, ⟨areaIndex (2,3,8),false,(105199/200000)⟩, ⟨areaIndex (0,5,8),true,(162301/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[16, 236, 211],⟨areaIndex (0,4,7),true,(2967/10000)⟩⟩, .regular ⟨.polynomial 1,[198, 8, 211],⟨areaIndex (0,4,7),false,(32869/62500)⟩⟩,
   .regular ⟨.polynomial 2,[13, 238, 45],⟨areaIndex (0,5,7),true,(178653/500000)⟩⟩, .regular ⟨.polynomial 39,[24, 233, 226],⟨areaIndex (1,2,4),true,(170229/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 218, 215],⟨areaIndex (3,4,8),true,(290817/1000000)⟩⟩, .regular ⟨.polynomial 43,[258, 8, 255, 52, 156],⟨areaIndex (1,2,5),true,(255507/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[259, 8, 257, 240, 200],⟨areaIndex (0,1,9),true,(49829/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 232, 241, 8, 31],⟨areaIndex (1,2,3),true,(133791/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 222, 25, 225, 8],⟨areaIndex (2,3,7),true,(35913/200000)⟩⟩, .regular ⟨.polynomial 8,[260, 4, 253, 239, 200],⟨areaIndex (0,4,8),true,(110703/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 220, 39, 228, 198],⟨areaIndex (3,4,7),true,(104833/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 225, 247, 228, 25],⟨areaIndex (5,7,8),true,(102973/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(102973/1000000)⟩, ⟨areaIndex (3,4,7),true,(104833/1000000)⟩, ⟨areaIndex (0,4,8),true,(110703/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35913/200000)⟩, ⟨areaIndex (1,2,3),true,(133791/1000000)⟩, ⟨areaIndex (0,1,9),true,(49829/500000)⟩,
   ⟨areaIndex (1,2,5),true,(255507/1000000)⟩, ⟨areaIndex (3,4,8),true,(290817/1000000)⟩, ⟨areaIndex (1,2,4),true,(170229/500000)⟩,
   ⟨areaIndex (0,5,7),true,(178653/500000)⟩, ⟨areaIndex (0,4,7),false,(32869/62500)⟩, ⟨areaIndex (0,4,7),true,(2967/10000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 11,[11, 220, 9, 222, 25],⟨areaIndex (4,5,7),true,(125029/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 39, 235, 8, 23],⟨areaIndex (4,5,8),true,(5117/50000)⟩⟩,
   .regular ⟨.polynomial 47,[222, 4, 224, 25, 39, 250, 20],⟨areaIndex (0,8,9),true,(214243/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 237, 229, 125, 251, 16, 33],⟨areaIndex (0,3,8),true,(39449/200000)⟩⟩,
   .regular ⟨.polynomial 48,[45, 24, 226, 35, 18, 230, 25],⟨areaIndex (1,7,9),true,(65013/250000)⟩⟩, .regular ⟨.polynomial 15,[231, 22, 253, 235, 1, 227, 32],⟨areaIndex (0,3,7),true,(44161/250000)⟩⟩,
   .regular ⟨.polynomial 16,[232, 20, 53, 236, 37, 228, 33],⟨areaIndex (1,3,7),true,(192467/1000000)⟩⟩, .regular ⟨.polynomial 17,[271, 230, 23, 255, 270, 233, 219],⟨areaIndex (1,7,8),true,(54017/500000)⟩⟩,
   .regular ⟨.polynomial 18,[267, 8, 21, 256, 130, 234, 219],⟨areaIndex (2,7,8),true,(27497/200000)⟩⟩, .regular ⟨.polynomial 19,[239, 257, 26, 235, 127, 232, 221],⟨areaIndex (7,8,9),true,(105379/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[266, 221, 45],⟨areaIndex (0,4,5),false,(451287/1000000)⟩⟩, .regular ⟨.polynomial 21,[222, 5, 240],⟨areaIndex (0,5,7),false,(610493/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(610493/1000000)⟩, ⟨areaIndex (0,4,5),false,(451287/1000000)⟩, ⟨areaIndex (7,8,9),true,(105379/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(27497/200000)⟩, ⟨areaIndex (1,7,8),true,(54017/500000)⟩, ⟨areaIndex (1,3,7),true,(192467/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(44161/250000)⟩, ⟨areaIndex (1,7,9),true,(65013/250000)⟩, ⟨areaIndex (0,3,8),true,(39449/200000)⟩,
   ⟨areaIndex (0,8,9),true,(214243/1000000)⟩, ⟨areaIndex (4,5,8),true,(5117/50000)⟩, ⟨areaIndex (4,5,7),true,(125029/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[14, 260, 235],⟨areaIndex (0,4,7),true,(296703/1000000)⟩⟩, .regular ⟨.polynomial 24,[255, 5, 236],⟨areaIndex (1,4,7),true,(147017/500000)⟩⟩,
   .regular ⟨.polynomial 49,[249, 248, 12],⟨areaIndex (2,4,5),true,(14417/50000)⟩⟩, .regular ⟨.polynomial 25,[16, 241, 238],⟨areaIndex (3,4,8),true,(290833/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[245, 242, 16],⟨areaIndex (3,5,8),true,(288973/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 239, 237],⟨areaIndex (4,5,9),true,(311029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(688971/1000000)⟩⟩, .regular ⟨.polynomial 32,[32],⟨areaIndex (3,4,5),false,(263151/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(35583/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[233, 5, 23, 17, 286, 25, 29],⟨areaIndex (1,2,8),true,(78423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[233, 5, 45, 18, 11, 2],⟨areaIndex (4,5,8),false,(157729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[33, 246, 271, 25, 287, 39, 16],⟨areaIndex (1,3,8),true,(258301/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(258301/1000000)⟩, ⟨areaIndex (4,5,8),false,(157729/500000)⟩, ⟨areaIndex (1,2,8),true,(78423/500000)⟩,
   ⟨areaIndex (2,3,4),false,(35583/50000)⟩, ⟨areaIndex (3,4,5),false,(263151/1000000)⟩, ⟨areaIndex (2,5,9),false,(688971/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(311029/1000000)⟩, ⟨areaIndex (3,5,8),true,(288973/1000000)⟩, ⟨areaIndex (3,4,8),true,(290833/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(14417/50000)⟩, ⟨areaIndex (1,4,7),true,(147017/500000)⟩, ⟨areaIndex (0,4,7),true,(296703/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[233, 246, 43, 11, 146, 220, 5],⟨areaIndex (2,5,7),false,(35251/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 25, 273, 48, 284, 38, 28],⟨areaIndex (2,3,8),true,(276409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[229, 10, 268, 2, 289, 282],⟨areaIndex (0,4,8),true,(22141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[230, 11, 269, 3, 227, 257],⟨areaIndex (4,8,9),false,(522139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[228, 250, 23, 14, 293, 243, 241],⟨areaIndex (0,2,7),false,(10829/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[229, 251, 24, 15, 293, 241, 147],⟨areaIndex (0,3,7),false,(25417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[230, 252, 25, 16, 35, 239],⟨areaIndex (0,7,9),false,(121611/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[231, 253, 26, 17, 47, 261],⟨areaIndex (3,4,7),true,(20967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[191, 15, 266, 6, 154, 287],⟨areaIndex (0,5,8),true,(162607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[192, 16, 267, 7, 192],⟨areaIndex (2,3,8),false,(525027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[193, 17, 268, 8, 13, 14],⟨areaIndex (3,4,8),false,(251003/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 35, 26, 269, 272, 262, 260],⟨areaIndex (3,8,9),true,(138339/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(138339/1000000)⟩, ⟨areaIndex (3,4,8),false,(251003/500000)⟩, ⟨areaIndex (2,3,8),false,(525027/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(162607/1000000)⟩, ⟨areaIndex (3,4,7),true,(20967/200000)⟩, ⟨areaIndex (0,7,9),false,(121611/250000)⟩,
   ⟨areaIndex (0,3,7),false,(25417/62500)⟩, ⟨areaIndex (0,2,7),false,(10829/15625)⟩, ⟨areaIndex (4,8,9),false,(522139/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(22141/200000)⟩, ⟨areaIndex (2,3,8),true,(276409/1000000)⟩, ⟨areaIndex (2,5,7),false,(35251/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 259, 262, 4, 154, 53, 33],⟨areaIndex (0,7,9),true,(265173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 260, 263, 5, 17, 14],⟨areaIndex (4,5,7),false,(7729/31250)⟩⟩,
   .regular ⟨.polynomial 33,[286, 28],⟨areaIndex (0,4,9),true,(705229/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 265],⟨areaIndex (1,3,4),true,(176971/250000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 266],⟨areaIndex (1,3,5),true,(176971/250000)⟩⟩, .regular ⟨.polynomial 36,[33, 31],⟨areaIndex (1,4,9),true,(720263/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 268],⟨areaIndex (2,3,5),true,(147467/200000)⟩⟩, .regular ⟨.polynomial 52,[254, 39, 10],⟨areaIndex (3,5,8),false,(104057/200000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 292, 267],⟨areaIndex (0,4,7),true,(59341/200000)⟩⟩, .regular ⟨.polynomial 1,[254, 8, 267],⟨areaIndex (0,4,7),false,(130491/250000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 294, 46],⟨areaIndex (0,5,7),true,(17929/50000)⟩⟩, .regular ⟨.polynomial 39,[25, 289, 282],⟨areaIndex (1,2,4),true,(171423/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(171423/500000)⟩, ⟨areaIndex (0,5,7),true,(17929/50000)⟩, ⟨areaIndex (0,4,7),false,(130491/250000)⟩,
   ⟨areaIndex (0,4,7),true,(59341/200000)⟩, ⟨areaIndex (3,5,8),false,(104057/200000)⟩, ⟨areaIndex (2,3,5),true,(147467/200000)⟩,
   ⟨areaIndex (1,4,9),true,(720263/1000000)⟩, ⟨areaIndex (1,3,5),true,(176971/250000)⟩, ⟨areaIndex (1,3,4),true,(176971/250000)⟩,
   ⟨areaIndex (0,4,9),true,(705229/1000000)⟩, ⟨areaIndex (4,5,7),false,(7729/31250)⟩, ⟨areaIndex (0,7,9),true,(265173/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[16, 274, 271],⟨areaIndex (3,4,8),true,(58167/200000)⟩⟩, .regular ⟨.polynomial 43,[314, 8, 311, 53, 212],⟨areaIndex (1,2,5),true,(255803/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[315, 8, 313, 296, 256],⟨areaIndex (0,1,9),true,(99663/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 288, 297, 8, 32],⟨areaIndex (1,2,3),true,(134057/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 278, 26, 281, 8],⟨areaIndex (2,3,7),true,(45301/250000)⟩⟩, .regular ⟨.polynomial 56,[13, 275, 39, 283, 253],⟨areaIndex (3,4,7),true,(104837/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 280, 302, 283, 24],⟨areaIndex (5,7,8),true,(103269/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 275, 8, 277, 24],⟨areaIndex (4,5,7),true,(125279/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[291, 39, 290, 7, 22],⟨areaIndex (4,5,8),true,(102703/1000000)⟩⟩, .regular ⟨.polynomial 47,[277, 30, 279, 24, 39, 305, 19],⟨areaIndex (0,8,9),true,(219723/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 292, 284, 180, 306, 15, 33],⟨areaIndex (0,3,8),true,(12377/62500)⟩⟩, .regular ⟨.polynomial 48,[45, 23, 281, 35, 17, 285, 24],⟨areaIndex (1,7,9),true,(262313/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(262313/1000000)⟩, ⟨areaIndex (0,3,8),true,(12377/62500)⟩, ⟨areaIndex (0,8,9),true,(219723/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102703/1000000)⟩, ⟨areaIndex (4,5,7),true,(125279/1000000)⟩, ⟨areaIndex (5,7,8),true,(103269/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104837/1000000)⟩, ⟨areaIndex (2,3,7),true,(45301/250000)⟩, ⟨areaIndex (1,2,3),true,(134057/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(99663/1000000)⟩, ⟨areaIndex (1,2,5),true,(255803/1000000)⟩, ⟨areaIndex (3,4,8),true,(58167/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[286, 21, 308, 290, 1, 282, 32],⟨areaIndex (0,3,7),true,(177447/1000000)⟩⟩, .regular ⟨.polynomial 16,[287, 19, 53, 291, 37, 283, 33],⟨areaIndex (1,3,7),true,(193537/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[326, 285, 22, 310, 325, 288, 274],⟨areaIndex (1,7,8),true,(21607/200000)⟩⟩, .regular ⟨.polynomial 18,[322, 8, 20, 311, 185, 289, 274],⟨areaIndex (2,7,8),true,(137621/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[294, 312, 25, 290, 182, 287, 276],⟨areaIndex (7,8,9),true,(105381/1000000)⟩⟩, .regular ⟨.polynomial 58,[321, 276, 45],⟨areaIndex (0,4,5),false,(56161/125000)⟩⟩,
   .regular ⟨.polynomial 21,[277, 5, 295],⟨areaIndex (0,5,7),false,(60969/100000)⟩⟩, .regular ⟨.polynomial 24,[309, 4, 290],⟨areaIndex (1,4,7),true,(58807/200000)⟩⟩,
   .regular ⟨.polynomial 49,[303, 302, 11],⟨areaIndex (2,4,5),true,(288703/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 295, 292],⟨areaIndex (3,4,8),true,(290837/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[299, 296, 15],⟨areaIndex (3,5,8),true,(289269/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 293, 291],⟨areaIndex (4,5,9),true,(311279/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(311279/1000000)⟩, ⟨areaIndex (3,5,8),true,(289269/1000000)⟩, ⟨areaIndex (3,4,8),true,(290837/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(288703/1000000)⟩, ⟨areaIndex (1,4,7),true,(58807/200000)⟩, ⟨areaIndex (0,5,7),false,(60969/100000)⟩,
   ⟨areaIndex (0,4,5),false,(56161/125000)⟩, ⟨areaIndex (7,8,9),true,(105381/1000000)⟩, ⟨areaIndex (2,7,8),true,(137621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(21607/200000)⟩, ⟨areaIndex (1,3,7),true,(193537/1000000)⟩, ⟨areaIndex (0,3,7),true,(177447/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(688721/1000000)⟩⟩, .regular ⟨.polynomial 32,[30],⟨areaIndex (3,4,5),false,(52533/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(711297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[287, 5, 48, 16, 340, 23, 27],⟨areaIndex (1,2,8),true,(157681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[287, 5, 43, 17, 10, 2],⟨areaIndex (4,5,8),false,(313719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 300, 325, 50, 341, 37, 15],⟨areaIndex (1,3,8),true,(12967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[287, 300, 41, 33, 200, 274, 5],⟨areaIndex (2,5,7),false,(281769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 24, 327, 46, 338, 36, 26],⟨areaIndex (2,3,8),true,(69439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[283, 10, 322, 2, 280, 310],⟨areaIndex (4,8,9),false,(130271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[281, 303, 21, 13, 345, 293, 199],⟨areaIndex (0,3,7),false,(406671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[282, 304, 22, 14, 31, 291],⟨areaIndex (0,7,9),false,(243221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[242, 12, 317, 3, 205, 338],⟨areaIndex (0,5,8),true,(162701/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(162701/1000000)⟩, ⟨areaIndex (0,7,9),false,(243221/500000)⟩, ⟨areaIndex (0,3,7),false,(406671/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(130271/250000)⟩, ⟨areaIndex (2,3,8),true,(69439/250000)⟩, ⟨areaIndex (2,5,7),false,(281769/500000)⟩,
   ⟨areaIndex (1,3,8),true,(12967/50000)⟩, ⟨areaIndex (4,5,8),false,(313719/1000000)⟩, ⟨areaIndex (1,2,8),true,(157681/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(711297/1000000)⟩, ⟨areaIndex (3,4,5),false,(52533/200000)⟩, ⟨areaIndex (2,5,9),false,(688721/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[243, 13, 318, 4, 243],⟨areaIndex (2,3,8),false,(524731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[244, 14, 319, 5, 10, 11],⟨areaIndex (3,4,8),false,(500977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 31, 22, 320, 323, 313, 311],⟨areaIndex (3,8,9),true,(69211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 310, 313, 33, 205, 48, 29],⟨areaIndex (0,7,9),true,(53313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 311, 314, 34, 14, 11],⟨areaIndex (4,5,7),false,(61501/250000)⟩⟩, .regular ⟨.polynomial 33,[337, 24],⟨areaIndex (0,4,9),true,(705231/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 316],⟨areaIndex (1,3,4),true,(141577/200000)⟩⟩, .regular ⟨.polynomial 35,[28, 317],⟨areaIndex (1,3,5),true,(141577/200000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 27],⟨areaIndex (1,4,9),true,(360133/500000)⟩⟩, .regular ⟨.polynomial 37,[29, 319],⟨areaIndex (2,3,5),true,(737471/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[305, 35, 10],⟨areaIndex (3,5,8),false,(129851/250000)⟩⟩, .regular ⟨.polynomial 1,[304, 7, 317],⟨areaIndex (0,4,7),false,(130143/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(130143/250000)⟩, ⟨areaIndex (3,5,8),false,(129851/250000)⟩, ⟨areaIndex (2,3,5),true,(737471/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(360133/500000)⟩, ⟨areaIndex (1,3,5),true,(141577/200000)⟩, ⟨areaIndex (1,3,4),true,(141577/200000)⟩,
   ⟨areaIndex (0,4,9),true,(705231/1000000)⟩, ⟨areaIndex (4,5,7),false,(61501/250000)⟩, ⟨areaIndex (0,7,9),true,(53313/200000)⟩,
   ⟨areaIndex (3,8,9),true,(69211/500000)⟩, ⟨areaIndex (3,4,8),false,(500977/1000000)⟩, ⟨areaIndex (2,3,8),false,(524731/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 2,[12, 344, 41],⟨areaIndex (0,5,7),true,(35897/100000)⟩⟩, .regular ⟨.polynomial 39,[21, 339, 332],⟨areaIndex (1,2,4),true,(343681/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[363, 6, 360, 46, 261],⟨areaIndex (1,2,5),true,(63971/250000)⟩⟩, .regular ⟨.polynomial 44,[0, 336, 345, 5, 26],⟨areaIndex (1,2,3),true,(26827/200000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 327, 8, 337, 259],⟨areaIndex (1,3,9),true,(28461/250000)⟩⟩, .regular ⟨.polynomial 55,[7, 327, 21, 330, 6],⟨areaIndex (2,3,7),true,(181777/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 328, 350, 331, 20],⟨areaIndex (5,7,8),true,(103359/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 323, 6, 325, 20],⟨areaIndex (4,5,7),true,(62677/500000)⟩⟩,
   .regular ⟨.polynomial 46,[339, 33, 338, 34, 19],⟨areaIndex (4,5,8),true,(51407/500000)⟩⟩, .regular ⟨.polynomial 47,[325, 78, 327, 21, 33, 353, 16],⟨areaIndex (0,8,9),true,(44207/200000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 340, 332, 228, 354, 12, 27],⟨areaIndex (0,3,8),true,(39671/200000)⟩⟩, .regular ⟨.polynomial 48,[39, 20, 329, 29, 14, 333, 21],⟨areaIndex (1,7,9),true,(131547/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(131547/500000)⟩, ⟨areaIndex (0,3,8),true,(39671/200000)⟩, ⟨areaIndex (0,8,9),true,(44207/200000)⟩,
   ⟨areaIndex (4,5,8),true,(51407/500000)⟩, ⟨areaIndex (4,5,7),true,(62677/500000)⟩, ⟨areaIndex (5,7,8),true,(103359/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(181777/1000000)⟩, ⟨areaIndex (1,3,9),true,(28461/250000)⟩, ⟨areaIndex (1,2,3),true,(26827/200000)⟩,
   ⟨areaIndex (1,2,5),true,(63971/250000)⟩, ⟨areaIndex (1,2,4),true,(343681/1000000)⟩, ⟨areaIndex (0,5,7),true,(35897/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[334, 18, 356, 338, 1, 330, 27],⟨areaIndex (0,3,7),true,(22233/125000)⟩⟩, .regular ⟨.polynomial 16,[335, 16, 46, 339, 31, 331, 28],⟨areaIndex (1,3,7),true,(38823/200000)⟩⟩,
   .regular ⟨.polynomial 17,[374, 333, 19, 358, 373, 336, 322],⟨areaIndex (1,7,8),true,(27009/250000)⟩⟩, .regular ⟨.polynomial 18,[370, 8, 17, 359, 233, 337, 322],⟨areaIndex (2,7,8),true,(137661/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[342, 360, 22, 338, 230, 335, 324],⟨areaIndex (7,8,9),true,(52691/500000)⟩⟩, .regular ⟨.polynomial 58,[369, 324, 39],⟨areaIndex (0,4,5),false,(224401/500000)⟩⟩,
   .regular ⟨.polynomial 21,[325, 5, 343],⟨areaIndex (0,5,7),false,(609273/1000000)⟩⟩, .regular ⟨.polynomial 24,[357, 4, 338],⟨areaIndex (1,4,7),true,(73509/250000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 316, 338],⟨areaIndex (1,7,9),false,(100351/200000)⟩⟩, .regular ⟨.polynomial 49,[352, 351, 12],⟨areaIndex (2,4,5),true,(144407/500000)⟩⟩,
   .regular ⟨.polynomial 50,[347, 344, 15],⟨areaIndex (3,5,8),true,(289359/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 341, 339],⟨areaIndex (4,5,9),true,(155677/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(155677/500000)⟩, ⟨areaIndex (3,5,8),true,(289359/1000000)⟩, ⟨areaIndex (2,4,5),true,(144407/500000)⟩,
   ⟨areaIndex (1,7,9),false,(100351/200000)⟩, ⟨areaIndex (1,4,7),true,(73509/250000)⟩, ⟨areaIndex (0,5,7),false,(609273/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(224401/500000)⟩, ⟨areaIndex (7,8,9),true,(52691/500000)⟩, ⟨areaIndex (2,7,8),true,(137661/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(27009/250000)⟩, ⟨areaIndex (1,3,7),true,(38823/200000)⟩, ⟨areaIndex (0,3,7),true,(22233/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[343, 342, 7],⟨areaIndex (4,8,9),true,(145691/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(344323/500000)⟩⟩,
   .regular ⟨.polynomial 32,[28],⟨areaIndex (3,4,5),false,(262529/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(355593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[336, 54, 97, 17, 389, 24, 26],⟨areaIndex (1,2,8),true,(78993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[337, 55, 98, 18, 74, 24, 32],⟨areaIndex (1,8,9),true,(248929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[337, 7, 42, 19, 12, 3],⟨areaIndex (4,5,8),false,(313223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 350, 375, 100, 391, 36, 17],⟨areaIndex (1,3,8),true,(259753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[337, 350, 40, 83, 250, 324, 6],⟨areaIndex (2,5,7),false,(281689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 26, 377, 45, 388, 35, 27],⟨areaIndex (2,3,8),true,(139121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[333, 60, 372, 2, 330, 360],⟨areaIndex (4,8,9),false,(65083/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[331, 353, 23, 15, 395, 343, 249],⟨areaIndex (0,3,7),false,(40667/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(40667/100000)⟩, ⟨areaIndex (4,8,9),false,(65083/125000)⟩, ⟨areaIndex (2,3,8),true,(139121/500000)⟩,
   ⟨areaIndex (2,5,7),false,(281689/500000)⟩, ⟨areaIndex (1,3,8),true,(259753/1000000)⟩, ⟨areaIndex (4,5,8),false,(313223/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(248929/1000000)⟩, ⟨areaIndex (1,2,8),true,(78993/500000)⟩, ⟨areaIndex (2,3,4),false,(355593/500000)⟩,
   ⟨areaIndex (3,4,5),false,(262529/1000000)⟩, ⟨areaIndex (2,5,9),false,(344323/500000)⟩, ⟨areaIndex (4,8,9),true,(145691/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[332, 354, 24, 16, 81, 341],⟨areaIndex (0,7,9),false,(486441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,2, true⟩,[333, 355, 25, 17, 339, 337],⟨areaIndex (1,2,7),false,(628129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[334, 13, 8, 376, 399, 349, 347],⟨areaIndex (0,2,8),false,(129863/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[335, 14, 9, 377, 399, 347, 253],⟨areaIndex (0,3,8),false,(408943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[336, 15, 10, 378, 85, 345],⟨areaIndex (0,8,9),false,(58353/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[337, 16, 11, 379, 343, 341],⟨areaIndex (1,2,8),false,(250231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[338, 17, 12, 380, 338],⟨areaIndex (1,8,9),false,(504409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[298, 20, 373, 9, 261, 394],⟨areaIndex (0,5,8),true,(162729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[299, 21, 374, 10, 299],⟨areaIndex (2,3,8),false,(524641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[300, 22, 375, 11, 17, 18],⟨areaIndex (3,4,8),false,(500629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 365, 368, 88, 260, 52, 36],⟨areaIndex (0,7,9),true,(133461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[1, 366, 369, 89, 20, 16],⟨areaIndex (4,5,7),false,(12281/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(12281/50000)⟩, ⟨areaIndex (0,7,9),true,(133461/500000)⟩, ⟨areaIndex (3,4,8),false,(500629/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(524641/1000000)⟩, ⟨areaIndex (0,5,8),true,(162729/1000000)⟩, ⟨areaIndex (1,8,9),false,(504409/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(250231/500000)⟩, ⟨areaIndex (0,8,9),false,(58353/125000)⟩, ⟨areaIndex (0,3,8),false,(408943/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(129863/250000)⟩, ⟨areaIndex (1,2,7),false,(628129/1000000)⟩, ⟨areaIndex (0,7,9),false,(486441/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[392, 31],⟨areaIndex (0,4,9),true,(44077/62500)⟩⟩, .regular ⟨.polynomial 34,[34, 371],⟨areaIndex (1,3,4),true,(353943/500000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 372],⟨areaIndex (1,3,5),true,(353943/500000)⟩⟩, .regular ⟨.polynomial 36,[36, 34],⟨areaIndex (1,4,9),true,(180067/250000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 374],⟨areaIndex (2,3,5),true,(737511/1000000)⟩⟩, .regular ⟨.polynomial 52,[360, 42, 9],⟨areaIndex (3,5,8),false,(519053/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[359, 7, 372],⟨areaIndex (0,4,7),false,(104043/200000)⟩⟩, .regular ⟨.polynomial 2,[11, 399, 48],⟨areaIndex (0,5,7),true,(22443/62500)⟩⟩,
   .regular ⟨.polynomial 39,[27, 394, 387],⟨areaIndex (1,2,4),true,(171993/500000)⟩⟩, .regular ⟨.polynomial 43,[418, 6, 415, 53, 316],⟨areaIndex (1,2,5),true,(63977/250000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 391, 400, 5, 32],⟨areaIndex (1,2,3),true,(67079/500000)⟩⟩, .regular ⟨.polynomial 59,[0, 382, 8, 392, 314],⟨areaIndex (1,3,9),true,(113851/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(113851/1000000)⟩, ⟨areaIndex (1,2,3),true,(67079/500000)⟩, ⟨areaIndex (1,2,5),true,(63977/250000)⟩,
   ⟨areaIndex (1,2,4),true,(171993/500000)⟩, ⟨areaIndex (0,5,7),true,(22443/62500)⟩, ⟨areaIndex (0,4,7),false,(104043/200000)⟩,
   ⟨areaIndex (3,5,8),false,(519053/1000000)⟩, ⟨areaIndex (2,3,5),true,(737511/1000000)⟩, ⟨areaIndex (1,4,9),true,(180067/250000)⟩,
   ⟨areaIndex (1,3,5),true,(353943/500000)⟩, ⟨areaIndex (1,3,4),true,(353943/500000)⟩, ⟨areaIndex (0,4,9),true,(44077/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 55,[7, 382, 26, 385, 6],⟨areaIndex (2,3,7),true,(90997/500000)⟩⟩, .regular ⟨.polynomial 57,[5, 383, 405, 386, 25],⟨areaIndex (5,7,8),true,(51693/500000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 378, 6, 380, 25],⟨areaIndex (4,5,7),true,(125377/1000000)⟩⟩, .regular ⟨.polynomial 46,[394, 40, 393, 89, 18],⟨areaIndex (4,5,8),true,(102847/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[380, 133, 382, 20, 40, 408, 16],⟨areaIndex (0,8,9),true,(11071/50000)⟩⟩, .regular ⟨.polynomial 13,[52, 395, 387, 283, 409, 12, 32],⟨areaIndex (0,3,8),true,(198487/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[388, 17, 410, 392, 0, 384, 31],⟨areaIndex (0,3,7),true,(11127/62500)⟩⟩, .regular ⟨.polynomial 16,[389, 15, 52, 393, 35, 385, 32],⟨areaIndex (1,3,7),true,(97173/500000)⟩⟩,
   .regular ⟨.polynomial 18,[423, 6, 15, 412, 286, 390, 375],⟨areaIndex (2,7,8),true,(137673/1000000)⟩⟩, .regular ⟨.polynomial 58,[421, 376, 42],⟨areaIndex (0,4,5),false,(224333/500000)⟩⟩,
   .regular ⟨.polynomial 21,[377, 3, 395],⟨areaIndex (0,5,7),false,(121821/200000)⟩⟩, .regular ⟨.polynomial 49,[402, 401, 7],⟨areaIndex (2,4,5),true,(288847/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(288847/1000000)⟩, ⟨areaIndex (0,5,7),false,(121821/200000)⟩, ⟨areaIndex (0,4,5),false,(224333/500000)⟩,
   ⟨areaIndex (2,7,8),true,(137673/1000000)⟩, ⟨areaIndex (1,3,7),true,(97173/500000)⟩, ⟨areaIndex (0,3,7),true,(11127/62500)⟩,
   ⟨areaIndex (0,3,8),true,(198487/1000000)⟩, ⟨areaIndex (0,8,9),true,(11071/50000)⟩, ⟨areaIndex (4,5,8),true,(102847/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(125377/1000000)⟩, ⟨areaIndex (5,7,8),true,(51693/500000)⟩, ⟨areaIndex (2,3,7),true,(90997/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[397, 394, 10],⟨areaIndex (3,5,8),true,(144693/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 391, 389],⟨areaIndex (4,5,9),true,(311377/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[24],⟨areaIndex (0,1,4),false,(146057/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(688623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (3,4,5),false,(262489/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(711153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[386, 104, 147, 12, 439, 19, 21],⟨areaIndex (1,2,8),true,(158101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[387, 105, 148, 13, 124, 19, 27],⟨areaIndex (1,8,9),true,(62257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[387, 7, 36, 14, 10, 3],⟨areaIndex (4,5,8),false,(156531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[26, 400, 425, 150, 441, 31, 13],⟨areaIndex (1,3,8),true,(259877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[387, 400, 35, 133, 300, 374, 6],⟨areaIndex (2,5,7),false,(112667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 21, 427, 39, 438, 30, 22],⟨areaIndex (2,3,8),true,(11137/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11137/40000)⟩, ⟨areaIndex (2,5,7),false,(112667/200000)⟩, ⟨areaIndex (1,3,8),true,(259877/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(156531/500000)⟩, ⟨areaIndex (1,8,9),true,(62257/250000)⟩, ⟨areaIndex (1,2,8),true,(158101/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(711153/1000000)⟩, ⟨areaIndex (3,4,5),false,(262489/1000000)⟩, ⟨areaIndex (2,5,9),false,(688623/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(146057/500000)⟩, ⟨areaIndex (4,5,9),true,(311377/1000000)⟩, ⟨areaIndex (3,5,8),true,(144693/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[383, 110, 422, 2, 380, 410],⟨areaIndex (4,8,9),false,(260269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[381, 60, 5, 423, 384, 25],⟨areaIndex (1,3,8),false,(121191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[341, 13, 416, 2, 304, 437],⟨areaIndex (0,5,8),true,(81369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[342, 14, 417, 3, 342],⟨areaIndex (2,3,8),false,(262307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[343, 15, 418, 4, 10, 11],⟨areaIndex (3,4,8),false,(500507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[6, 27, 20, 419, 422, 412, 410],⟨areaIndex (3,8,9),true,(17307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 409, 412, 132, 304, 41, 25],⟨areaIndex (0,7,9),true,(33379/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 410, 413, 133, 14, 10],⟨areaIndex (4,5,7),false,(49099/200000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 414],⟨areaIndex (2,3,5),true,(737523/1000000)⟩⟩, .regular ⟨.polynomial 52,[400, 27, 6],⟨areaIndex (3,5,8),false,(8108/15625)⟩⟩,
   .regular ⟨.polynomial 1,[399, 3, 412],⟨areaIndex (0,4,7),false,(104021/200000)⟩⟩, .regular ⟨.polynomial 2,[8, 439, 33],⟨areaIndex (0,5,7),true,(89781/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(89781/250000)⟩, ⟨areaIndex (0,4,7),false,(104021/200000)⟩, ⟨areaIndex (3,5,8),false,(8108/15625)⟩,
   ⟨areaIndex (2,3,5),true,(737523/1000000)⟩, ⟨areaIndex (4,5,7),false,(49099/200000)⟩, ⟨areaIndex (0,7,9),true,(33379/125000)⟩,
   ⟨areaIndex (3,8,9),true,(17307/125000)⟩, ⟨areaIndex (3,4,8),false,(500507/1000000)⟩, ⟨areaIndex (2,3,8),false,(262307/500000)⟩,
   ⟨areaIndex (0,5,8),true,(81369/500000)⟩, ⟨areaIndex (1,3,8),false,(121191/250000)⟩, ⟨areaIndex (4,8,9),false,(260269/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 39,[17, 434, 427],⟨areaIndex (1,2,4),true,(344101/1000000)⟩⟩, .regular ⟨.polynomial 43,[458, 46, 455, 38, 356],⟨areaIndex (1,2,5),true,(51183/200000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 431, 440, 5, 22],⟨areaIndex (1,2,3),true,(26833/200000)⟩⟩, .regular ⟨.polynomial 59,[0, 422, 48, 432, 354],⟨areaIndex (1,3,9),true,(113853/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 422, 16, 425, 6],⟨areaIndex (2,3,7),true,(182079/1000000)⟩⟩, .regular ⟨.polynomial 57,[5, 423, 445, 426, 65],⟨areaIndex (5,7,8),true,(51697/500000)⟩⟩,
   .regular ⟨.polynomial 11,[153, 418, 6, 420, 65],⟨areaIndex (4,5,7),true,(15673/125000)⟩⟩, .regular ⟨.polynomial 46,[434, 30, 433, 129, 15],⟨areaIndex (4,5,8),true,(102857/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[420, 173, 422, 17, 30, 448, 12],⟨areaIndex (0,8,9),true,(44309/200000)⟩⟩, .regular ⟨.polynomial 13,[38, 435, 427, 323, 449, 12, 22],⟨areaIndex (0,3,8),true,(49633/250000)⟩⟩,
   .regular ⟨.polynomial 48,[86, 16, 424, 24, 54, 428, 17],⟨areaIndex (1,7,9),true,(263461/1000000)⟩⟩, .regular ⟨.polynomial 15,[429, 58, 451, 433, 1, 425, 22],⟨areaIndex (0,3,7),true,(178083/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(178083/1000000)⟩, ⟨areaIndex (1,7,9),true,(263461/1000000)⟩, ⟨areaIndex (0,3,8),true,(49633/250000)⟩,
   ⟨areaIndex (0,8,9),true,(44309/200000)⟩, ⟨areaIndex (4,5,8),true,(102857/1000000)⟩, ⟨areaIndex (4,5,7),true,(15673/125000)⟩,
   ⟨areaIndex (5,7,8),true,(51697/500000)⟩, ⟨areaIndex (2,3,7),true,(182079/1000000)⟩, ⟨areaIndex (1,3,9),true,(113853/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(26833/200000)⟩, ⟨areaIndex (1,2,5),true,(51183/200000)⟩, ⟨areaIndex (1,2,4),true,(344101/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 16,[430, 56, 93, 434, 26, 426, 23],⟨areaIndex (1,3,7),true,(38883/200000)⟩⟩, .regular ⟨.polynomial 18,[464, 7, 16, 453, 327, 431, 416],⟨areaIndex (2,7,8),true,(34419/250000)⟩⟩,
   .regular ⟨.polynomial 58,[462, 417, 33],⟨areaIndex (0,4,5),false,(224313/500000)⟩⟩, .regular ⟨.polynomial 21,[418, 3, 436],⟨areaIndex (0,5,7),false,(304527/500000)⟩⟩,
   .regular ⟨.polynomial 49,[443, 442, 8],⟨areaIndex (2,4,5),true,(288857/1000000)⟩⟩, .regular ⟨.polynomial 62,[443, 3, 11],⟨areaIndex (2,5,7),true,(33407/100000)⟩⟩,
   .regular ⟨.polynomial 50,[439, 436, 12],⟨areaIndex (3,5,8),true,(144697/500000)⟩⟩, .regular ⟨.polynomial 26,[12, 433, 431],⟨areaIndex (4,5,9),true,(38923/125000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(86077/125000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (3,4,5),false,(262477/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(711143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[427, 161, 170, 11, 378, 44],⟨areaIndex (0,1,7),false,(26463/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(26463/100000)⟩, ⟨areaIndex (2,3,4),false,(711143/1000000)⟩, ⟨areaIndex (3,4,5),false,(262477/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(86077/125000)⟩, ⟨areaIndex (4,5,9),true,(38923/125000)⟩, ⟨areaIndex (3,5,8),true,(144697/500000)⟩,
   ⟨areaIndex (2,5,7),true,(33407/100000)⟩, ⟨areaIndex (2,4,5),true,(288857/1000000)⟩, ⟨areaIndex (0,5,7),false,(304527/500000)⟩,
   ⟨areaIndex (0,4,5),false,(224313/500000)⟩, ⟨areaIndex (2,7,8),true,(34419/250000)⟩, ⟨areaIndex (1,3,7),true,(38883/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[428, 146, 189, 14, 379, 45],⟨areaIndex (0,1,8),false,(39229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[429, 147, 190, 15, 482, 22, 24],⟨areaIndex (1,2,8),true,(158143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[429, 7, 35, 16, 11, 4],⟨areaIndex (4,5,8),false,(313011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[28, 442, 467, 192, 483, 73, 14],⟨areaIndex (1,3,8),true,(129957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[429, 442, 33, 175, 342, 416, 7],⟨areaIndex (2,5,7),false,(281661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 23, 469, 38, 480, 32, 24],⟨areaIndex (2,3,8),true,(278493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[425, 152, 464, 2, 422, 452],⟨areaIndex (4,8,9),false,(520501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[423, 445, 20, 107, 426, 27],⟨areaIndex (1,3,7),false,(228199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[383, 453, 14, 27, 489, 488, 486],⟨areaIndex (0,1,7),true,(114421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[384, 14, 459, 3, 347, 480],⟨areaIndex (0,5,8),true,(8137/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[385, 15, 460, 4, 385],⟨areaIndex (2,3,8),false,(262303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[386, 16, 461, 5, 12, 13],⟨areaIndex (3,4,8),false,(31279/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(31279/62500)⟩, ⟨areaIndex (2,3,8),false,(262303/500000)⟩, ⟨areaIndex (0,5,8),true,(8137/50000)⟩,
   ⟨areaIndex (0,1,7),true,(114421/1000000)⟩, ⟨areaIndex (1,3,7),false,(228199/500000)⟩, ⟨areaIndex (4,8,9),false,(520501/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(278493/1000000)⟩, ⟨areaIndex (2,5,7),false,(281661/500000)⟩, ⟨areaIndex (1,3,8),true,(129957/500000)⟩,
   ⟨areaIndex (4,5,8),false,(313011/1000000)⟩, ⟨areaIndex (1,2,8),true,(158143/1000000)⟩, ⟨areaIndex (0,1,8),false,(39229/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 30, 22, 462, 465, 455, 453],⟨areaIndex (3,8,9),true,(69229/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 452, 455, 175, 347, 84, 28],⟨areaIndex (0,7,9),true,(66767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 453, 456, 176, 16, 11],⟨areaIndex (4,5,7),false,(49091/200000)⟩⟩, .regular ⟨.polynomial 37,[25, 457],⟨areaIndex (2,3,5),true,(368763/500000)⟩⟩,
   .regular ⟨.polynomial 52,[443, 30, 6],⟨areaIndex (3,5,8),false,(103773/200000)⟩⟩, .regular ⟨.polynomial 1,[442, 3, 455],⟨areaIndex (0,4,7),false,(520069/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 482, 36],⟨areaIndex (0,5,7),true,(179567/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 477, 470],⟨areaIndex (1,2,4),true,(344143/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[501, 89, 498, 41, 399],⟨areaIndex (1,2,5),true,(255917/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 474, 483, 5, 24],⟨areaIndex (1,2,3),true,(134167/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 465, 91, 475, 397],⟨areaIndex (1,3,9),true,(56927/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 465, 17, 468, 6],⟨areaIndex (2,3,7),true,(45527/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(45527/250000)⟩, ⟨areaIndex (1,3,9),true,(56927/500000)⟩, ⟨areaIndex (1,2,3),true,(134167/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(255917/1000000)⟩, ⟨areaIndex (1,2,4),true,(344143/1000000)⟩, ⟨areaIndex (0,5,7),true,(179567/500000)⟩,
   ⟨areaIndex (0,4,7),false,(520069/1000000)⟩, ⟨areaIndex (3,5,8),false,(103773/200000)⟩, ⟨areaIndex (2,3,5),true,(368763/500000)⟩,
   ⟨areaIndex (4,5,7),false,(49091/200000)⟩, ⟨areaIndex (0,7,9),true,(66767/250000)⟩, ⟨areaIndex (3,8,9),true,(69229/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[5, 466, 488, 469, 108],⟨areaIndex (5,7,8),true,(103397/1000000)⟩⟩, .regular ⟨.polynomial 11,[196, 461, 6, 463, 108],⟨areaIndex (4,5,7),true,(62693/500000)⟩⟩,
   .regular ⟨.polynomial 63,[478, 462, 32, 464, 11],⟨areaIndex (2,7,9),true,(161811/1000000)⟩⟩, .regular ⟨.polynomial 46,[478, 32, 477, 173, 16],⟨areaIndex (4,5,8),true,(5143/50000)⟩⟩,
   .regular ⟨.polynomial 47,[464, 217, 466, 18, 32, 492, 13],⟨areaIndex (0,8,9),true,(13849/62500)⟩⟩, .regular ⟨.polynomial 13,[41, 479, 471, 367, 493, 13, 24],⟨areaIndex (0,3,8),true,(39709/200000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 17, 468, 26, 98, 472, 18],⟨areaIndex (1,7,9),true,(65873/250000)⟩⟩, .regular ⟨.polynomial 15,[473, 102, 495, 477, 1, 469, 24],⟨areaIndex (0,3,7),true,(89049/500000)⟩⟩,
   .regular ⟨.polynomial 16,[474, 100, 137, 478, 28, 470, 25],⟨areaIndex (1,3,7),true,(48609/250000)⟩⟩, .regular ⟨.polynomial 18,[508, 8, 17, 497, 371, 475, 460],⟨areaIndex (2,7,8),true,(137677/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[506, 461, 36],⟨areaIndex (0,4,5),false,(224307/500000)⟩⟩, .regular ⟨.polynomial 21,[462, 3, 480],⟨areaIndex (0,5,7),false,(609039/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(609039/1000000)⟩, ⟨areaIndex (0,4,5),false,(224307/500000)⟩, ⟨areaIndex (2,7,8),true,(137677/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(48609/250000)⟩, ⟨areaIndex (0,3,7),true,(89049/500000)⟩, ⟨areaIndex (1,7,9),true,(65873/250000)⟩,
   ⟨areaIndex (0,3,8),true,(39709/200000)⟩, ⟨areaIndex (0,8,9),true,(13849/62500)⟩, ⟨areaIndex (4,5,8),true,(5143/50000)⟩,
   ⟨areaIndex (2,7,9),true,(161811/1000000)⟩, ⟨areaIndex (4,5,7),true,(62693/500000)⟩, ⟨areaIndex (5,7,8),true,(103397/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 64,[463, 6, 26],⟨areaIndex (3,5,8),false,(129713/250000)⟩⟩, .regular ⟨.polynomial 49,[488, 487, 9],⟨areaIndex (2,4,5),true,(14443/50000)⟩⟩,
   .regular ⟨.polynomial 65,[490, 11, 476],⟨areaIndex (2,4,9),true,(347811/1000000)⟩⟩, .regular ⟨.polynomial 62,[489, 5, 14],⟨areaIndex (2,5,7),true,(167037/500000)⟩⟩,
   .regular ⟨.polynomial 50,[485, 482, 15],⟨areaIndex (3,5,8),true,(289397/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 479, 477],⟨areaIndex (4,5,9),true,(155693/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(344307/500000)⟩⟩, .regular ⟨.polynomial 66,[1],⟨areaIndex (3,4,9),false,(568751/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28],⟨areaIndex (3,4,5),false,(131237/500000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (2,3,4),false,(35557/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[474, 192, 235, 16, 527, 24, 26],⟨areaIndex (1,2,8),true,(158157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[475, 193, 236, 17, 212, 24, 115],⟨areaIndex (1,8,9),true,(15567/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(15567/62500)⟩, ⟨areaIndex (1,2,8),true,(158157/1000000)⟩, ⟨areaIndex (2,3,4),false,(35557/50000)⟩,
   ⟨areaIndex (3,4,5),false,(131237/500000)⟩, ⟨areaIndex (3,4,9),false,(568751/1000000)⟩, ⟨areaIndex (2,5,9),false,(344307/500000)⟩,
   ⟨areaIndex (4,5,9),true,(155693/500000)⟩, ⟨areaIndex (3,5,8),true,(289397/1000000)⟩, ⟨areaIndex (2,5,7),true,(167037/500000)⟩,
   ⟨areaIndex (2,4,9),true,(347811/1000000)⟩, ⟨areaIndex (2,4,5),true,(14443/50000)⟩, ⟨areaIndex (3,5,8),false,(129713/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[475, 7, 38, 18, 13, 3],⟨areaIndex (4,5,8),false,(78249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 488, 513, 238, 529, 119, 16],⟨areaIndex (1,3,8),true,(129963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[475, 488, 36, 221, 388, 462, 7],⟨areaIndex (2,5,7),false,(563317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 26, 515, 41, 526, 35, 27],⟨areaIndex (2,3,8),true,(69629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[471, 198, 510, 2, 514, 505, 13],⟨areaIndex (2,8,9),true,(168679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[472, 199, 511, 3, 469, 499],⟨areaIndex (4,8,9),false,(65061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[470, 492, 23, 154, 471, 10],⟨areaIndex (3,7,9),false,(21549/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[430, 14, 505, 3, 393, 526],⟨areaIndex (0,5,8),true,(162741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[431, 15, 506, 4, 35, 125],⟨areaIndex (1,5,8),true,(154239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[432, 16, 507, 5, 432],⟨areaIndex (2,3,8),false,(524603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[433, 17, 508, 6, 12, 13],⟨areaIndex (3,4,8),false,(10009/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 34, 25, 509, 512, 502, 500],⟨areaIndex (3,8,9),true,(138459/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(138459/1000000)⟩, ⟨areaIndex (3,4,8),false,(10009/20000)⟩, ⟨areaIndex (2,3,8),false,(524603/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(154239/1000000)⟩, ⟨areaIndex (0,5,8),true,(162741/1000000)⟩, ⟨areaIndex (3,7,9),false,(21549/50000)⟩,
   ⟨areaIndex (4,8,9),false,(65061/125000)⟩, ⟨areaIndex (2,8,9),true,(168679/1000000)⟩, ⟨areaIndex (2,3,8),true,(69629/250000)⟩,
   ⟨areaIndex (2,5,7),false,(563317/1000000)⟩, ⟨areaIndex (1,3,8),true,(129963/500000)⟩, ⟨areaIndex (4,5,8),false,(78249/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 499, 502, 222, 394, 131, 31],⟨areaIndex (0,7,9),true,(6677/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 500, 503, 223, 16, 12],⟨areaIndex (4,5,7),false,(245443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[25, 37, 504, 507, 46, 10],⟨areaIndex (2,3,7),true,(182117/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 505],⟨areaIndex (2,3,5),true,(737527/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[489, 3, 502],⟨areaIndex (0,4,7),false,(520057/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 529, 40],⟨areaIndex (0,5,7),true,(179569/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 524, 517],⟨areaIndex (1,2,4),true,(344157/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 172, 42],⟨areaIndex (1,5,7),true,(45709/125000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 20, 503],⟨areaIndex (1,5,9),true,(496311/1000000)⟩⟩, .regular ⟨.polynomial 69,[6, 521, 231],⟨areaIndex (2,3,4),true,(189977/500000)⟩⟩,
   .regular ⟨.polynomial 70,[520, 17, 505],⟨areaIndex (2,5,9),true,(354679/1000000)⟩⟩, .regular ⟨.polynomial 43,[552, 140, 549, 49, 450],⟨areaIndex (1,2,5),true,(127959/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(127959/500000)⟩, ⟨areaIndex (2,5,9),true,(354679/1000000)⟩, ⟨areaIndex (2,3,4),true,(189977/500000)⟩,
   ⟨areaIndex (1,5,9),true,(496311/1000000)⟩, ⟨areaIndex (1,5,7),true,(45709/125000)⟩, ⟨areaIndex (1,2,4),true,(344157/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(179569/500000)⟩, ⟨areaIndex (0,4,7),false,(520057/1000000)⟩, ⟨areaIndex (2,3,5),true,(737527/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(182117/1000000)⟩, ⟨areaIndex (4,5,7),false,(245443/1000000)⟩, ⟨areaIndex (0,7,9),true,(6677/25000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 44,[0, 525, 534, 8, 29],⟨areaIndex (1,2,3),true,(16771/125000)⟩⟩, .regular ⟨.polynomial 11,[244, 509, 7, 511, 156],⟨areaIndex (4,5,7),true,(125387/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[157, 12, 245, 510, 8],⟨areaIndex (4,7,9),false,(63903/250000)⟩⟩, .regular ⟨.polynomial 63,[527, 511, 35, 513, 13],⟨areaIndex (2,7,9),true,(161821/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[527, 35, 526, 222, 18],⟨areaIndex (4,5,8),true,(51431/500000)⟩⟩, .regular ⟨.polynomial 71,[242, 38, 148, 539, 493],⟨areaIndex (0,2,9),true,(56397/500000)⟩⟩,
   .regular ⟨.polynomial 47,[514, 267, 516, 22, 36, 542, 16],⟨areaIndex (0,8,9),true,(55399/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 529, 521, 417, 543, 15, 28],⟨areaIndex (0,3,8),true,(3971/20000)⟩⟩,
   .regular ⟨.polynomial 72,[560, 530, 551, 33, 558, 28, 498],⟨areaIndex (0,2,8),true,(151207/1000000)⟩⟩, .regular ⟨.polynomial 14,[164, 22, 519, 1, 152, 523, 252],⟨areaIndex (3,8,9),false,(537193/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 22, 520, 32, 150, 524, 23],⟨areaIndex (1,7,9),true,(131751/500000)⟩⟩, .regular ⟨.polynomial 15,[525, 154, 547, 529, 3, 521, 29],⟨areaIndex (0,3,7),true,(178103/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(178103/1000000)⟩, ⟨areaIndex (1,7,9),true,(131751/500000)⟩, ⟨areaIndex (3,8,9),false,(537193/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(151207/1000000)⟩, ⟨areaIndex (0,3,8),true,(3971/20000)⟩, ⟨areaIndex (0,8,9),true,(55399/250000)⟩,
   ⟨areaIndex (0,2,9),true,(56397/500000)⟩, ⟨areaIndex (4,5,8),true,(51431/500000)⟩, ⟨areaIndex (2,7,9),true,(161821/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(63903/250000)⟩, ⟨areaIndex (4,5,7),true,(125387/1000000)⟩, ⟨areaIndex (1,2,3),true,(16771/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 16,[526, 152, 189, 530, 34, 522, 30],⟨areaIndex (1,3,7),true,(194443/1000000)⟩⟩, .regular ⟨.polynomial 58,[557, 512, 40],⟨areaIndex (0,4,5),false,(448611/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[513, 2, 531],⟨areaIndex (0,5,7),false,(304517/500000)⟩⟩, .regular ⟨.polynomial 64,[514, 7, 46],⟨areaIndex (0,5,8),false,(39219/100000)⟩⟩,
   .regular ⟨.polynomial 64,[515, 8, 32],⟨areaIndex (3,5,8),false,(259423/500000)⟩⟩, .regular ⟨.polynomial 73,[5, 172, 34],⟨areaIndex (0,3,9),false,(369659/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 554, 529],⟨areaIndex (0,4,8),false,(334057/1000000)⟩⟩, .regular ⟨.polynomial 74,[35, 12, 526],⟨areaIndex (0,5,9),true,(477337/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[162, 510, 47],⟨areaIndex (1,4,5),false,(544759/1000000)⟩⟩, .regular ⟨.polynomial 49,[544, 543, 16],⟨areaIndex (2,4,5),true,(144431/500000)⟩⟩,
   .regular ⟨.polynomial 65,[546, 18, 532],⟨areaIndex (2,4,9),true,(347821/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 533, 531],⟨areaIndex (4,5,9),true,(311387/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(311387/1000000)⟩, ⟨areaIndex (2,4,9),true,(347821/1000000)⟩, ⟨areaIndex (2,4,5),true,(144431/500000)⟩,
   ⟨areaIndex (1,4,5),false,(544759/1000000)⟩, ⟨areaIndex (0,5,9),true,(477337/1000000)⟩, ⟨areaIndex (0,4,8),false,(334057/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(369659/500000)⟩, ⟨areaIndex (3,5,8),false,(259423/500000)⟩, ⟨areaIndex (0,5,8),false,(39219/100000)⟩,
   ⟨areaIndex (0,5,7),false,(304517/500000)⟩, ⟨areaIndex (0,4,5),false,(448611/1000000)⟩, ⟨areaIndex (1,3,7),true,(194443/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 76,[2],⟨areaIndex (2,4,9),false,(355569/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(688613/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[2],⟨areaIndex (3,4,9),false,(91/160)⟩⟩, .regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(262473/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(355569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[529, 247, 290, 21, 582, 28, 34],⟨areaIndex (1,2,8),true,(79081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[530, 248, 291, 22, 267, 79, 170],⟨areaIndex (1,8,9),true,(9963/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[530, 548, 37, 19, 581, 521],⟨areaIndex (1,5,7),false,(168837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[531, 63, 48, 24, 582, 522],⟨areaIndex (1,5,8),false,(205321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[532, 64, 49, 25, 443, 480],⟨areaIndex (2,5,8),false,(38723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[533, 65, 50, 26, 20, 6],⟨areaIndex (4,5,8),false,(9781/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[42, 546, 571, 296, 587, 177, 22],⟨areaIndex (1,3,8),true,(25993/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25993/100000)⟩, ⟨areaIndex (4,5,8),false,(9781/31250)⟩, ⟨areaIndex (2,5,8),false,(38723/125000)⟩,
   ⟨areaIndex (1,5,8),false,(205321/500000)⟩, ⟨areaIndex (1,5,7),false,(168837/250000)⟩, ⟨areaIndex (1,8,9),true,(9963/40000)⟩,
   ⟨areaIndex (1,2,8),true,(79081/500000)⟩, ⟨areaIndex (2,3,4),false,(355569/500000)⟩, ⟨areaIndex (3,4,5),false,(262473/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(91/160)⟩, ⟨areaIndex (2,5,9),false,(688613/1000000)⟩, ⟨areaIndex (2,4,9),false,(355569/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[533, 546, 47, 279, 587, 524],⟨areaIndex (1,4,7),false,(25671/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,8, false⟩,[534, 547, 48, 280, 465, 567, 186],⟨areaIndex (1,7,8),false,(259369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[535, 548, 49, 281, 584, 13],⟨areaIndex (2,4,7),false,(382361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[536, 549, 50, 282, 449, 523, 13],⟨areaIndex (2,5,7),false,(140829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[537, 550, 51, 283, 20, 521],⟨areaIndex (5,7,9),false,(267739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,4, false⟩,[26, 88, 577, 57, 592, 572, 4],⟨areaIndex (1,4,8),false,(307119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[27, 89, 578, 58, 589, 50, 51],⟨areaIndex (2,3,8),true,(278523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[534, 261, 573, 7, 577, 568, 20],⟨areaIndex (2,8,9),true,(168683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[535, 262, 574, 8, 532, 562],⟨areaIndex (4,8,9),false,(130121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[536, 263, 575, 9, 216, 558, 555],⟨areaIndex (7,8,9),false,(65477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[534, 556, 35, 218, 541, 17, 571],⟨areaIndex (2,3,7),false,(88663/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[535, 557, 36, 219, 539, 22],⟨areaIndex (2,7,9),false,(92319/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(92319/200000)⟩, ⟨areaIndex (2,3,7),false,(88663/200000)⟩, ⟨areaIndex (7,8,9),false,(65477/250000)⟩,
   ⟨areaIndex (4,8,9),false,(130121/250000)⟩, ⟨areaIndex (2,8,9),true,(168683/1000000)⟩, ⟨areaIndex (2,3,8),true,(278523/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(307119/1000000)⟩, ⟨areaIndex (5,7,9),false,(267739/1000000)⟩, ⟨areaIndex (2,5,7),false,(140829/250000)⟩,
   ⟨areaIndex (2,4,7),false,(382361/1000000)⟩, ⟨areaIndex (1,7,8),false,(259369/1000000)⟩, ⟨areaIndex (1,4,7),false,(25671/50000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,3,8, false⟩,[536, 558, 37, 220, 12, 61, 60],⟨areaIndex (3,7,8),false,(104759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[537, 559, 38, 221, 538, 22],⟨areaIndex (3,7,9),false,(215489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[497, 81, 572, 7, 52, 534],⟨areaIndex (2,4,8),false,(63401/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,7, true⟩,[498, 82, 573, 8, 60, 11],⟨areaIndex (2,7,8),false,(61429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[499, 83, 574, 9, 537, 26],⟨areaIndex (2,8,9),false,(88683/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[500, 84, 575, 10, 24, 25],⟨areaIndex (3,4,8),false,(100089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[501, 85, 576, 11, 28, 569],⟨areaIndex (5,8,9),false,(188969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, false⟩,[29, 562, 11, 577, 16, 65, 565],⟨areaIndex (4,7,8),false,(284623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[2, 567, 570, 290, 603, 602, 47],⟨areaIndex (0,2,7),true,(26011/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[3, 568, 571, 291, 209, 318],⟨areaIndex (0,7,8),false,(113353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[4, 569, 572, 292, 464, 201, 51],⟨areaIndex (0,7,9),true,(66771/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[5, 570, 573, 293, 58, 64, 29],⟨areaIndex (1,2,7),true,(178217/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(178217/1000000)⟩, ⟨areaIndex (0,7,9),true,(66771/250000)⟩, ⟨areaIndex (0,7,8),false,(113353/500000)⟩,
   ⟨areaIndex (0,2,7),true,(26011/125000)⟩, ⟨areaIndex (4,7,8),false,(284623/1000000)⟩, ⟨areaIndex (5,8,9),false,(188969/500000)⟩,
   ⟨areaIndex (3,4,8),false,(100089/200000)⟩, ⟨areaIndex (2,8,9),false,(88683/200000)⟩, ⟨areaIndex (2,7,8),false,(61429/200000)⟩,
   ⟨areaIndex (2,4,8),false,(63401/200000)⟩, ⟨areaIndex (3,7,9),false,(215489/500000)⟩, ⟨areaIndex (3,7,8),false,(104759/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[6, 571, 574, 294, 6],⟨areaIndex (3,4,7),false,(62889/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[7, 572, 575, 295, 582, 44],⟨areaIndex (3,5,7),false,(12349/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[8, 573, 576, 296, 34, 27],⟨areaIndex (4,5,7),false,(767/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[46, 110, 577, 580, 71, 20],⟨areaIndex (2,3,7),true,(4553/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, true⟩,[19, 239, 574, 575, 29, 9],⟨areaIndex (5,7,8),false,(297259/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(297259/1000000)⟩, ⟨areaIndex (2,3,7),true,(4553/25000)⟩, ⟨areaIndex (4,5,7),false,(767/3125)⟩,
   ⟨areaIndex (3,5,7),false,(12349/40000)⟩, ⟨areaIndex (3,4,7),false,(62889/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(22216217247/100000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(13901207113/125000000000)⟩, ⟨areaIndex (0,1,4),false,(146057/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(307047234231/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(114421/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(26463/100000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(39229/200000)⟩,
   ⟨areaIndex (0,1,9),true,(99663/1000000)⟩, ⟨areaIndex (0,1,9),false,(182163/500000)⟩, ⟨areaIndex (0,2,3),true,(3912706053/15625000000)⟩,
   ⟨areaIndex (0,2,3),false,(166699797741/200000000000)⟩, ⟨areaIndex (0,2,4),true,(71617984469/200000000000)⟩, ⟨areaIndex (0,2,4),false,(210595090161/250000000000)⟩,
   ⟨areaIndex (0,2,5),true,(287027/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(26011/125000)⟩,
   ⟨areaIndex (0,2,7),false,(10829/15625)⟩, ⟨areaIndex (0,2,8),true,(151207/1000000)⟩, ⟨areaIndex (0,2,8),false,(129863/250000)⟩,
   ⟨areaIndex (0,2,9),true,(56397/500000)⟩, ⟨areaIndex (0,2,9),false,(85857514407/125000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(417608719147/500000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(178103/1000000)⟩, ⟨areaIndex (0,3,7),false,(40667/100000)⟩, ⟨areaIndex (0,3,8),true,(3971/20000)⟩,
   ⟨areaIndex (0,3,8),false,(408943/1000000)⟩, ⟨areaIndex (0,3,9),true,(37047/250000)⟩, ⟨areaIndex (0,3,9),false,(369659/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(448611/1000000)⟩, ⟨areaIndex (0,4,7),true,(59341/200000)⟩,
   ⟨areaIndex (0,4,7),false,(520057/1000000)⟩, ⟨areaIndex (0,4,8),true,(22141/200000)⟩, ⟨areaIndex (0,4,8),false,(334057/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(44077/62500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(179569/500000)⟩,
   ⟨areaIndex (0,5,7),false,(304517/500000)⟩, ⟨areaIndex (0,5,8),true,(162741/1000000)⟩, ⟨areaIndex (0,5,8),false,(39219/100000)⟩,
   ⟨areaIndex (0,5,9),true,(477337/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(113353/500000)⟩, ⟨areaIndex (0,7,9),true,(66771/250000)⟩, ⟨areaIndex (0,7,9),false,(486441/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(55399/250000)⟩, ⟨areaIndex (0,8,9),false,(58353/125000)⟩, ⟨areaIndex (1,2,3),true,(16771/125000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(344157/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(127959/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(178217/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(628129/1000000)⟩, ⟨areaIndex (1,2,8),true,(79081/500000)⟩, ⟨areaIndex (1,2,8),false,(250231/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(287333544883/500000000000)⟩, ⟨areaIndex (1,3,4),true,(353943/500000)⟩,
   ⟨areaIndex (1,3,4),false,(21879182057/25000000000)⟩, ⟨areaIndex (1,3,5),true,(353943/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(194443/1000000)⟩, ⟨areaIndex (1,3,7),false,(228199/500000)⟩, ⟨areaIndex (1,3,8),true,(25993/100000)⟩,
   ⟨areaIndex (1,3,8),false,(121191/250000)⟩, ⟨areaIndex (1,3,9),true,(56927/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(17892401113/125000000000)⟩, ⟨areaIndex (1,4,5),false,(544759/1000000)⟩, ⟨areaIndex (1,4,7),true,(73509/250000)⟩,
   ⟨areaIndex (1,4,7),false,(25671/50000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(307119/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(180067/250000)⟩, ⟨areaIndex (1,4,9),false,(111098792887/125000000000)⟩, ⟨areaIndex (1,5,7),true,(45709/125000)⟩,
   ⟨areaIndex (1,5,7),false,(168837/250000)⟩, ⟨areaIndex (1,5,8),true,(154239/1000000)⟩, ⟨areaIndex (1,5,8),false,(205321/500000)⟩,
   ⟨areaIndex (1,5,9),true,(496311/1000000)⟩, ⟨areaIndex (1,5,9),false,(194517875157/200000000000)⟩, ⟨areaIndex (1,7,8),true,(27009/250000)⟩,
   ⟨areaIndex (1,7,8),false,(259369/1000000)⟩, ⟨areaIndex (1,7,9),true,(131751/500000)⟩, ⟨areaIndex (1,7,9),false,(100351/200000)⟩,
   ⟨areaIndex (1,8,9),true,(9963/40000)⟩, ⟨areaIndex (1,8,9),false,(504409/1000000)⟩, ⟨areaIndex (2,3,4),true,(189977/500000)⟩,
   ⟨areaIndex (2,3,4),false,(355569/500000)⟩, ⟨areaIndex (2,3,5),true,(737527/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(4553/25000)⟩, ⟨areaIndex (2,3,7),false,(88663/200000)⟩, ⟨areaIndex (2,3,8),true,(278523/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(524603/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(214888401/488281250)⟩,
   ⟨areaIndex (2,4,5),true,(144431/500000)⟩, ⟨areaIndex (2,4,5),false,(153858508161/250000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(382361/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(63401/200000)⟩,
   ⟨areaIndex (2,4,9),true,(347821/1000000)⟩, ⟨areaIndex (2,4,9),false,(355569/500000)⟩, ⟨areaIndex (2,5,7),true,(167037/500000)⟩,
   ⟨areaIndex (2,5,7),false,(140829/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(38723/125000)⟩,
   ⟨areaIndex (2,5,9),true,(354679/1000000)⟩, ⟨areaIndex (2,5,9),false,(688613/1000000)⟩, ⟨areaIndex (2,7,8),true,(137677/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(61429/200000)⟩, ⟨areaIndex (2,7,9),true,(161821/1000000)⟩, ⟨areaIndex (2,7,9),false,(92319/200000)⟩,
   ⟨areaIndex (2,8,9),true,(168683/1000000)⟩, ⟨areaIndex (2,8,9),false,(88683/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(262473/1000000)⟩, ⟨areaIndex (3,4,7),true,(104837/1000000)⟩, ⟨areaIndex (3,4,7),false,(62889/200000)⟩,
   ⟨areaIndex (3,4,8),true,(290837/1000000)⟩, ⟨areaIndex (3,4,8),false,(100089/200000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(91/160)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(12349/40000)⟩,
   ⟨areaIndex (3,5,8),true,(289397/1000000)⟩, ⟨areaIndex (3,5,8),false,(259423/500000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(104759/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(215489/500000)⟩, ⟨areaIndex (3,8,9),true,(138459/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(537193/1000000)⟩, ⟨areaIndex (4,5,7),true,(125387/1000000)⟩, ⟨areaIndex (4,5,7),false,(767/3125)⟩,
   ⟨areaIndex (4,5,8),true,(51431/500000)⟩, ⟨areaIndex (4,5,8),false,(9781/31250)⟩, ⟨areaIndex (4,5,9),true,(311387/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(57100511/100000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(284623/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(63903/250000)⟩, ⟨areaIndex (4,8,9),true,(145691/500000)⟩,
   ⟨areaIndex (4,8,9),false,(130121/250000)⟩, ⟨areaIndex (5,7,8),true,(103397/1000000)⟩, ⟨areaIndex (5,7,8),false,(297259/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(267739/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(188969/500000)⟩, ⟨areaIndex (7,8,9),true,(52691/500000)⟩, ⟨areaIndex (7,8,9),false,(65477/250000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage0
