module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmppStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(579767594583/1000000000000)⟩, ⟨areaIndex (3,4,8),false,(4240578903/8000000000)⟩, ⟨areaIndex (2,5,9),false,(13838427407/15625000000)⟩,
   ⟨areaIndex (2,4,9),false,(773298554959/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(14984323/15625000)⟩, ⟨areaIndex (2,3,4),false,(821402051/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(194517875157/200000000000)⟩, ⟨areaIndex (1,4,9),false,(111098792887/125000000000)⟩, ⟨areaIndex (1,3,4),false,(21879182057/25000000000)⟩,
   ⟨areaIndex (1,2,9),false,(287333544883/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(417608719147/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(17892401113/125000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(14218923771/125000000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(183996190229/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(454267549/1953125000)⟩, ⟨areaIndex (0,2,4),true,(71617984469/200000000000)⟩, ⟨areaIndex (0,2,3),true,(3912706053/15625000000)⟩,
   ⟨areaIndex (0,1,9),true,(99227505783/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(13901207113/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (4240578903/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13838427407/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (773298554959/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (821402051/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (183996190229/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,5,7) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 3 4 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 3 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 4 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 4 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 0 3 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 9 1 3 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 0 2 3 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 1 3 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 0 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (5,7,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,4,7) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,5,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,2,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,4,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨0,5,7,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 7 2 5 8 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 8 1 2 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 5 0 7 8 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 3 7 2 4 5 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,4,5,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,5,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,5,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (0,3,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,3,4) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,3,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 7 1 3 5 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 7 2 3 5 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 5 9 2 3 7 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 7 8 2 3 5 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,2,4,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,2,5,7)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,3,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (0,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,3,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,5,7,8)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (1,5,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def terms94 : SignedPoly := [((1),[(0,4,5),(4,5,8)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,8)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation95 : Relation := .fan (0,4,9) 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (2,3,5) 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 0 9 3 5 7 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 1 2 0 3 4 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 2 8 0 1 5 9

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 3 8 0 1 2 5

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 3 8 0 5 7 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 7 8 0 3 5 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 7 9 0 2 5 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,3,5,7)

def clause110 : Clause := [(relation110.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hbox hs,
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hs,
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 56, 29],⟨areaIndex (0,4,7),false,(324609/500000)⟩⟩, .regular ⟨.polynomial 1,[51, 49, 19],⟨areaIndex (0,5,7),true,(299751/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 33, 19],⟨areaIndex (2,5,7),false,(34983/50000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 19],⟨areaIndex (2,8,9),false,(25683/50000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 52, 60, 56, 3],⟨areaIndex (0,3,8),true,(112737/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 56, 60, 58, 19],⟨areaIndex (0,7,9),true,(108341/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 0, 57, 54, 5],⟨areaIndex (0,8,9),true,(57467/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 51, 53, 52, 14],⟨areaIndex (1,2,3),true,(101811/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 35, 66, 44, 13],⟨areaIndex (0,3,9),true,(106927/1000000)⟩⟩, .regular ⟨.polynomial 9,[67, 34, 4, 38, 10],⟨areaIndex (0,3,7),true,(7077/50000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 38, 68, 51, 18],⟨areaIndex (0,4,8),true,(109201/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 31, 64, 38, 23],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25703/250000)⟩, ⟨areaIndex (0,4,8),true,(109201/1000000)⟩, ⟨areaIndex (0,3,7),true,(7077/50000)⟩,
   ⟨areaIndex (0,3,9),true,(106927/1000000)⟩, ⟨areaIndex (1,2,3),true,(101811/1000000)⟩, ⟨areaIndex (0,8,9),true,(57467/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108341/1000000)⟩, ⟨areaIndex (0,3,8),true,(112737/1000000)⟩, ⟨areaIndex (2,8,9),false,(25683/50000)⟩,
   ⟨areaIndex (2,5,7),false,(34983/50000)⟩, ⟨areaIndex (0,5,7),true,(299751/1000000)⟩, ⟨areaIndex (0,4,7),false,(324609/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 28, 61, 45, 14],⟨areaIndex (0,5,8),true,(146143/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 39, 45, 43, 17],⟨areaIndex (4,5,9),true,(94357/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 30, 47, 33, 10],⟨areaIndex (4,5,8),true,(101027/1000000)⟩⟩, .regular ⟨.polynomial 15,[78, 47, 64, 61, 21],⟨areaIndex (0,2,9),true,(27433/200000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 43, 56, 52, 19],⟨areaIndex (1,3,9),true,(94647/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 3, 49, 44, 20],⟨areaIndex (3,5,9),true,(9481/100000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 9, 35, 76, 4, 8, 31],⟨areaIndex (4,7,9),true,(24951/250000)⟩⟩, .regular ⟨.polynomial 19,[7, 12, 40, 10, 44, 70, 20],⟨areaIndex (0,7,9),true,(162813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 65, 44, 63, 2, 62, 27],⟨areaIndex (3,5,7),true,(117357/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 54, 46, 81, 69, 58, 18],⟨areaIndex (0,3,8),true,(17747/125000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 49, 39, 80, 2, 52, 33],⟨areaIndex (3,4,7),true,(3819/31250)⟩⟩, .regular ⟨.polynomial 23,[76, 46, 4, 1, 74, 48, 24],⟨areaIndex (0,7,9),true,(98721/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(98721/500000)⟩, ⟨areaIndex (3,4,7),true,(3819/31250)⟩, ⟨areaIndex (0,3,8),true,(17747/125000)⟩,
   ⟨areaIndex (3,5,7),true,(117357/1000000)⟩, ⟨areaIndex (0,7,9),true,(162813/1000000)⟩, ⟨areaIndex (4,7,9),true,(24951/250000)⟩,
   ⟨areaIndex (3,5,9),true,(9481/100000)⟩, ⟨areaIndex (1,3,9),true,(94647/1000000)⟩, ⟨areaIndex (0,2,9),true,(27433/200000)⟩,
   ⟨areaIndex (4,5,8),true,(101027/1000000)⟩, ⟨areaIndex (4,5,9),true,(94357/1000000)⟩, ⟨areaIndex (0,5,8),true,(146143/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[91, 43, 2, 64, 88, 51, 36],⟨areaIndex (1,3,8),true,(169693/1000000)⟩⟩, .regular ⟨.polynomial 25,[50, 76, 73, 52, 3, 6, 25],⟨areaIndex (0,3,7),true,(75341/500000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 66, 64, 53, 1, 7, 26],⟨areaIndex (1,3,7),true,(155453/1000000)⟩⟩, .regular ⟨.polynomial 27,[89, 44, 1, 59, 86, 9, 38],⟨areaIndex (2,3,7),true,(33019/200000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 49, 73, 76, 94, 53, 42],⟨areaIndex (1,7,8),true,(10649/100000)⟩⟩, .regular ⟨.polynomial 29,[91, 47, 66, 77, 89, 54, 42],⟨areaIndex (2,7,8),true,(124367/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 78, 81, 55, 21, 51, 44],⟨areaIndex (7,8,9),true,(99537/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 48, 61, 7, 85, 55, 44],⟨areaIndex (4,7,9),true,(104021/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[46, 6, 9],⟨areaIndex (0,4,7),false,(70291/125000)⟩⟩, .regular ⟨.polynomial 33,[22, 81, 54],⟨areaIndex (0,4,7),true,(295201/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 82, 52],⟨areaIndex (0,5,7),true,(332143/1000000)⟩⟩, .regular ⟨.polynomial 35,[46, 11, 52],⟨areaIndex (0,5,7),false,(117939/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(117939/200000)⟩, ⟨areaIndex (0,5,7),true,(332143/1000000)⟩, ⟨areaIndex (0,4,7),true,(295201/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(70291/125000)⟩, ⟨areaIndex (4,7,9),true,(104021/1000000)⟩, ⟨areaIndex (7,8,9),true,(99537/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(124367/1000000)⟩, ⟨areaIndex (1,7,8),true,(10649/100000)⟩, ⟨areaIndex (2,3,7),true,(33019/200000)⟩,
   ⟨areaIndex (1,3,7),true,(155453/1000000)⟩, ⟨areaIndex (0,3,7),true,(75341/500000)⟩, ⟨areaIndex (1,3,8),true,(169693/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[77, 7, 57],⟨areaIndex (1,4,7),true,(29249/100000)⟩⟩, .regular ⟨.polynomial 37,[71, 70, 22],⟨areaIndex (2,4,5),true,(287027/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 63, 59],⟨areaIndex (3,4,8),true,(19263/62500)⟩⟩, .regular ⟨.polynomial 39,[18, 64, 57],⟨areaIndex (3,5,8),true,(303357/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[58, 57, 9],⟨areaIndex (5,8,9),true,(285537/1000000)⟩⟩, .regular ⟨.polynomial 41,[99],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,9),false,(712973/1000000)⟩⟩, .regular ⟨.polynomial 43,[75],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 44,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[82],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (2,3,4),false,(712973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[61, 24, 13, 21, 115, 39, 94],⟨areaIndex (1,2,7),true,(12967/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12967/100000)⟩, ⟨areaIndex (2,3,4),false,(712973/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,9),false,(712973/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (5,8,9),true,(285537/1000000)⟩, ⟨areaIndex (3,5,8),true,(303357/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(19263/62500)⟩, ⟨areaIndex (2,4,5),true,(287027/1000000)⟩, ⟨areaIndex (1,4,7),true,(29249/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[62, 25, 14, 22, 111, 31, 88],⟨areaIndex (1,7,9),true,(101723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[62, 28, 14, 23, 33, 85, 81],⟨areaIndex (2,7,9),true,(201781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[17, 71, 98, 39, 118, 97, 2],⟨areaIndex (1,2,8),true,(65441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[18, 72, 99, 40, 118, 96, 24],⟨areaIndex (1,3,8),true,(24177/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,3, false⟩,[16, 70, 100, 39, 109, 26],⟨areaIndex (0,3,8),true,(146793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,9, false⟩,[17, 71, 101, 40, 102, 29],⟨areaIndex (0,8,9),true,(158381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[18, 72, 102, 41, 117, 93, 5],⟨areaIndex (1,8,9),true,(27357/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[19, 73, 103, 42, 117, 92, 27],⟨areaIndex (2,3,8),true,(261963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[20, 74, 104, 43, 40, 88, 6],⟨areaIndex (2,8,9),true,(60249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[68, 74, 33, 22, 115, 87, 84],⟨areaIndex (3,4,7),true,(19563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, true⟩,[66, 0, 21, 31, 125, 72],⟨areaIndex (0,3,7),false,(47461/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[67, 20, 100, 7, 125, 117],⟨areaIndex (0,4,8),true,(7057/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7057/62500)⟩, ⟨areaIndex (0,3,7),false,(47461/125000)⟩, ⟨areaIndex (3,4,7),true,(19563/125000)⟩,
   ⟨areaIndex (2,8,9),true,(60249/250000)⟩, ⟨areaIndex (2,3,8),true,(261963/1000000)⟩, ⟨areaIndex (1,8,9),true,(27357/125000)⟩,
   ⟨areaIndex (0,8,9),true,(158381/1000000)⟩, ⟨areaIndex (0,3,8),true,(146793/1000000)⟩, ⟨areaIndex (1,3,8),true,(24177/100000)⟩,
   ⟨areaIndex (1,2,8),true,(65441/500000)⟩, ⟨areaIndex (2,7,9),true,(201781/1000000)⟩, ⟨areaIndex (1,7,9),true,(101723/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[68, 21, 101, 8, 125, 117, 114],⟨areaIndex (0,5,8),true,(31373/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[68, 29, 12, 24, 71, 14, 97],⟨areaIndex (2,3,7),false,(445517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 22, 95, 6, 130, 129, 127],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[18, 23, 96, 7, 16, 17],⟨areaIndex (3,4,8),false,(20893/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[19, 24, 97, 8, 19],⟨areaIndex (3,5,8),false,(552037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[20, 25, 98, 9, 27, 95],⟨areaIndex (4,5,8),true,(21107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[21, 26, 99, 10, 23, 93, 22],⟨areaIndex (4,8,9),false,(512789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[3, 88, 92, 9, 125, 14],⟨areaIndex (0,3,7),true,(3351/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[4, 89, 93, 10, 59, 119, 14],⟨areaIndex (0,7,9),true,(28359/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[5, 90, 94, 11, 52, 109, 14],⟨areaIndex (1,7,9),true,(119289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[5, 88, 95, 49, 106, 102, 13],⟨areaIndex (2,7,9),true,(22571/100000)⟩⟩, .regular ⟨.polynomial 46,[119, 40],⟨areaIndex (0,4,9),true,(699387/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699387/1000000)⟩, ⟨areaIndex (2,7,9),true,(22571/100000)⟩, ⟨areaIndex (1,7,9),true,(119289/500000)⟩,
   ⟨areaIndex (0,7,9),true,(28359/125000)⟩, ⟨areaIndex (0,3,7),true,(3351/20000)⟩, ⟨areaIndex (4,8,9),false,(512789/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21107/200000)⟩, ⟨areaIndex (3,5,8),false,(552037/1000000)⟩, ⟨areaIndex (3,4,8),false,(20893/40000)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (2,3,7),false,(445517/1000000)⟩, ⟨areaIndex (0,5,8),true,(31373/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[120, 41],⟨areaIndex (0,5,9),true,(699387/1000000)⟩⟩, .regular ⟨.polynomial 48,[44, 98],⟨areaIndex (1,3,4),true,(35317/50000)⟩⟩,
   .regular ⟨.polynomial 49,[45, 99],⟨areaIndex (1,3,5),true,(35317/50000)⟩⟩, .regular ⟨.polynomial 50,[46, 44],⟨areaIndex (1,4,9),true,(712877/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 101],⟨areaIndex (2,3,5),true,(724217/1000000)⟩⟩, .regular ⟨.polynomial 52,[47, 46],⟨areaIndex (2,5,9),true,(365377/500000)⟩⟩,
   .regular ⟨.polynomial 0,[92, 10, 20],⟨areaIndex (0,4,7),false,(127791/250000)⟩⟩, .regular ⟨.polynomial 53,[19, 127, 100],⟨areaIndex (0,4,7),true,(9341/31250)⟩⟩,
   .regular ⟨.polynomial 1,[19, 128, 98],⟨areaIndex (0,5,7),true,(68573/200000)⟩⟩, .regular ⟨.polynomial 54,[92, 12, 98],⟨areaIndex (0,5,7),false,(112053/200000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 123, 116],⟨areaIndex (1,2,4),true,(158441/500000)⟩⟩, .regular ⟨.polynomial 56,[117, 116, 17],⟨areaIndex (2,4,5),true,(58307/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(58307/200000)⟩, ⟨areaIndex (1,2,4),true,(158441/500000)⟩, ⟨areaIndex (0,5,7),false,(112053/200000)⟩,
   ⟨areaIndex (0,5,7),true,(68573/200000)⟩, ⟨areaIndex (0,4,7),true,(9341/31250)⟩, ⟨areaIndex (0,4,7),false,(127791/250000)⟩,
   ⟨areaIndex (2,5,9),true,(365377/500000)⟩, ⟨areaIndex (2,3,5),true,(724217/1000000)⟩, ⟨areaIndex (1,4,9),true,(712877/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(35317/50000)⟩, ⟨areaIndex (1,3,4),true,(35317/50000)⟩, ⟨areaIndex (0,5,9),true,(699387/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[86, 13, 101],⟨areaIndex (2,5,7),false,(11339/20000)⟩⟩, .regular ⟨.polynomial 57,[27, 110, 106],⟨areaIndex (3,4,8),true,(42813/125000)⟩⟩,
   .regular ⟨.polynomial 58,[154, 143, 151, 148, 44],⟨areaIndex (0,2,5),true,(287027/1000000)⟩⟩, .regular ⟨.polynomial 59,[155, 14, 152, 71, 102],⟨areaIndex (0,1,9),true,(25067/250000)⟩⟩,
   .regular ⟨.polynomial 4,[146, 136, 20, 28, 9],⟨areaIndex (0,3,8),true,(6531/40000)⟩⟩, .regular ⟨.polynomial 60,[28, 20, 16, 137, 7],⟨areaIndex (0,8,9),true,(179613/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[158, 15, 155, 82, 48],⟨areaIndex (1,2,5),true,(122807/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 74, 137, 17, 98],⟨areaIndex (1,2,3),true,(107653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[154, 119, 150, 128, 45],⟨areaIndex (0,3,9),true,(30797/250000)⟩⟩, .regular ⟨.polynomial 9,[151, 118, 4, 35, 29],⟨areaIndex (0,3,7),true,(21561/125000)⟩⟩,
   .regular ⟨.polynomial 62,[2, 121, 20, 130, 47],⟨areaIndex (1,3,9),true,(106177/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 122, 131, 125, 48],⟨areaIndex (3,5,9),true,(106597/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106597/1000000)⟩, ⟨areaIndex (1,3,9),true,(106177/1000000)⟩, ⟨areaIndex (0,3,7),true,(21561/125000)⟩,
   ⟨areaIndex (0,3,9),true,(30797/250000)⟩, ⟨areaIndex (1,2,3),true,(107653/1000000)⟩, ⟨areaIndex (1,2,5),true,(122807/500000)⟩,
   ⟨areaIndex (0,8,9),true,(179613/1000000)⟩, ⟨areaIndex (0,3,8),true,(6531/40000)⟩, ⟨areaIndex (0,1,9),true,(25067/250000)⟩,
   ⟨areaIndex (0,2,5),true,(287027/1000000)⟩, ⟨areaIndex (3,4,8),true,(42813/125000)⟩, ⟨areaIndex (2,5,7),false,(11339/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[162, 10, 154, 137, 104],⟨areaIndex (0,4,8),true,(117271/1000000)⟩⟩, .regular ⟨.polynomial 64,[10, 57, 154, 130, 52],⟨areaIndex (0,5,8),true,(167159/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 2, 20, 128, 53],⟨areaIndex (4,5,9),true,(109191/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 124, 147, 41, 40],⟨areaIndex (4,7,8),true,(27887/250000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 125, 148, 79, 41],⟨areaIndex (5,7,8),true,(4509/40000)⟩⟩, .regular ⟨.polynomial 17,[137, 2, 23, 128, 58],⟨areaIndex (3,5,9),true,(54781/500000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 9, 119, 160, 3, 8, 115],⟨areaIndex (4,7,9),true,(107747/1000000)⟩⟩, .regular ⟨.polynomial 67,[136, 34, 62, 162, 25, 151, 21],⟨areaIndex (2,8,9),true,(63183/250000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 14, 26, 41, 150, 6, 110],⟨areaIndex (0,2,8),true,(67849/500000)⟩⟩, .regular ⟨.polynomial 20,[122, 31, 129, 148, 3, 68, 112],⟨areaIndex (3,5,7),true,(62471/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 139, 131, 19, 154, 29, 21],⟨areaIndex (0,3,8),true,(97087/500000)⟩⟩, .regular ⟨.polynomial 69,[155, 29, 76, 20, 38, 140, 22],⟨areaIndex (0,8,9),true,(51869/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(51869/250000)⟩, ⟨areaIndex (0,3,8),true,(97087/500000)⟩, ⟨areaIndex (3,5,7),true,(62471/500000)⟩,
   ⟨areaIndex (0,2,8),true,(67849/500000)⟩, ⟨areaIndex (2,8,9),true,(63183/250000)⟩, ⟨areaIndex (4,7,9),true,(107747/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(54781/500000)⟩, ⟨areaIndex (5,7,8),true,(4509/40000)⟩, ⟨areaIndex (4,7,8),true,(27887/250000)⟩,
   ⟨areaIndex (4,5,9),true,(109191/1000000)⟩, ⟨areaIndex (0,5,8),true,(167159/1000000)⟩, ⟨areaIndex (0,4,8),true,(117271/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[24, 133, 141, 50, 142, 2, 46],⟨areaIndex (4,5,8),true,(119607/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 37, 157, 136, 2, 6, 42],⟨areaIndex (0,3,7),true,(184507/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[135, 34, 81, 137, 58, 7, 43],⟨areaIndex (1,3,7),true,(199401/1000000)⟩⟩, .regular ⟨.polynomial 27,[173, 128, 1, 33, 170, 9, 122],⟨areaIndex (2,3,7),true,(40511/200000)⟩⟩,
   .regular ⟨.polynomial 28,[179, 12, 38, 160, 178, 137, 126],⟨areaIndex (1,7,8),true,(5561/50000)⟩⟩, .regular ⟨.polynomial 29,[175, 12, 36, 161, 26, 138, 126],⟨areaIndex (2,7,8),true,(5557/40000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 162, 42, 139, 21, 14, 128],⟨areaIndex (7,8,9),true,(104683/1000000)⟩⟩, .regular ⟨.polynomial 32,[129, 5, 57],⟨areaIndex (0,4,7),false,(494207/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[44, 127, 72],⟨areaIndex (0,4,5),false,(1947/4000)⟩⟩, .regular ⟨.polynomial 33,[20, 165, 17],⟨areaIndex (0,4,7),true,(321819/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 166, 17],⟨areaIndex (0,5,7),true,(93221/250000)⟩⟩, .regular ⟨.polynomial 72,[21, 130, 78],⟨areaIndex (0,8,9),false,(427441/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(427441/1000000)⟩, ⟨areaIndex (0,5,7),true,(93221/250000)⟩, ⟨areaIndex (0,4,7),true,(321819/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(1947/4000)⟩, ⟨areaIndex (0,4,7),false,(494207/1000000)⟩, ⟨areaIndex (7,8,9),true,(104683/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5557/40000)⟩, ⟨areaIndex (1,7,8),true,(5561/50000)⟩, ⟨areaIndex (2,3,7),true,(40511/200000)⟩,
   ⟨areaIndex (1,3,7),true,(199401/1000000)⟩, ⟨areaIndex (0,3,7),true,(184507/1000000)⟩, ⟨areaIndex (4,5,8),true,(119607/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[161, 7, 20],⟨areaIndex (1,4,7),true,(39471/125000)⟩⟩, .regular ⟨.polynomial 37,[155, 154, 12],⟨areaIndex (2,4,5),true,(305607/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[155, 8, 21],⟨areaIndex (2,5,7),true,(6893/20000)⟩⟩, .regular ⟨.polynomial 38,[65, 148, 23],⟨areaIndex (3,4,8),true,(90263/250000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 149, 23],⟨areaIndex (3,5,8),true,(330667/1000000)⟩⟩, .regular ⟨.polynomial 40,[24, 142, 10],⟨areaIndex (5,8,9),true,(38801/125000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,9),false,(694393/1000000)⟩⟩, .regular ⟨.polynomial 43,[49],⟨areaIndex (4,5,9),false,(134623/500000)⟩⟩,
   .support 74 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [24, 8] ⟨areaIndex (0,2,9),true,(36783/250000)⟩, .regular ⟨.polynomial 44,[52],⟨areaIndex (3,4,5),false,(275783/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (2,3,4),false,(694393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[145, 73, 13, 21, 199, 39, 48],⟨areaIndex (1,2,7),true,(148103/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(148103/1000000)⟩, ⟨areaIndex (2,3,4),false,(694393/1000000)⟩, ⟨areaIndex (3,4,5),false,(275783/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(36783/250000)⟩, ⟨areaIndex (4,5,9),false,(134623/500000)⟩, ⟨areaIndex (2,4,9),false,(694393/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(38801/125000)⟩, ⟨areaIndex (3,5,8),true,(330667/1000000)⟩, ⟨areaIndex (3,4,8),true,(90263/250000)⟩,
   ⟨areaIndex (2,5,7),true,(6893/20000)⟩, ⟨areaIndex (2,4,5),true,(305607/1000000)⟩, ⟨areaIndex (1,4,7),true,(39471/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[16, 32, 180, 35, 200, 49, 0],⟨areaIndex (1,2,8),true,(29641/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[17, 33, 181, 36, 200, 59, 22],⟨areaIndex (1,3,8),true,(6677/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[18, 34, 182, 37, 46, 58, 64],⟨areaIndex (1,8,9),true,(15523/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[53, 34, 183, 37, 197, 58, 23],⟨areaIndex (2,3,8),true,(37347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[147, 153, 67, 17, 49, 138],⟨areaIndex (2,5,7),false,(133363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, true⟩,[148, 11, 29, 39, 20, 9],⟨areaIndex (4,5,8),false,(330699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[146, 14, 179, 4, 205, 152],⟨areaIndex (0,3,8),false,(339531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[147, 15, 180, 5, 147],⟨areaIndex (1,3,8),false,(105279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[147, 37, 70, 19, 150, 9, 176],⟨areaIndex (2,3,7),false,(207301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[96, 35, 18, 29, 209, 208, 206],⟨areaIndex (0,1,7),true,(115099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[97, 17, 175, 6, 55, 199],⟨areaIndex (0,5,8),true,(175801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[98, 18, 176, 7, 52, 68],⟨areaIndex (1,5,8),true,(161969/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(161969/1000000)⟩, ⟨areaIndex (0,5,8),true,(175801/1000000)⟩, ⟨areaIndex (0,1,7),true,(115099/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(207301/500000)⟩, ⟨areaIndex (1,3,8),false,(105279/250000)⟩, ⟨areaIndex (0,3,8),false,(339531/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(330699/1000000)⟩, ⟨areaIndex (2,5,7),false,(133363/250000)⟩, ⟨areaIndex (2,3,8),true,(37347/125000)⟩,
   ⟨areaIndex (1,8,9),true,(15523/62500)⟩, ⟨areaIndex (1,3,8),true,(6677/25000)⟩, ⟨areaIndex (1,2,8),true,(29641/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[99, 19, 177, 8, 99],⟨areaIndex (2,3,8),false,(483333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[100, 20, 178, 9, 14, 15],⟨areaIndex (3,4,8),false,(242649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[101, 21, 179, 10, 24, 176],⟨areaIndex (4,5,8),true,(120951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[102, 22, 180, 11, 20, 174, 19],⟨areaIndex (4,8,9),false,(473609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[103, 23, 181, 12, 150, 46],⟨areaIndex (5,8,9),false,(122967/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[3, 49, 174, 91, 211, 210, 44],⟨areaIndex (0,2,7),true,(204683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[4, 50, 175, 92, 208, 43],⟨areaIndex (0,3,7),true,(195613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[5, 51, 176, 93, 58, 79, 43],⟨areaIndex (0,7,9),true,(260789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[6, 52, 177, 94, 57, 76, 17],⟨areaIndex (1,7,9),true,(268297/1000000)⟩⟩, .regular ⟨.polynomial 46,[201, 38],⟨areaIndex (0,4,9),true,(704533/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[41, 39],⟨areaIndex (1,4,9),true,(722753/1000000)⟩⟩, .regular ⟨.polynomial 51,[41, 180],⟨areaIndex (2,3,5),true,(29551/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(29551/40000)⟩, ⟨areaIndex (1,4,9),true,(722753/1000000)⟩, ⟨areaIndex (0,4,9),true,(704533/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(268297/1000000)⟩, ⟨areaIndex (0,7,9),true,(260789/1000000)⟩, ⟨areaIndex (0,3,7),true,(195613/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(204683/1000000)⟩, ⟨areaIndex (5,8,9),false,(122967/250000)⟩, ⟨areaIndex (4,8,9),false,(473609/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(120951/1000000)⟩, ⟨areaIndex (3,4,8),false,(242649/500000)⟩, ⟨areaIndex (2,3,8),false,(483333/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[42, 41],⟨areaIndex (2,5,9),true,(375229/500000)⟩⟩, .regular ⟨.polynomial 75,[50, 14, 32],⟨areaIndex (0,3,5),true,(350321/500000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 206, 57],⟨areaIndex (0,5,7),true,(190763/500000)⟩⟩, .regular ⟨.polynomial 54,[0, 7, 176],⟨areaIndex (0,5,9),true,(147063/200000)⟩⟩,
   .regular ⟨.polynomial 54,[171, 8, 177],⟨areaIndex (0,5,7),false,(131587/250000)⟩⟩, .regular ⟨.polynomial 54,[172, 2, 178],⟨areaIndex (0,7,9),false,(405611/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 203, 196],⟨areaIndex (1,2,4),true,(66841/200000)⟩⟩, .regular ⟨.polynomial 76,[29, 204, 39],⟨areaIndex (1,3,4),true,(180283/250000)⟩⟩,
   .regular ⟨.polynomial 77,[30, 20, 39],⟨areaIndex (1,3,5),true,(189929/250000)⟩⟩, .regular ⟨.polynomial 56,[199, 198, 18],⟨areaIndex (2,4,5),true,(306951/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[234, 8, 231, 228, 124],⟨areaIndex (0,2,5),true,(144523/500000)⟩⟩, .regular ⟨.polynomial 59,[235, 7, 232, 38, 182],⟨areaIndex (0,1,9),true,(105769/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(105769/1000000)⟩, ⟨areaIndex (0,2,5),true,(144523/500000)⟩, ⟨areaIndex (2,4,5),true,(306951/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(189929/250000)⟩, ⟨areaIndex (1,3,4),true,(180283/250000)⟩, ⟨areaIndex (1,2,4),true,(66841/200000)⟩,
   ⟨areaIndex (0,7,9),false,(405611/1000000)⟩, ⟨areaIndex (0,5,7),false,(131587/250000)⟩, ⟨areaIndex (0,5,9),true,(147063/200000)⟩,
   ⟨areaIndex (0,5,7),true,(190763/500000)⟩, ⟨areaIndex (0,3,5),true,(350321/500000)⟩, ⟨areaIndex (2,5,9),true,(375229/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[25, 16, 8, 216, 7],⟨areaIndex (0,8,9),true,(108513/500000)⟩⟩, .regular ⟨.polynomial 61,[237, 4, 234, 77, 127],⟨areaIndex (1,2,5),true,(65903/250000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 75, 216, 6, 177],⟨areaIndex (1,2,3),true,(115381/1000000)⟩⟩, .regular ⟨.polynomial 8,[233, 198, 229, 207, 40],⟨areaIndex (0,3,9),true,(25297/200000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 199, 8, 208, 41],⟨areaIndex (1,3,9),true,(56017/500000)⟩⟩, .regular ⟨.polynomial 63,[17, 200, 209, 203, 42],⟨areaIndex (3,5,9),true,(111399/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 48, 14, 207, 176],⟨areaIndex (0,5,8),true,(89259/500000)⟩⟩, .regular ⟨.polynomial 78,[5, 50, 10, 208, 130],⟨areaIndex (1,5,8),true,(174003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 2, 19, 206, 131],⟨areaIndex (4,5,9),true,(14331/125000)⟩⟩, .regular ⟨.polynomial 79,[26, 194, 18, 201, 15],⟨areaIndex (3,5,7),true,(16541/125000)⟩⟩,
   .regular ⟨.polynomial 80,[115, 54, 71, 219, 38],⟨areaIndex (0,4,8),true,(127729/1000000)⟩⟩, .regular ⟨.polynomial 81,[0, 204, 227, 55, 40],⟨areaIndex (4,7,8),true,(3347/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3347/25000)⟩, ⟨areaIndex (0,4,8),true,(127729/1000000)⟩, ⟨areaIndex (3,5,7),true,(16541/125000)⟩,
   ⟨areaIndex (4,5,9),true,(14331/125000)⟩, ⟨areaIndex (1,5,8),true,(174003/1000000)⟩, ⟨areaIndex (0,5,8),true,(89259/500000)⟩,
   ⟨areaIndex (3,5,9),true,(111399/1000000)⟩, ⟨areaIndex (1,3,9),true,(56017/500000)⟩, ⟨areaIndex (0,3,9),true,(25297/200000)⟩,
   ⟨areaIndex (1,2,3),true,(115381/1000000)⟩, ⟨areaIndex (1,2,5),true,(65903/250000)⟩, ⟨areaIndex (0,8,9),true,(108513/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 82,[5, 205, 228, 55, 41],⟨areaIndex (5,7,8),true,(139469/1000000)⟩⟩, .regular ⟨.polynomial 17,[217, 4, 24, 208, 54],⟨areaIndex (3,5,9),true,(115863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[204, 10, 199, 240, 5, 31, 195],⟨areaIndex (4,7,9),true,(112177/1000000)⟩⟩, .regular ⟨.polynomial 83,[18, 231, 58, 41, 7, 32, 22],⟨areaIndex (1,3,8),true,(33901/125000)⟩⟩,
   .regular ⟨.polynomial 84,[39, 23, 28, 232, 217, 33, 59],⟨areaIndex (0,2,7),false,(253281/500000)⟩⟩, .regular ⟨.polynomial 67,[218, 33, 59, 35, 28, 233, 24],⟨areaIndex (2,8,9),true,(59877/200000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 17, 29, 123, 232, 11, 192],⟨areaIndex (0,2,8),true,(152253/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 220, 212, 20, 235, 31, 50],⟨areaIndex (0,3,8),true,(26661/125000)⟩⟩,
   .regular ⟨.polynomial 69,[236, 31, 73, 21, 36, 221, 51],⟨areaIndex (0,8,9),true,(116509/500000)⟩⟩, .regular ⟨.polynomial 70,[23, 214, 222, 131, 223, 11, 48],⟨areaIndex (4,5,8),true,(3341/25000)⟩⟩,
   .regular ⟨.polynomial 25,[215, 36, 238, 217, 2, 7, 42],⟨areaIndex (0,3,7),true,(1657/8000)⟩⟩, .regular ⟨.polynomial 26,[216, 36, 78, 218, 7, 8, 43],⟨areaIndex (1,3,7),true,(227999/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(227999/1000000)⟩, ⟨areaIndex (0,3,7),true,(1657/8000)⟩, ⟨areaIndex (4,5,8),true,(3341/25000)⟩,
   ⟨areaIndex (0,8,9),true,(116509/500000)⟩, ⟨areaIndex (0,3,8),true,(26661/125000)⟩, ⟨areaIndex (0,2,8),true,(152253/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(59877/200000)⟩, ⟨areaIndex (0,2,7),false,(253281/500000)⟩, ⟨areaIndex (1,3,8),true,(33901/125000)⟩,
   ⟨areaIndex (4,7,9),true,(112177/1000000)⟩, ⟨areaIndex (3,5,9),true,(115863/1000000)⟩, ⟨areaIndex (5,7,8),true,(139469/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 85,[217, 35, 78, 10, 56, 209, 43],⟨areaIndex (2,3,7),true,(57777/250000)⟩⟩, .regular ⟨.polynomial 28,[260, 13, 29, 241, 259, 218, 207],⟨areaIndex (1,7,8),true,(116909/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[256, 13, 38, 242, 27, 219, 207],⟨areaIndex (2,7,8),true,(74143/500000)⟩⟩, .regular ⟨.polynomial 86,[13, 0, 38, 220, 231, 14, 150],⟨areaIndex (7,8,9),true,(110191/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[9, 17, 230],⟨areaIndex (0,2,4),true,(186491/500000)⟩⟩, .regular ⟨.polynomial 88,[12, 36, 74],⟨areaIndex (0,2,5),false,(34413/50000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 7, 140],⟨areaIndex (0,4,7),false,(471589/1000000)⟩⟩, .regular ⟨.polynomial 89,[11, 20, 75],⟨areaIndex (0,3,4),true,(702069/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 248, 20],⟨areaIndex (0,4,7),true,(354609/1000000)⟩⟩, .regular ⟨.polynomial 90,[0, 49, 18],⟨areaIndex (0,4,9),true,(29103/40000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 250, 21],⟨areaIndex (0,5,7),true,(410987/1000000)⟩⟩, .regular ⟨.polynomial 34,[42, 251, 22],⟨areaIndex (0,5,8),false,(293879/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(293879/1000000)⟩, ⟨areaIndex (0,5,7),true,(410987/1000000)⟩, ⟨areaIndex (0,4,9),true,(29103/40000)⟩,
   ⟨areaIndex (0,4,7),true,(354609/1000000)⟩, ⟨areaIndex (0,3,4),true,(702069/1000000)⟩, ⟨areaIndex (0,4,7),false,(471589/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(34413/50000)⟩, ⟨areaIndex (0,2,4),true,(186491/500000)⟩, ⟨areaIndex (7,8,9),true,(110191/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(74143/500000)⟩, ⟨areaIndex (1,7,8),true,(116909/1000000)⟩, ⟨areaIndex (2,3,7),true,(57777/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[1, 52, 221],⟨areaIndex (0,5,9),true,(95597/125000)⟩⟩, .regular ⟨.polynomial 72,[30, 216, 79],⟨areaIndex (0,8,9),false,(391211/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[22, 30, 81],⟨areaIndex (1,3,5),true,(387939/500000)⟩⟩, .regular ⟨.polynomial 36,[248, 13, 27],⟨areaIndex (1,4,7),true,(343789/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[32, 14, 27],⟨areaIndex (1,5,7),true,(430381/1000000)⟩⟩, .regular ⟨.polynomial 93,[0, 56, 226],⟨areaIndex (1,5,9),true,(395839/500000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 243, 20],⟨areaIndex (2,4,5),true,(7991/25000)⟩⟩, .regular ⟨.polynomial 38,[153, 236, 31],⟨areaIndex (3,4,8),true,(47923/125000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 237, 31],⟨areaIndex (3,5,8),true,(364797/1000000)⟩⟩, .regular ⟨.polynomial 40,[32, 230, 17],⟨areaIndex (5,8,9),true,(17133/50000)⟩⟩,
   .regular ⟨.polynomial 41,[14],⟨areaIndex (0,1,3),false,(297931/1000000)⟩⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,9),false,(17009/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(17009/25000)⟩, ⟨areaIndex (0,1,3),false,(297931/1000000)⟩, ⟨areaIndex (5,8,9),true,(17133/50000)⟩,
   ⟨areaIndex (3,5,8),true,(364797/1000000)⟩, ⟨areaIndex (3,4,8),true,(47923/125000)⟩, ⟨areaIndex (2,4,5),true,(7991/25000)⟩,
   ⟨areaIndex (1,5,9),true,(395839/500000)⟩, ⟨areaIndex (1,5,7),true,(430381/1000000)⟩, ⟨areaIndex (1,4,7),true,(343789/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(387939/500000)⟩, ⟨areaIndex (0,8,9),false,(391211/1000000)⟩, ⟨areaIndex (0,5,9),true,(95597/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[39],⟨areaIndex (2,5,9),false,(110669/125000)⟩⟩, .regular ⟨.polynomial 43,[60],⟨areaIndex (4,5,9),false,(124771/500000)⟩⟩,
   .support 74 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [32, 12] ⟨areaIndex (0,2,9),true,(36979/200000)⟩, .support 94 ⟨areaIndex (0,4,5), areaIndex (4,5,8), areaIndex (0,5,8), (1023/1000)⟩ [15, 81] ⟨areaIndex (0,4,5),false,(21713/50000)⟩,
   .regular ⟨.polynomial 44,[64],⟨areaIndex (3,4,5),false,(10449/40000)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,3,4),false,(17009/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[236, 164, 21, 31, 290, 51, 59],⟨areaIndex (1,2,7),true,(81159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[236, 45, 20, 32, 55, 50, 13],⟨areaIndex (1,7,9),true,(270111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[237, 46, 21, 33, 5, 260, 67],⟨areaIndex (2,7,9),true,(261537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[26, 45, 273, 46, 293, 62, 2],⟨areaIndex (1,2,8),true,(159341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[65, 45, 274, 51, 293, 19, 34],⟨areaIndex (1,3,8),true,(287601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[66, 46, 275, 52, 289, 71, 34],⟨areaIndex (2,3,8),true,(162961/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(162961/500000)⟩, ⟨areaIndex (1,3,8),true,(287601/1000000)⟩, ⟨areaIndex (1,2,8),true,(159341/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(261537/1000000)⟩, ⟨areaIndex (1,7,9),true,(270111/1000000)⟩, ⟨areaIndex (1,2,7),true,(81159/500000)⟩,
   ⟨areaIndex (2,3,4),false,(17009/25000)⟩, ⟨areaIndex (3,4,5),false,(10449/40000)⟩, ⟨areaIndex (0,4,5),false,(21713/50000)⟩,
   ⟨areaIndex (0,2,9),true,(36979/200000)⟩, ⟨areaIndex (4,5,9),false,(124771/500000)⟩, ⟨areaIndex (2,5,9),false,(110669/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[67, 47, 276, 53, 9, 71, 3],⟨areaIndex (2,8,9),true,(155409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,3, true⟩,[240, 246, 77, 26, 242, 57],⟨areaIndex (0,3,7),false,(317087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[241, 247, 78, 27, 33, 19, 14],⟨areaIndex (2,4,7),false,(136377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[242, 248, 79, 28, 64, 14],⟨areaIndex (2,5,7),false,(19957/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[243, 249, 80, 29, 32, 262, 259],⟨areaIndex (3,4,7),true,(157357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[244, 250, 81, 30, 13, 15],⟨areaIndex (4,5,7),false,(54833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[242, 22, 275, 7, 301, 248],⟨areaIndex (0,3,8),false,(157181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[243, 23, 276, 8, 243],⟨areaIndex (1,3,8),false,(6231/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[243, 53, 12, 28, 245, 20],⟨areaIndex (2,7,9),false,(201927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[192, 24, 270, 9, 67, 30],⟨areaIndex (1,5,8),true,(9279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[193, 25, 271, 10, 16, 17],⟨areaIndex (3,4,8),false,(459987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[194, 26, 272, 11, 28, 269],⟨areaIndex (4,5,8),true,(27619/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(27619/200000)⟩, ⟨areaIndex (3,4,8),false,(459987/1000000)⟩, ⟨areaIndex (1,5,8),true,(9279/50000)⟩,
   ⟨areaIndex (2,7,9),false,(201927/500000)⟩, ⟨areaIndex (1,3,8),false,(6231/15625)⟩, ⟨areaIndex (0,3,8),false,(157181/500000)⟩,
   ⟨areaIndex (4,5,7),false,(54833/250000)⟩, ⟨areaIndex (3,4,7),true,(157357/1000000)⟩, ⟨areaIndex (2,5,7),false,(19957/40000)⟩,
   ⟨areaIndex (2,4,7),false,(136377/500000)⟩, ⟨areaIndex (0,3,7),false,(317087/1000000)⟩, ⟨areaIndex (2,8,9),true,(155409/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[195, 27, 273, 12, 24, 267, 22],⟨areaIndex (4,8,9),false,(446253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[9, 60, 46, 274, 10, 7],⟨areaIndex (4,7,8),false,(41207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[25, 28, 13, 275, 75, 37],⟨areaIndex (0,5,8),true,(48051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[4, 63, 268, 10, 305, 46, 56],⟨areaIndex (0,2,7),true,(225449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[5, 64, 269, 11, 44, 56],⟨areaIndex (0,3,7),true,(214907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 65, 270, 12, 73, 43, 56],⟨areaIndex (0,7,9),true,(284457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, false⟩,[7, 66, 271, 13, 10, 287],⟨areaIndex (1,7,8),false,(20367/125000)⟩⟩, .regular ⟨.polynomial 52,[52, 51],⟨areaIndex (2,5,9),true,(765327/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 47, 15],⟨areaIndex (0,3,4),true,(726873/1000000)⟩⟩, .regular ⟨.polynomial 75,[61, 6, 36],⟨areaIndex (0,3,5),true,(770289/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[263, 62, 7],⟨areaIndex (3,5,8),false,(94929/200000)⟩⟩, .regular ⟨.polynomial 95,[50, 5, 68],⟨areaIndex (0,4,9),true,(751243/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(751243/1000000)⟩, ⟨areaIndex (3,5,8),false,(94929/200000)⟩, ⟨areaIndex (0,3,5),true,(770289/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(726873/1000000)⟩, ⟨areaIndex (2,5,9),true,(765327/1000000)⟩, ⟨areaIndex (1,7,8),false,(20367/125000)⟩,
   ⟨areaIndex (0,7,9),true,(284457/1000000)⟩, ⟨areaIndex (0,3,7),true,(214907/1000000)⟩, ⟨areaIndex (0,2,7),true,(225449/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(48051/250000)⟩, ⟨areaIndex (4,7,8),false,(41207/200000)⟩, ⟨areaIndex (4,8,9),false,(446253/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[9, 300, 71],⟨areaIndex (0,5,7),true,(424673/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 7, 270],⟨areaIndex (0,5,9),true,(80213/100000)⟩⟩,
   .regular ⟨.polynomial 54,[265, 8, 271],⟨areaIndex (0,5,7),false,(12567/25000)⟩⟩, .regular ⟨.polynomial 54,[266, 2, 272],⟨areaIndex (0,7,9),false,(11327/31250)⟩⟩,
   .regular ⟨.polynomial 55,[30, 297, 290],⟨areaIndex (1,2,4),true,(345341/1000000)⟩⟩, .regular ⟨.polynomial 76,[30, 298, 45],⟨areaIndex (1,3,4),true,(152797/200000)⟩⟩,
   .regular ⟨.polynomial 77,[31, 20, 45],⟨areaIndex (1,3,5),true,(418989/500000)⟩⟩, .regular ⟨.polynomial 96,[31, 292, 46],⟨areaIndex (2,3,5),true,(783719/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[294, 293, 20],⟨areaIndex (2,4,5),true,(64819/200000)⟩⟩, .regular ⟨.polynomial 57,[28, 286, 81],⟨areaIndex (3,4,8),true,(384237/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[330, 8, 327, 43, 64],⟨areaIndex (0,1,9),true,(13337/100000)⟩⟩, .regular ⟨.polynomial 97,[13, 311, 18, 20, 8],⟨areaIndex (0,3,8),true,(224681/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(224681/1000000)⟩, ⟨areaIndex (0,1,9),true,(13337/100000)⟩, ⟨areaIndex (3,4,8),true,(384237/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(64819/200000)⟩, ⟨areaIndex (2,3,5),true,(783719/1000000)⟩, ⟨areaIndex (1,3,5),true,(418989/500000)⟩,
   ⟨areaIndex (1,3,4),true,(152797/200000)⟩, ⟨areaIndex (1,2,4),true,(345341/1000000)⟩, ⟨areaIndex (0,7,9),false,(11327/31250)⟩,
   ⟨areaIndex (0,5,7),false,(12567/25000)⟩, ⟨areaIndex (0,5,9),true,(80213/100000)⟩, ⟨areaIndex (0,5,7),true,(424673/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[21, 18, 10, 312, 9],⟨areaIndex (0,8,9),true,(51433/200000)⟩⟩, .regular ⟨.polynomial 61,[333, 6, 330, 94, 50],⟨areaIndex (1,2,5),true,(297593/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 93, 312, 8, 273],⟨areaIndex (1,2,3),true,(123471/1000000)⟩⟩, .regular ⟨.polynomial 8,[329, 294, 18, 303, 45],⟨areaIndex (0,3,9),true,(133587/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 295, 304, 298, 46],⟨areaIndex (3,5,9),true,(749/6250)⟩⟩, .regular ⟨.polynomial 98,[334, 21, 15, 3, 275],⟨areaIndex (0,2,5),true,(318617/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[20, 287, 17, 1, 281],⟨areaIndex (3,5,7),true,(8701/62500)⟩⟩, .regular ⟨.polynomial 78,[5, 58, 12, 304, 226],⟨areaIndex (1,5,8),true,(41123/200000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 3, 24, 302, 227],⟨areaIndex (4,5,9),true,(24259/200000)⟩⟩, .regular ⟨.polynomial 65,[72, 298, 321, 40, 31],⟨areaIndex (0,3,7),true,(231091/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 299, 322, 3, 44],⟨areaIndex (5,7,8),true,(33077/200000)⟩⟩, .regular ⟨.polynomial 79,[1, 292, 22, 299, 19],⟨areaIndex (3,5,7),true,(84127/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(84127/500000)⟩, ⟨areaIndex (5,7,8),true,(33077/200000)⟩, ⟨areaIndex (0,3,7),true,(231091/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(24259/200000)⟩, ⟨areaIndex (1,5,8),true,(41123/200000)⟩, ⟨areaIndex (3,5,7),true,(8701/62500)⟩,
   ⟨areaIndex (0,2,5),true,(318617/1000000)⟩, ⟨areaIndex (3,5,9),true,(749/6250)⟩, ⟨areaIndex (0,3,9),true,(133587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(123471/1000000)⟩, ⟨areaIndex (1,2,5),true,(297593/1000000)⟩, ⟨areaIndex (0,8,9),true,(51433/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 100,[324, 300, 30, 301, 46],⟨areaIndex (7,8,9),true,(55353/500000)⟩⟩, .regular ⟨.polynomial 80,[214, 15, 13, 318, 41],⟨areaIndex (0,4,8),true,(591/4000)⟩⟩,
   .regular ⟨.polynomial 101,[215, 3, 326, 6, 31],⟨areaIndex (0,5,8),true,(21781/100000)⟩⟩, .regular ⟨.polynomial 81,[1, 304, 327, 17, 37],⟨areaIndex (0,3,8),true,(3752/15625)⟩⟩,
   .regular ⟨.polynomial 82,[1, 305, 328, 67, 45],⟨areaIndex (5,7,8),true,(43089/250000)⟩⟩, .regular ⟨.polynomial 102,[13, 4, 16, 305, 25],⟨areaIndex (3,8,9),true,(106783/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[318, 9, 34, 309, 66],⟨areaIndex (3,5,9),true,(60597/500000)⟩⟩, .regular ⟨.polynomial 18,[305, 15, 300, 34, 10, 9, 296],⟨areaIndex (4,7,9),true,(7673/62500)⟩⟩,
   .regular ⟨.polynomial 84,[24, 332, 71, 40, 317, 10, 29],⟨areaIndex (2,3,8),true,(351357/1000000)⟩⟩, .regular ⟨.polynomial 67,[318, 39, 71, 41, 37, 333, 30],⟨areaIndex (2,8,9),true,(347899/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[10, 21, 5, 18, 311, 32, 30],⟨areaIndex (3,5,8),true,(77741/200000)⟩⟩, .regular ⟨.polynomial 104,[25, 355, 9, 20, 7, 30, 301],⟨areaIndex (1,2,8),true,(20489/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(20489/125000)⟩, ⟨areaIndex (3,5,8),true,(77741/200000)⟩, ⟨areaIndex (2,8,9),true,(347899/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(351357/1000000)⟩, ⟨areaIndex (4,7,9),true,(7673/62500)⟩, ⟨areaIndex (3,5,9),true,(60597/500000)⟩,
   ⟨areaIndex (3,8,9),true,(106783/1000000)⟩, ⟨areaIndex (5,7,8),true,(43089/250000)⟩, ⟨areaIndex (0,3,8),true,(3752/15625)⟩,
   ⟨areaIndex (0,5,8),true,(21781/100000)⟩, ⟨areaIndex (0,4,8),true,(591/4000)⟩, ⟨areaIndex (7,8,9),true,(55353/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[14, 321, 313, 18, 336, 28, 56],⟨areaIndex (0,3,8),true,(248551/1000000)⟩⟩, .regular ⟨.polynomial 105,[354, 3, 35, 1, 26, 322, 295],⟨areaIndex (0,2,8),true,(181203/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[358, 3, 24, 1, 355, 5, 54],⟨areaIndex (0,2,5),true,(35807/100000)⟩⟩, .regular ⟨.polynomial 107,[38, 9, 308, 2, 37, 316, 40],⟨areaIndex (0,7,9),true,(150703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[317, 40, 340, 319, 3, 8, 51],⟨areaIndex (0,3,7),true,(1527/6250)⟩⟩, .regular ⟨.polynomial 108,[10, 341, 39, 318, 25, 12, 306],⟨areaIndex (7,8,9),true,(123723/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[3, 0, 327, 2, 4, 311, 57],⟨areaIndex (0,5,8),true,(6901/31250)⟩⟩, .regular ⟨.polynomial 110,[308, 2, 19],⟨areaIndex (0,5,7),false,(467563/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 344, 15],⟨areaIndex (0,5,7),true,(121547/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121547/250000)⟩, ⟨areaIndex (0,5,7),false,(467563/1000000)⟩, ⟨areaIndex (0,5,8),true,(6901/31250)⟩,
   ⟨areaIndex (7,8,9),true,(123723/1000000)⟩, ⟨areaIndex (0,3,7),true,(1527/6250)⟩, ⟨areaIndex (0,7,9),true,(150703/500000)⟩,
   ⟨areaIndex (0,2,5),true,(35807/100000)⟩, ⟨areaIndex (0,2,8),true,(181203/1000000)⟩, ⟨areaIndex (0,3,8),true,(248551/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,5,7)) (low := (121547/250000))
    (high := (467563/1000000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmppStage0
