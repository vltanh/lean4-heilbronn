module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73599/125000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(135963/200000)), ((531071/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116047/250000),(907/1000)), ((519669/1000000),(907/1000)), ((21133/200000),(486347/1000000)), ((196733/500000),(221581/250000)), ((71/100),(1)), ((119863/1000000),(268999/500000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,7),false,(78594784581/250000000000)⟩, ⟨areaIndex (3,4,5),false,(54717978539/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (1,5,9),false,(95116869861/100000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,2,9),false,(104355741059/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,2,9),false,(71237079/125000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(3395768961/3906250000)⟩,
   ⟨areaIndex (0,1,9),false,(58342332817/100000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(40176471921/62500000000)⟩,
   ⟨areaIndex (0,1,2),false,(28552069659/62500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(214798098919/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(231587460079/500000000000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(38507396853/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(51091699561/250000000000)⟩, ⟨areaIndex (0,2,4),true,(10612940151/31250000000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(48948230707/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (78594784581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (54717978539/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95116869861/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (104355741059/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98284231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (71237079/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3395768961/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (58342332817/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (40176471921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28552069659/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (214798098919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (231587460079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (38507396853/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (51091699561/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10612940151/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (48948230707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,5,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 7 0 2 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 7 0 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 0 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 9 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 3 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 5 0 1 4 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 7 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   clause54_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 66, 31],⟨areaIndex (0,5,8),false,(412331/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 40, 37],⟨areaIndex (4,5,7),false,(18059/50000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 41, 31],⟨areaIndex (3,7,9),false,(94647/250000)⟩⟩, .regular ⟨.polynomial 3,[59, 39, 58, 42, 5],⟨areaIndex (1,3,7),true,(134563/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 40, 53, 43, 6],⟨areaIndex (2,3,7),true,(60217/500000)⟩⟩, .regular ⟨.polynomial 5,[76, 43, 71, 55, 24],⟨areaIndex (2,4,8),true,(38377/250000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 35, 71, 45, 6],⟨areaIndex (0,4,7),true,(96701/1000000)⟩⟩, .regular ⟨.polynomial 7,[73, 44, 72, 45, 26],⟨areaIndex (4,8,9),true,(142311/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 44, 72, 47, 6],⟨areaIndex (0,3,7),true,(96739/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 75, 37, 80, 53, 2, 25],⟨areaIndex (2,7,8),true,(111183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 73, 50, 84, 65, 76, 16],⟨areaIndex (0,3,8),true,(146477/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 50],⟨areaIndex (0,3,4),true,(7161/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(7161/25000)⟩, ⟨areaIndex (0,3,8),true,(146477/1000000)⟩, ⟨areaIndex (2,7,8),true,(111183/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(96739/1000000)⟩, ⟨areaIndex (4,8,9),true,(142311/1000000)⟩, ⟨areaIndex (0,4,7),true,(96701/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(38377/250000)⟩, ⟨areaIndex (2,3,7),true,(60217/500000)⟩, ⟨areaIndex (1,3,7),true,(134563/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(94647/250000)⟩, ⟨areaIndex (4,5,7),false,(18059/50000)⟩, ⟨areaIndex (0,5,8),false,(412331/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 75, 47],⟨areaIndex (0,3,5),true,(332477/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 60, 52],⟨areaIndex (2,3,4),true,(153217/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 58, 45],⟨areaIndex (2,4,5),true,(84877/250000)⟩⟩, .regular ⟨.polynomial 15,[59, 5, 43],⟨areaIndex (2,5,7),true,(297183/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 17,[57],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [73, 0] ⟨areaIndex (1,5,9),true,(191003/1000000)⟩, .regular ⟨.polynomial 19,[86],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(346783/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(165123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[42, 62, 16, 14, 3, 2, 1],⟨areaIndex (2,5,7),false,(299673/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(299673/500000)⟩, ⟨areaIndex (2,3,4),false,(165123/250000)⟩, ⟨areaIndex (2,4,5),false,(346783/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(191003/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,5,7),true,(297183/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84877/250000)⟩, ⟨areaIndex (2,3,4),true,(153217/500000)⟩, ⟨areaIndex (0,3,5),true,(332477/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[40, 55, 87, 90, 100, 30],⟨areaIndex (1,5,8),false,(45403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[41, 56, 88, 91, 100, 78, 77],⟨areaIndex (1,7,8),true,(122671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[42, 57, 89, 92, 98, 12, 75],⟨areaIndex (2,3,8),true,(17057/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[43, 58, 90, 93, 97, 74, 11],⟨areaIndex (2,7,8),true,(71023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[5, 67, 75, 23, 51, 50],⟨areaIndex (0,2,7),false,(37237/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 64, 73, 2, 108, 107, 105],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 65, 74, 3, 9],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[10, 66, 75, 4, 8, 33],⟨areaIndex (3,4,8),false,(266203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[8, 60, 4, 76, 53, 3],⟨areaIndex (0,2,8),false,(162669/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[35, 65, 69, 72, 105, 104, 13],⟨areaIndex (0,2,7),true,(128483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[36, 66, 70, 73, 22, 21],⟨areaIndex (0,3,7),true,(13149/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[37, 67, 71, 74, 21, 84],⟨areaIndex (2,3,7),true,(125097/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(125097/1000000)⟩, ⟨areaIndex (0,3,7),true,(13149/125000)⟩, ⟨areaIndex (0,2,7),true,(128483/500000)⟩,
   ⟨areaIndex (0,2,8),false,(162669/250000)⟩, ⟨areaIndex (3,4,8),false,(266203/500000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,2,7),false,(37237/50000)⟩, ⟨areaIndex (2,7,8),true,(71023/500000)⟩,
   ⟨areaIndex (2,3,8),true,(17057/62500)⟩, ⟨areaIndex (1,7,8),true,(122671/1000000)⟩, ⟨areaIndex (1,5,8),false,(45403/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[38, 68, 72, 75, 15, 14],⟨areaIndex (2,5,7),false,(118759/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 67, 71, 76, 115, 114, 7],⟨areaIndex (0,1,7),true,(114681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,4, true⟩,[38, 67, 71, 77, 26, 103],⟨areaIndex (0,4,7),true,(97927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,9, true⟩,[39, 68, 72, 78, 56, 54],⟨areaIndex (0,7,9),false,(4499/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,3, true⟩,[40, 69, 73, 79, 49, 94],⟨areaIndex (1,3,7),false,(21017/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,9, true⟩,[41, 70, 74, 80, 48, 46],⟨areaIndex (1,7,9),false,(698653/1000000)⟩⟩,
   .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [11, 9] ⟨areaIndex (0,2,3),false,(412677/500000)⟩, .regular ⟨.polynomial 23,[8, 4, 82],⟨areaIndex (0,3,4),true,(296119/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[95, 18, 72],⟨areaIndex (1,5,7),true,(308671/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 92, 84],⟨areaIndex (2,3,4),true,(311097/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 90, 81],⟨areaIndex (2,3,5),true,(14341/31250)⟩⟩, .regular ⟨.polynomial 27,[91, 19, 75],⟨areaIndex (2,5,7),true,(164023/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(164023/500000)⟩, ⟨areaIndex (2,3,5),true,(14341/31250)⟩, ⟨areaIndex (2,3,4),true,(311097/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(308671/1000000)⟩, ⟨areaIndex (0,3,4),true,(296119/1000000)⟩, ⟨areaIndex (0,2,3),false,(412677/500000)⟩,
   ⟨areaIndex (1,7,9),false,(698653/1000000)⟩, ⟨areaIndex (1,3,7),false,(21017/40000)⟩, ⟨areaIndex (0,7,9),false,(4499/6250)⟩,
   ⟨areaIndex (0,4,7),true,(97927/1000000)⟩, ⟨areaIndex (0,1,7),true,(114681/1000000)⟩, ⟨areaIndex (2,5,7),false,(118759/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[2, 84, 1, 87, 50],⟨areaIndex (2,3,7),true,(16359/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 93, 87, 29, 115, 2, 27],⟨areaIndex (0,3,8),true,(106737/500000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 86, 117, 1, 30, 89, 28],⟨areaIndex (0,3,7),true,(27119/200000)⟩⟩, .regular ⟨.polynomial 30,[123, 83, 38, 98, 31, 90, 30],⟨areaIndex (0,4,7),true,(108541/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[107, 81, 33, 91, 106, 84, 34],⟨areaIndex (1,4,7),true,(115593/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 82, 96, 92, 101, 85, 35],⟨areaIndex (2,4,7),true,(24943/250000)⟩⟩,
   .regular ⟨.polynomial 33,[126, 85, 7, 120, 34, 92, 72],⟨areaIndex (2,4,8),true,(161237/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 3, 94],⟨areaIndex (0,3,4),true,(21071/62500)⟩⟩,
   .regular ⟨.polynomial 12,[6, 119, 91],⟨areaIndex (0,3,5),true,(199737/500000)⟩⟩, .regular ⟨.polynomial 34,[53, 4, 96],⟨areaIndex (1,3,4),true,(85789/250000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 4, 97],⟨areaIndex (2,3,4),true,(80911/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 103, 90],⟨areaIndex (2,4,5),true,(347237/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(347237/1000000)⟩, ⟨areaIndex (2,3,4),true,(80911/250000)⟩, ⟨areaIndex (1,3,4),true,(85789/250000)⟩,
   ⟨areaIndex (0,3,5),true,(199737/500000)⟩, ⟨areaIndex (0,3,4),true,(21071/62500)⟩, ⟨areaIndex (2,4,8),true,(161237/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(24943/250000)⟩, ⟨areaIndex (1,4,7),true,(115593/1000000)⟩, ⟨areaIndex (0,4,7),true,(108541/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(27119/200000)⟩, ⟨areaIndex (0,3,8),true,(106737/500000)⟩, ⟨areaIndex (2,3,7),true,(16359/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[13],⟨areaIndex (3,4,5),false,(16909/31250)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(169089/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(652763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[79, 94, 126, 129, 25, 10, 18],⟨areaIndex (1,7,8),true,(5799/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[80, 95, 127, 130, 136, 5, 17],⟨areaIndex (2,3,8),true,(17509/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[81, 96, 128, 131, 31, 11, 17],⟨areaIndex (2,7,8),true,(79843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 105, 12, 17, 23, 88],⟨areaIndex (0,2,7),false,(730343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[46, 102, 111, 2, 139, 47],⟨areaIndex (0,2,8),true,(69037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[47, 103, 112, 3, 5, 7],⟨areaIndex (3,4,8),false,(262587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[32, 97, 3, 113, 90, 2],⟨areaIndex (0,2,8),false,(2589/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 102, 106, 109, 142, 141, 50],⟨areaIndex (0,2,7),true,(25727/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[10, 103, 107, 110, 13, 126],⟨areaIndex (1,3,7),true,(34647/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(34647/250000)⟩, ⟨areaIndex (0,2,7),true,(25727/100000)⟩, ⟨areaIndex (0,2,8),false,(2589/4000)⟩,
   ⟨areaIndex (3,4,8),false,(262587/500000)⟩, ⟨areaIndex (0,2,8),true,(69037/500000)⟩, ⟨areaIndex (0,2,7),false,(730343/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(79843/500000)⟩, ⟨areaIndex (2,3,8),true,(17509/62500)⟩, ⟨areaIndex (1,7,8),true,(5799/40000)⟩,
   ⟨areaIndex (2,3,4),false,(652763/1000000)⟩, ⟨areaIndex (2,4,5),false,(169089/250000)⟩, ⟨areaIndex (3,4,5),false,(16909/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 104, 108, 111, 13, 25],⟨areaIndex (2,3,7),true,(67251/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 105, 109, 112, 52, 11],⟨areaIndex (2,5,7),false,(117881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 104, 108, 113, 152, 151, 44],⟨areaIndex (0,1,7),true,(28719/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[75, 104, 108, 114, 12, 123],⟨areaIndex (2,3,7),false,(105599/250000)⟩⟩,
   .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [45, 6] ⟨areaIndex (0,2,3),false,(411501/500000)⟩, .regular ⟨.polynomial 35,[5, 24, 116],⟨areaIndex (1,3,4),true,(347181/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 14, 106],⟨areaIndex (1,5,7),true,(13239/40000)⟩⟩, .regular ⟨.polynomial 25,[6, 25, 118],⟨areaIndex (2,3,4),true,(163637/500000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 124, 115],⟨areaIndex (2,3,5),true,(14567/31250)⟩⟩, .regular ⟨.polynomial 27,[125, 15, 109],⟨areaIndex (2,5,7),true,(172843/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 118, 137, 121, 21],⟨areaIndex (1,3,7),true,(1741/12500)⟩⟩, .regular ⟨.polynomial 4,[3, 119, 2, 122, 22],⟨areaIndex (2,3,7),true,(136369/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(136369/1000000)⟩, ⟨areaIndex (1,3,7),true,(1741/12500)⟩, ⟨areaIndex (2,5,7),true,(172843/500000)⟩,
   ⟨areaIndex (2,3,5),true,(14567/31250)⟩, ⟨areaIndex (2,3,4),true,(163637/500000)⟩, ⟨areaIndex (1,5,7),true,(13239/40000)⟩,
   ⟨areaIndex (1,3,4),true,(347181/1000000)⟩, ⟨areaIndex (0,2,3),false,(411501/500000)⟩, ⟨areaIndex (2,3,7),false,(105599/250000)⟩,
   ⟨areaIndex (0,1,7),true,(28719/250000)⟩, ⟨areaIndex (2,5,7),false,(117881/200000)⟩, ⟨areaIndex (2,3,7),true,(67251/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[30, 120, 2, 123, 8],⟨areaIndex (4,5,7),true,(98077/1000000)⟩⟩, .regular ⟨.polynomial 28,[29, 129, 123, 65, 151, 4, 23],⟨areaIndex (0,3,8),true,(225541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[157, 122, 153, 2, 66, 125, 24],⟨areaIndex (0,3,7),true,(141313/1000000)⟩⟩, .regular ⟨.polynomial 30,[159, 2, 30, 33, 67, 126, 66],⟨areaIndex (0,4,7),true,(24511/200000)⟩⟩,
   .regular ⟨.polynomial 31,[143, 117, 69, 127, 142, 3, 70],⟨areaIndex (1,4,7),true,(58189/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 118, 132, 128, 137, 4, 71],⟨areaIndex (2,4,7),true,(25419/250000)⟩⟩,
   .regular ⟨.polynomial 33,[162, 121, 9, 156, 70, 128, 108],⟨areaIndex (2,4,8),true,(162001/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 3, 130],⟨areaIndex (0,3,4),true,(89217/250000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 155, 127],⟨areaIndex (0,3,5),true,(411541/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 4, 132],⟨areaIndex (1,3,4),true,(174329/500000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 4, 133],⟨areaIndex (2,3,4),true,(66209/200000)⟩⟩, .regular ⟨.polynomial 14,[4, 139, 126],⟨areaIndex (2,4,5),true,(348001/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(348001/1000000)⟩, ⟨areaIndex (2,3,4),true,(66209/200000)⟩, ⟨areaIndex (1,3,4),true,(174329/500000)⟩,
   ⟨areaIndex (0,3,5),true,(411541/1000000)⟩, ⟨areaIndex (0,3,4),true,(89217/250000)⟩, ⟨areaIndex (2,4,8),true,(162001/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(25419/250000)⟩, ⟨areaIndex (1,4,7),true,(58189/500000)⟩, ⟨areaIndex (0,4,7),true,(24511/200000)⟩,
   ⟨areaIndex (0,3,7),true,(141313/1000000)⟩, ⟨areaIndex (0,3,8),true,(225541/1000000)⟩, ⟨areaIndex (4,5,7),true,(98077/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[135, 132, 11],⟨areaIndex (3,4,5),true,(284077/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(29803/50000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [153, 0] ⟨areaIndex (1,5,9),true,(193301/1000000)⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(715923/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (3,4,5),false,(16683/31250)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(133791/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(651999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[119, 134, 166, 169, 28, 14, 24],⟨areaIndex (1,7,8),true,(74349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[120, 135, 167, 170, 176, 9, 23],⟨areaIndex (2,3,8),true,(282419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[121, 136, 168, 171, 34, 15, 23],⟨areaIndex (2,7,8),true,(163787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 145, 16, 22, 29, 128],⟨areaIndex (0,2,7),false,(729733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 146, 17, 23, 39, 21, 173],⟨areaIndex (0,7,8),true,(60049/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60049/500000)⟩, ⟨areaIndex (0,2,7),false,(729733/1000000)⟩, ⟨areaIndex (2,7,8),true,(163787/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(282419/1000000)⟩, ⟨areaIndex (1,7,8),true,(74349/500000)⟩, ⟨areaIndex (2,3,4),false,(651999/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133791/200000)⟩, ⟨areaIndex (3,4,5),false,(16683/31250)⟩, ⟨areaIndex (2,3,5),false,(715923/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(193301/1000000)⟩, ⟨areaIndex (3,5,9),false,(29803/50000)⟩, ⟨areaIndex (3,4,5),true,(284077/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 143, 152, 3, 187, 186, 184],⟨areaIndex (0,1,8),true,(20111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 144, 153, 4, 181, 89],⟨areaIndex (0,2,8),true,(139939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 145, 154, 5, 10],⟨areaIndex (2,3,8),false,(529923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 146, 155, 6, 8, 10],⟨areaIndex (3,4,8),false,(260349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[38, 140, 6, 156, 133, 5],⟨areaIndex (0,2,8),false,(129239/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 28, 149, 152, 185, 184, 93],⟨areaIndex (0,2,7),true,(257639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[13, 29, 150, 153, 20, 169],⟨areaIndex (1,3,7),true,(8839/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 30, 151, 154, 20, 34],⟨areaIndex (2,3,7),true,(138873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 31, 152, 155, 16, 14],⟨areaIndex (2,5,7),false,(23321/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 147, 151, 156, 195, 194, 8],⟨areaIndex (0,1,7),true,(57517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[118, 147, 151, 157, 15, 166],⟨areaIndex (2,3,7),false,(421883/1000000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [8, 6] ⟨areaIndex (0,2,3),false,(814477/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(814477/1000000)⟩, ⟨areaIndex (2,3,7),false,(421883/1000000)⟩, ⟨areaIndex (0,1,7),true,(57517/500000)⟩,
   ⟨areaIndex (2,5,7),false,(23321/40000)⟩, ⟨areaIndex (2,3,7),true,(138873/1000000)⟩, ⟨areaIndex (1,3,7),true,(8839/62500)⟩,
   ⟨areaIndex (0,2,7),true,(257639/1000000)⟩, ⟨areaIndex (0,2,8),false,(129239/200000)⟩, ⟨areaIndex (3,4,8),false,(260349/500000)⟩,
   ⟨areaIndex (2,3,8),false,(529923/1000000)⟩, ⟨areaIndex (0,2,8),true,(139939/1000000)⟩, ⟨areaIndex (0,1,8),true,(20111/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[183, 12, 148],⟨areaIndex (0,5,7),true,(153049/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 32, 160],⟨areaIndex (1,3,4),true,(175401/500000)⟩⟩,
   .regular ⟨.polynomial 24,[173, 18, 150],⟨areaIndex (1,5,7),true,(167349/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 33, 162],⟨areaIndex (2,3,4),true,(333549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 168, 159],⟨areaIndex (2,3,5),true,(468419/1000000)⟩⟩, .regular ⟨.polynomial 27,[169, 19, 153],⟨areaIndex (2,5,7),true,(349787/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 162, 181, 165, 25],⟨areaIndex (1,3,7),true,(70899/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 163, 2, 166, 26],⟨areaIndex (2,3,7),true,(69853/500000)⟩⟩,
   .regular ⟨.polynomial 39,[108, 156, 7, 172, 11],⟨areaIndex (0,5,8),true,(9333/100000)⟩⟩, .regular ⟨.polynomial 36,[39, 165, 3, 168, 10],⟨areaIndex (4,5,7),true,(311/3125)⟩⟩,
   .regular ⟨.polynomial 28,[38, 174, 168, 110, 196, 5, 28],⟨areaIndex (0,3,8),true,(46219/200000)⟩⟩, .regular ⟨.polynomial 29,[202, 167, 198, 3, 111, 170, 29],⟨areaIndex (0,3,7),true,(36067/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(36067/250000)⟩, ⟨areaIndex (0,3,8),true,(46219/200000)⟩, ⟨areaIndex (4,5,7),true,(311/3125)⟩,
   ⟨areaIndex (0,5,8),true,(9333/100000)⟩, ⟨areaIndex (2,3,7),true,(69853/500000)⟩, ⟨areaIndex (1,3,7),true,(70899/500000)⟩,
   ⟨areaIndex (2,5,7),true,(349787/1000000)⟩, ⟨areaIndex (2,3,5),true,(468419/1000000)⟩, ⟨areaIndex (2,3,4),true,(333549/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(167349/500000)⟩, ⟨areaIndex (1,3,4),true,(175401/500000)⟩, ⟨areaIndex (0,5,7),true,(153049/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[204, 2, 39, 42, 112, 171, 32],⟨areaIndex (0,4,7),true,(15833/125000)⟩⟩, .regular ⟨.polynomial 31,[188, 162, 34, 172, 187, 3, 35],⟨areaIndex (1,4,7),true,(117953/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 163, 177, 173, 182, 4, 36],⟨areaIndex (2,4,7),true,(51561/500000)⟩⟩, .regular ⟨.polynomial 33,[207, 166, 10, 201, 115, 173, 153],⟨areaIndex (2,4,8),true,(162241/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 175],⟨areaIndex (0,3,4),true,(90983/250000)⟩⟩, .regular ⟨.polynomial 40,[203, 8, 168],⟨areaIndex (0,4,5),true,(27933/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 30, 166],⟨areaIndex (0,5,7),true,(76607/250000)⟩⟩, .regular ⟨.polynomial 34,[12, 5, 178],⟨areaIndex (1,3,4),true,(352751/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 5, 179],⟨areaIndex (2,3,4),true,(83957/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 185, 172],⟨areaIndex (2,4,5),true,(348241/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[181, 178, 12],⟨areaIndex (3,4,5),true,(3569/12500)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(594617/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(594617/1000000)⟩, ⟨areaIndex (3,4,5),true,(3569/12500)⟩, ⟨areaIndex (2,4,5),true,(348241/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(83957/250000)⟩, ⟨areaIndex (1,3,4),true,(352751/1000000)⟩, ⟨areaIndex (0,5,7),true,(76607/250000)⟩,
   ⟨areaIndex (0,4,5),true,(27933/100000)⟩, ⟨areaIndex (0,3,4),true,(90983/250000)⟩, ⟨areaIndex (2,4,8),true,(162241/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(51561/500000)⟩, ⟨areaIndex (1,4,7),true,(117953/1000000)⟩, ⟨areaIndex (0,4,7),true,(15833/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [199, 0] ⟨areaIndex (1,5,9),true,(38791/200000)⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(27933/100000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(8931/12500)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(531581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(166043/250000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(651759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[166, 181, 21, 216, 32, 16, 27],⟨areaIndex (1,7,8),true,(2338/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[167, 182, 22, 217, 223, 10, 26],⟨areaIndex (2,3,8),true,(141787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[168, 183, 23, 218, 38, 17, 26],⟨areaIndex (2,7,8),true,(82739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 192, 18, 25, 33, 175],⟨areaIndex (0,2,7),false,(728261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 193, 19, 26, 44, 23, 220],⟨areaIndex (0,7,8),true,(121547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 190, 199, 3, 234, 233, 231],⟨areaIndex (0,1,8),true,(10057/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(10057/100000)⟩, ⟨areaIndex (0,7,8),true,(121547/1000000)⟩, ⟨areaIndex (0,2,7),false,(728261/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(82739/500000)⟩, ⟨areaIndex (2,3,8),true,(141787/500000)⟩, ⟨areaIndex (1,7,8),true,(2338/15625)⟩,
   ⟨areaIndex (2,3,4),false,(651759/1000000)⟩, ⟨areaIndex (2,4,5),false,(166043/250000)⟩, ⟨areaIndex (3,4,5),false,(531581/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(8931/12500)⟩, ⟨areaIndex (0,2,5),true,(27933/100000)⟩, ⟨areaIndex (1,5,9),true,(38791/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 191, 200, 4, 228, 10],⟨areaIndex (0,2,8),true,(35201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 192, 201, 5, 10],⟨areaIndex (2,3,8),false,(3303/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 193, 202, 6, 8, 10],⟨areaIndex (3,4,8),false,(20769/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[42, 187, 6, 203, 180, 5],⟨areaIndex (0,2,8),false,(644541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[43, 188, 7, 204, 14, 21],⟨areaIndex (0,5,8),true,(18687/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 197, 200, 233, 232, 15],⟨areaIndex (0,2,7),true,(51563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 32, 198, 201, 22, 217],⟨areaIndex (1,3,7),true,(71373/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 199, 202, 22, 38],⟨areaIndex (2,3,7),true,(70351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 200, 203, 17, 15],⟨areaIndex (2,5,7),false,(580681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 195, 199, 204, 243, 242, 9],⟨areaIndex (0,1,7),true,(23017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[166, 195, 199, 205, 16, 214],⟨areaIndex (2,3,7),false,(210861/500000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 7] ⟨areaIndex (0,2,3),false,(162229/200000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(162229/200000)⟩, ⟨areaIndex (2,3,7),false,(210861/500000)⟩, ⟨areaIndex (0,1,7),true,(23017/200000)⟩,
   ⟨areaIndex (2,5,7),false,(580681/1000000)⟩, ⟨areaIndex (2,3,7),true,(70351/500000)⟩, ⟨areaIndex (1,3,7),true,(71373/500000)⟩,
   ⟨areaIndex (0,2,7),true,(51563/200000)⟩, ⟨areaIndex (0,5,8),true,(18687/200000)⟩, ⟨areaIndex (0,2,8),false,(644541/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(20769/40000)⟩, ⟨areaIndex (2,3,8),false,(3303/6250)⟩, ⟨areaIndex (0,2,8),true,(35201/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[37, 7, 203],⟨areaIndex (0,3,5),true,(41753/100000)⟩⟩, .regular ⟨.polynomial 0,[235, 8, 200],⟨areaIndex (0,4,5),true,(55887/200000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 15, 198],⟨areaIndex (0,5,7),true,(153991/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 210],⟨areaIndex (1,3,4),true,(353699/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[223, 21, 200],⟨areaIndex (1,5,7),true,(20977/62500)⟩⟩, .regular ⟨.polynomial 25,[9, 38, 212],⟨areaIndex (2,3,4),true,(42103/125000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 218, 209],⟨areaIndex (2,3,5),true,(234787/500000)⟩⟩, .regular ⟨.polynomial 27,[219, 22, 203],⟨areaIndex (2,5,7),true,(175739/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 212, 231, 215, 28],⟨areaIndex (1,3,7),true,(142911/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 213, 2, 216, 29],⟨areaIndex (2,3,7),true,(141079/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 206, 7, 222, 13],⟨areaIndex (0,5,8),true,(94061/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 215, 3, 218, 12],⟨areaIndex (4,5,7),true,(401/4000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(401/4000)⟩, ⟨areaIndex (0,5,8),true,(94061/1000000)⟩, ⟨areaIndex (2,3,7),true,(141079/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(142911/1000000)⟩, ⟨areaIndex (2,5,7),true,(175739/500000)⟩, ⟨areaIndex (2,3,5),true,(234787/500000)⟩,
   ⟨areaIndex (2,3,4),true,(42103/125000)⟩, ⟨areaIndex (1,5,7),true,(20977/62500)⟩, ⟨areaIndex (1,3,4),true,(353699/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(153991/500000)⟩, ⟨areaIndex (0,4,5),true,(55887/200000)⟩, ⟨areaIndex (0,3,5),true,(41753/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[43, 224, 218, 34, 246, 5, 31],⟨areaIndex (0,3,8),true,(234049/1000000)⟩⟩, .regular ⟨.polynomial 29,[252, 217, 11, 3, 35, 220, 32],⟨areaIndex (0,3,7),true,(73011/500000)⟩⟩,
   .regular ⟨.polynomial 30,[254, 2, 13, 47, 36, 221, 35],⟨areaIndex (0,4,7),true,(25779/200000)⟩⟩, .regular ⟨.polynomial 31,[238, 212, 38, 222, 237, 3, 39],⟨areaIndex (1,4,7),true,(14807/125000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 213, 227, 223, 232, 4, 40],⟨areaIndex (2,4,7),true,(103667/1000000)⟩⟩, .regular ⟨.polynomial 33,[257, 216, 10, 251, 39, 223, 203],⟨areaIndex (2,4,8),true,(40617/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 225],⟨areaIndex (0,3,4),true,(367917/1000000)⟩⟩, .regular ⟨.polynomial 40,[253, 8, 218],⟨areaIndex (0,4,5),true,(280061/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 33, 216],⟨areaIndex (0,5,7),true,(4822/15625)⟩⟩, .regular ⟨.polynomial 34,[12, 5, 228],⟨areaIndex (1,3,4),true,(354367/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 5, 229],⟨areaIndex (2,3,4),true,(168873/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 235, 222],⟨areaIndex (2,4,5),true,(87117/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(87117/250000)⟩, ⟨areaIndex (2,3,4),true,(168873/500000)⟩, ⟨areaIndex (1,3,4),true,(354367/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4822/15625)⟩, ⟨areaIndex (0,4,5),true,(280061/1000000)⟩, ⟨areaIndex (0,3,4),true,(367917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(40617/250000)⟩, ⟨areaIndex (2,4,7),true,(103667/1000000)⟩, ⟨areaIndex (1,4,7),true,(14807/125000)⟩,
   ⟨areaIndex (0,4,7),true,(25779/200000)⟩, ⟨areaIndex (0,3,7),true,(73011/500000)⟩, ⟨areaIndex (0,3,8),true,(234049/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[231, 228, 12],⟨areaIndex (3,4,5),true,(229/800)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(593887/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [249, 0] ⟨areaIndex (1,5,9),true,(38857/200000)⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(280061/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(571/800)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(265213/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(331127/500000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(162883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[216, 231, 21, 266, 34, 16, 27],⟨areaIndex (1,7,8),true,(29979/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[217, 232, 22, 267, 273, 10, 26],⟨areaIndex (2,3,8),true,(35523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[218, 233, 23, 268, 40, 17, 26],⟨areaIndex (2,7,8),true,(2596/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 242, 18, 25, 35, 225],⟨areaIndex (0,2,7),false,(14553/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(14553/20000)⟩, ⟨areaIndex (2,7,8),true,(2596/15625)⟩, ⟨areaIndex (2,3,8),true,(35523/125000)⟩,
   ⟨areaIndex (1,7,8),true,(29979/200000)⟩, ⟨areaIndex (2,3,4),false,(162883/250000)⟩, ⟨areaIndex (2,4,5),false,(331127/500000)⟩,
   ⟨areaIndex (3,4,5),false,(265213/500000)⟩, ⟨areaIndex (2,3,5),false,(571/800)⟩, ⟨areaIndex (0,2,5),true,(280061/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(38857/200000)⟩, ⟨areaIndex (3,5,9),false,(593887/1000000)⟩, ⟨areaIndex (3,4,5),true,(229/800)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 243, 19, 26, 47, 23, 270],⟨areaIndex (0,7,8),true,(61133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 240, 249, 3, 284, 283, 281],⟨areaIndex (0,1,8),true,(50289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 241, 250, 4, 278, 10],⟨areaIndex (0,2,8),true,(70739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 242, 251, 5, 10],⟨areaIndex (2,3,8),false,(2111/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 243, 252, 6, 8, 10],⟨areaIndex (3,4,8),false,(25921/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[44, 237, 6, 253, 230, 5],⟨areaIndex (0,2,8),false,(643913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[45, 238, 7, 254, 14, 21],⟨areaIndex (0,5,8),true,(94279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 247, 250, 283, 282, 15],⟨areaIndex (0,2,7),true,(64501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 32, 248, 251, 22, 267],⟨areaIndex (1,3,7),true,(7167/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 249, 252, 22, 38],⟨areaIndex (2,3,7),true,(35387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 250, 253, 17, 15],⟨areaIndex (2,5,7),false,(579579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 245, 249, 254, 293, 292, 9],⟨areaIndex (0,1,7),true,(115113/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(115113/1000000)⟩, ⟨areaIndex (2,5,7),false,(579579/1000000)⟩, ⟨areaIndex (2,3,7),true,(35387/250000)⟩,
   ⟨areaIndex (1,3,7),true,(7167/50000)⟩, ⟨areaIndex (0,2,7),true,(64501/250000)⟩, ⟨areaIndex (0,5,8),true,(94279/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(643913/1000000)⟩, ⟨areaIndex (3,4,8),false,(25921/50000)⟩, ⟨areaIndex (2,3,8),false,(2111/4000)⟩,
   ⟨areaIndex (0,2,8),true,(70739/500000)⟩, ⟨areaIndex (0,1,8),true,(50289/500000)⟩, ⟨areaIndex (0,7,8),true,(61133/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[216, 245, 249, 255, 16, 264],⟨areaIndex (2,3,7),false,(42157/100000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 7] ⟨areaIndex (0,2,3),false,(404801/500000)⟩,
   .regular ⟨.polynomial 42,[37, 7, 253],⟨areaIndex (0,3,5),true,(26333/62500)⟩⟩, .regular ⟨.polynomial 0,[285, 8, 250],⟨areaIndex (0,4,5),true,(280279/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 15, 248],⟨areaIndex (0,5,7),true,(61909/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 260],⟨areaIndex (1,3,4),true,(88699/250000)⟩⟩,
   .regular ⟨.polynomial 24,[273, 21, 250],⟨areaIndex (1,5,7),true,(67179/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 38, 262],⟨areaIndex (2,3,4),true,(67643/200000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 268, 259],⟨areaIndex (2,3,5),true,(58773/125000)⟩⟩, .regular ⟨.polynomial 27,[269, 22, 253],⟨areaIndex (2,5,7),true,(22009/62500)⟩⟩,
   .regular ⟨.polynomial 3,[4, 262, 281, 265, 28],⟨areaIndex (1,3,7),true,(28683/200000)⟩⟩, .regular ⟨.polynomial 4,[3, 263, 2, 266, 29],⟨areaIndex (2,3,7),true,(141737/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(141737/1000000)⟩, ⟨areaIndex (1,3,7),true,(28683/200000)⟩, ⟨areaIndex (2,5,7),true,(22009/62500)⟩,
   ⟨areaIndex (2,3,5),true,(58773/125000)⟩, ⟨areaIndex (2,3,4),true,(67643/200000)⟩, ⟨areaIndex (1,5,7),true,(67179/200000)⟩,
   ⟨areaIndex (1,3,4),true,(88699/250000)⟩, ⟨areaIndex (0,5,7),true,(61909/200000)⟩, ⟨areaIndex (0,4,5),true,(280279/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26333/62500)⟩, ⟨areaIndex (0,2,3),false,(404801/500000)⟩, ⟨areaIndex (2,3,7),false,(42157/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[32, 256, 7, 272, 13],⟨areaIndex (0,5,8),true,(5913/62500)⟩⟩, .regular ⟨.polynomial 36,[44, 265, 3, 268, 12],⟨areaIndex (4,5,7),true,(100553/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[43, 274, 268, 34, 296, 5, 31],⟨areaIndex (0,3,8),true,(1473/6250)⟩⟩, .regular ⟨.polynomial 29,[302, 267, 11, 3, 35, 270, 32],⟨areaIndex (0,3,7),true,(73503/500000)⟩⟩,
   .regular ⟨.polynomial 30,[304, 2, 13, 47, 36, 271, 35],⟨areaIndex (0,4,7),true,(13009/100000)⟩⟩, .regular ⟨.polynomial 31,[288, 262, 38, 272, 287, 3, 39],⟨areaIndex (1,4,7),true,(118701/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 263, 277, 273, 282, 4, 40],⟨areaIndex (2,4,7),true,(51969/500000)⟩⟩, .regular ⟨.polynomial 33,[307, 266, 10, 301, 39, 273, 253],⟨areaIndex (2,4,8),true,(40691/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 275],⟨areaIndex (0,3,4),true,(23131/62500)⟩⟩, .regular ⟨.polynomial 40,[303, 8, 268],⟨areaIndex (0,4,5),true,(8769/31250)⟩⟩,
   .regular ⟨.polynomial 41,[9, 33, 266],⟨areaIndex (0,5,7),true,(154937/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 5, 278],⟨areaIndex (1,3,4),true,(88779/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(88779/250000)⟩, ⟨areaIndex (0,5,7),true,(154937/500000)⟩, ⟨areaIndex (0,4,5),true,(8769/31250)⟩,
   ⟨areaIndex (0,3,4),true,(23131/62500)⟩, ⟨areaIndex (2,4,8),true,(40691/250000)⟩, ⟨areaIndex (2,4,7),true,(51969/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118701/1000000)⟩, ⟨areaIndex (0,4,7),true,(13009/100000)⟩, ⟨areaIndex (0,3,7),true,(73503/500000)⟩,
   ⟨areaIndex (0,3,8),true,(1473/6250)⟩, ⟨areaIndex (4,5,7),true,(100553/1000000)⟩, ⟨areaIndex (0,5,8),true,(5913/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[12, 5, 279],⟨areaIndex (2,3,4),true,(13547/40000)⟩⟩, .regular ⟨.polynomial 14,[5, 285, 272],⟨areaIndex (2,4,5),true,(87191/250000)⟩⟩,
   .regular ⟨.polynomial 37,[281, 278, 12],⟨areaIndex (3,4,5),true,(286553/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(37099/62500)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [299, 0] ⟨areaIndex (1,5,9),true,(97211/500000)⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(8769/31250)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(713447/1000000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(66227/125000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(26453/40000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(162809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[266, 281, 21, 316, 34, 16, 27],⟨areaIndex (1,7,8),true,(149997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[267, 282, 22, 317, 323, 10, 26],⟨areaIndex (2,3,8),true,(71131/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(71131/250000)⟩, ⟨areaIndex (1,7,8),true,(149997/1000000)⟩, ⟨areaIndex (2,3,4),false,(162809/250000)⟩,
   ⟨areaIndex (2,4,5),false,(26453/40000)⟩, ⟨areaIndex (3,4,5),false,(66227/125000)⟩, ⟨areaIndex (2,3,5),false,(713447/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(8769/31250)⟩, ⟨areaIndex (1,5,9),true,(97211/500000)⟩, ⟨areaIndex (3,5,9),false,(37099/62500)⟩,
   ⟨areaIndex (3,4,5),true,(286553/1000000)⟩, ⟨areaIndex (2,4,5),true,(87191/250000)⟩, ⟨areaIndex (2,3,4),true,(13547/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[268, 283, 23, 318, 40, 17, 26],⟨areaIndex (2,7,8),true,(2601/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 292, 18, 25, 35, 275],⟨areaIndex (0,2,7),false,(363663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 293, 19, 26, 47, 23, 320],⟨areaIndex (0,7,8),true,(61347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 290, 299, 3, 334, 333, 331],⟨areaIndex (0,1,8),true,(100581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 291, 300, 4, 328, 10],⟨areaIndex (0,2,8),true,(141889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 292, 301, 5, 10],⟨areaIndex (2,3,8),false,(527447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 293, 302, 6, 8, 10],⟨areaIndex (3,4,8),false,(517923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[44, 287, 6, 303, 280, 5],⟨areaIndex (0,2,8),false,(64361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[45, 288, 7, 304, 14, 21],⟨areaIndex (0,5,8),true,(94749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 297, 300, 333, 332, 15],⟨areaIndex (0,2,7),true,(64533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 32, 298, 301, 22, 317],⟨areaIndex (1,3,7),true,(35909/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 299, 302, 22, 38],⟨areaIndex (2,3,7),true,(141981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(141981/1000000)⟩, ⟨areaIndex (1,3,7),true,(35909/250000)⟩, ⟨areaIndex (0,2,7),true,(64533/250000)⟩,
   ⟨areaIndex (0,5,8),true,(94749/1000000)⟩, ⟨areaIndex (0,2,8),false,(64361/100000)⟩, ⟨areaIndex (3,4,8),false,(517923/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(527447/1000000)⟩, ⟨areaIndex (0,2,8),true,(141889/1000000)⟩, ⟨areaIndex (0,1,8),true,(100581/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61347/500000)⟩, ⟨areaIndex (0,2,7),false,(363663/500000)⟩, ⟨areaIndex (2,7,8),true,(2601/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 300, 303, 17, 15],⟨areaIndex (2,5,7),false,(115813/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 295, 299, 304, 343, 342, 9],⟨areaIndex (0,1,7),true,(115129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[266, 295, 299, 305, 16, 314],⟨areaIndex (2,3,7),false,(105343/250000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 7] ⟨areaIndex (0,2,3),false,(404467/500000)⟩,
   .regular ⟨.polynomial 42,[37, 7, 303],⟨areaIndex (0,3,5),true,(423429/1000000)⟩⟩, .regular ⟨.polynomial 0,[335, 8, 300],⟨areaIndex (0,4,5),true,(280749/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 15, 298],⟨areaIndex (0,5,7),true,(310443/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 310],⟨areaIndex (1,3,4),true,(355337/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[323, 21, 300],⟨areaIndex (1,5,7),true,(335997/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 38, 312],⟨areaIndex (2,3,4),true,(338919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 318, 309],⟨areaIndex (2,3,5),true,(117631/250000)⟩⟩, .regular ⟨.polynomial 27,[319, 22, 303],⟨areaIndex (2,5,7),true,(22029/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(22029/62500)⟩, ⟨areaIndex (2,3,5),true,(117631/250000)⟩, ⟨areaIndex (2,3,4),true,(338919/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(335997/1000000)⟩, ⟨areaIndex (1,3,4),true,(355337/1000000)⟩, ⟨areaIndex (0,5,7),true,(310443/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(280749/1000000)⟩, ⟨areaIndex (0,3,5),true,(423429/1000000)⟩, ⟨areaIndex (0,2,3),false,(404467/500000)⟩,
   ⟨areaIndex (2,3,7),false,(105343/250000)⟩, ⟨areaIndex (0,1,7),true,(115129/1000000)⟩, ⟨areaIndex (2,5,7),false,(115813/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 3,[4, 312, 331, 315, 28],⟨areaIndex (1,3,7),true,(5747/40000)⟩⟩, .regular ⟨.polynomial 4,[3, 313, 2, 316, 29],⟨areaIndex (2,3,7),true,(142083/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 306, 7, 322, 13],⟨areaIndex (0,5,8),true,(23731/250000)⟩⟩, .regular ⟨.polynomial 36,[44, 315, 3, 318, 12],⟨areaIndex (4,5,7),true,(100731/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[43, 324, 318, 34, 346, 5, 31],⟨areaIndex (0,3,8),true,(59149/250000)⟩⟩, .regular ⟨.polynomial 29,[352, 317, 11, 3, 35, 320, 32],⟨areaIndex (0,3,7),true,(147537/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[354, 2, 13, 47, 36, 321, 35],⟨areaIndex (0,4,7),true,(6537/50000)⟩⟩, .regular ⟨.polynomial 31,[338, 312, 38, 322, 337, 3, 39],⟨areaIndex (1,4,7),true,(118811/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 313, 327, 323, 332, 4, 40],⟨areaIndex (2,4,7),true,(13009/125000)⟩⟩, .regular ⟨.polynomial 33,[357, 316, 10, 351, 39, 323, 303],⟨areaIndex (2,4,8),true,(81487/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 325],⟨areaIndex (0,3,4),true,(371277/1000000)⟩⟩, .regular ⟨.polynomial 40,[353, 8, 318],⟨areaIndex (0,4,5),true,(70231/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(70231/250000)⟩, ⟨areaIndex (0,3,4),true,(371277/1000000)⟩, ⟨areaIndex (2,4,8),true,(81487/500000)⟩,
   ⟨areaIndex (2,4,7),true,(13009/125000)⟩, ⟨areaIndex (1,4,7),true,(118811/1000000)⟩, ⟨areaIndex (0,4,7),true,(6537/50000)⟩,
   ⟨areaIndex (0,3,7),true,(147537/1000000)⟩, ⟨areaIndex (0,3,8),true,(59149/250000)⟩, ⟨areaIndex (4,5,7),true,(100731/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23731/250000)⟩, ⟨areaIndex (2,3,7),true,(142083/1000000)⟩, ⟨areaIndex (1,3,7),true,(5747/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[9, 33, 316],⟨areaIndex (0,5,7),true,(155309/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 5, 328],⟨areaIndex (1,3,4),true,(177743/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 5, 329],⟨areaIndex (2,3,4),true,(67831/200000)⟩⟩, .regular ⟨.polynomial 14,[5, 335, 322],⟨areaIndex (2,4,5),true,(174487/500000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 328, 12],⟨areaIndex (3,4,5),true,(286731/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(296703/500000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [349, 0] ⟨areaIndex (1,5,9),true,(194503/1000000)⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(70231/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(713269/1000000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(132369/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(132169/200000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(325513/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(325513/500000)⟩, ⟨areaIndex (2,4,5),false,(132169/200000)⟩, ⟨areaIndex (3,4,5),false,(132369/250000)⟩,
   ⟨areaIndex (2,3,5),false,(713269/1000000)⟩, ⟨areaIndex (0,2,5),true,(70231/250000)⟩, ⟨areaIndex (1,5,9),true,(194503/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(296703/500000)⟩, ⟨areaIndex (3,4,5),true,(286731/1000000)⟩, ⟨areaIndex (2,4,5),true,(174487/500000)⟩,
   ⟨areaIndex (2,3,4),true,(67831/200000)⟩, ⟨areaIndex (1,3,4),true,(177743/500000)⟩, ⟨areaIndex (0,5,7),true,(155309/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[316, 331, 21, 366, 34, 16, 27],⟨areaIndex (1,7,8),true,(150043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[317, 332, 22, 367, 373, 10, 26],⟨areaIndex (2,3,8),true,(284711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[318, 333, 23, 368, 40, 17, 26],⟨areaIndex (2,7,8),true,(83313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 342, 18, 25, 35, 325],⟨areaIndex (0,2,7),false,(727167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 343, 19, 26, 47, 23, 370],⟨areaIndex (0,7,8),true,(61469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 340, 349, 3, 384, 383, 381],⟨areaIndex (0,1,8),true,(100583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 341, 350, 4, 378, 10],⟨areaIndex (0,2,8),true,(1137/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 342, 351, 5, 10],⟨areaIndex (2,3,8),false,(527269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 343, 352, 6, 8, 10],⟨areaIndex (3,4,8),false,(64703/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[44, 337, 6, 353, 330, 5],⟨areaIndex (0,2,8),false,(643467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[45, 338, 7, 354, 14, 21],⟨areaIndex (0,5,8),true,(95003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 347, 350, 383, 382, 15],⟨areaIndex (0,2,7),true,(129103/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(129103/500000)⟩, ⟨areaIndex (0,5,8),true,(95003/1000000)⟩, ⟨areaIndex (0,2,8),false,(643467/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(64703/125000)⟩, ⟨areaIndex (2,3,8),false,(527269/1000000)⟩, ⟨areaIndex (0,2,8),true,(1137/8000)⟩,
   ⟨areaIndex (0,1,8),true,(100583/1000000)⟩, ⟨areaIndex (0,7,8),true,(61469/500000)⟩, ⟨areaIndex (0,2,7),false,(727167/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(83313/500000)⟩, ⟨areaIndex (2,3,8),true,(284711/1000000)⟩, ⟨areaIndex (1,7,8),true,(150043/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 32, 348, 351, 22, 367],⟨areaIndex (1,3,7),true,(143793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 349, 352, 22, 38],⟨areaIndex (2,3,7),true,(17777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 350, 353, 17, 15],⟨areaIndex (2,5,7),false,(578779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 345, 349, 354, 393, 392, 9],⟨areaIndex (0,1,7),true,(57569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[316, 345, 349, 355, 16, 364],⟨areaIndex (2,3,7),false,(421231/1000000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 7] ⟨areaIndex (0,2,3),false,(161713/200000)⟩,
   .regular ⟨.polynomial 42,[37, 7, 353],⟨areaIndex (0,3,5),true,(424599/1000000)⟩⟩, .regular ⟨.polynomial 0,[385, 8, 350],⟨areaIndex (0,4,5),true,(281003/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 15, 348],⟨areaIndex (0,5,7),true,(310941/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 360],⟨areaIndex (1,3,4),true,(88901/250000)⟩⟩,
   .regular ⟨.polynomial 24,[373, 21, 350],⟨areaIndex (1,5,7),true,(336043/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 38, 362],⟨areaIndex (2,3,4),true,(42411/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42411/125000)⟩, ⟨areaIndex (1,5,7),true,(336043/1000000)⟩, ⟨areaIndex (1,3,4),true,(88901/250000)⟩,
   ⟨areaIndex (0,5,7),true,(310941/1000000)⟩, ⟨areaIndex (0,4,5),true,(281003/1000000)⟩, ⟨areaIndex (0,3,5),true,(424599/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(161713/200000)⟩, ⟨areaIndex (2,3,7),false,(421231/1000000)⟩, ⟨areaIndex (0,1,7),true,(57569/500000)⟩,
   ⟨areaIndex (2,5,7),false,(578779/1000000)⟩, ⟨areaIndex (2,3,7),true,(17777/125000)⟩, ⟨areaIndex (1,3,7),true,(143793/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[22, 368, 359],⟨areaIndex (2,3,5),true,(470711/1000000)⟩⟩, .regular ⟨.polynomial 27,[369, 22, 353],⟨areaIndex (2,5,7),true,(176313/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 362, 381, 365, 28],⟨areaIndex (1,3,7),true,(71907/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 363, 2, 366, 29],⟨areaIndex (2,3,7),true,(2223/15625)⟩⟩,
   .regular ⟨.polynomial 39,[32, 356, 7, 372, 13],⟨areaIndex (0,5,8),true,(47551/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 365, 3, 368, 12],⟨areaIndex (4,5,7),true,(10083/100000)⟩⟩,
   .regular ⟨.polynomial 28,[43, 374, 368, 34, 396, 5, 31],⟨areaIndex (0,3,8),true,(118547/500000)⟩⟩, .regular ⟨.polynomial 29,[402, 367, 11, 3, 35, 370, 32],⟨areaIndex (0,3,7),true,(9239/62500)⟩⟩,
   .regular ⟨.polynomial 30,[404, 2, 13, 47, 36, 371, 35],⟨areaIndex (0,4,7),true,(16387/125000)⟩⟩, .regular ⟨.polynomial 31,[388, 362, 38, 372, 387, 3, 39],⟨areaIndex (1,4,7),true,(951/8000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 363, 377, 373, 382, 4, 40],⟨areaIndex (2,4,7),true,(26037/250000)⟩⟩, .regular ⟨.polynomial 33,[407, 366, 10, 401, 39, 373, 353],⟨areaIndex (2,4,8),true,(81547/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(81547/500000)⟩, ⟨areaIndex (2,4,7),true,(26037/250000)⟩, ⟨areaIndex (1,4,7),true,(951/8000)⟩,
   ⟨areaIndex (0,4,7),true,(16387/125000)⟩, ⟨areaIndex (0,3,7),true,(9239/62500)⟩, ⟨areaIndex (0,3,8),true,(118547/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10083/100000)⟩, ⟨areaIndex (0,5,8),true,(47551/500000)⟩, ⟨areaIndex (2,3,7),true,(2223/15625)⟩,
   ⟨areaIndex (1,3,7),true,(71907/500000)⟩, ⟨areaIndex (2,5,7),true,(176313/500000)⟩, ⟨areaIndex (2,3,5),true,(470711/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[4, 3, 375],⟨areaIndex (0,3,4),true,(4649/12500)⟩⟩, .regular ⟨.polynomial 40,[403, 8, 368],⟨areaIndex (0,4,5),true,(140551/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 33, 366],⟨areaIndex (0,5,7),true,(972/3125)⟩⟩, .regular ⟨.polynomial 34,[12, 5, 378],⟨areaIndex (1,3,4),true,(355689/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 5, 379],⟨areaIndex (2,3,4),true,(16971/50000)⟩⟩, .regular ⟨.polynomial 14,[5, 385, 372],⟨areaIndex (2,4,5),true,(174547/500000)⟩⟩,
   .regular ⟨.polynomial 37,[381, 378, 12],⟨areaIndex (3,4,5),true,(28683/100000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (3,5,9),false,(593307/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [399, 0] ⟨areaIndex (1,5,9),true,(48637/250000)⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(140551/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(71317/100000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(529289/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(529289/1000000)⟩, ⟨areaIndex (2,3,5),false,(71317/100000)⟩, ⟨areaIndex (0,2,5),true,(140551/500000)⟩,
   ⟨areaIndex (1,5,9),true,(48637/250000)⟩, ⟨areaIndex (3,5,9),false,(593307/1000000)⟩, ⟨areaIndex (3,4,5),true,(28683/100000)⟩,
   ⟨areaIndex (2,4,5),true,(174547/500000)⟩, ⟨areaIndex (2,3,4),true,(16971/50000)⟩, ⟨areaIndex (1,3,4),true,(355689/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(972/3125)⟩, ⟨areaIndex (0,4,5),true,(140551/500000)⟩, ⟨areaIndex (0,3,4),true,(4649/12500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(33029/50000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(325453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[366, 381, 21, 416, 34, 16, 27],⟨areaIndex (1,7,8),true,(150067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[367, 382, 22, 417, 423, 10, 26],⟨areaIndex (2,3,8),true,(56963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[368, 383, 23, 418, 40, 17, 26],⟨areaIndex (2,7,8),true,(33343/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 392, 18, 25, 35, 375],⟨areaIndex (0,2,7),false,(727079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 393, 19, 26, 47, 23, 420],⟨areaIndex (0,7,8),true,(61537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 390, 399, 3, 434, 433, 431],⟨areaIndex (0,1,8),true,(12573/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 391, 400, 4, 428, 10],⟨areaIndex (0,2,8),true,(8891/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 392, 401, 5, 10],⟨areaIndex (2,3,8),false,(52717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 393, 402, 6, 8, 10],⟨areaIndex (3,4,8),false,(32341/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[44, 387, 6, 403, 380, 5],⟨areaIndex (0,2,8),false,(160847/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(160847/250000)⟩, ⟨areaIndex (3,4,8),false,(32341/62500)⟩, ⟨areaIndex (2,3,8),false,(52717/100000)⟩,
   ⟨areaIndex (0,2,8),true,(8891/62500)⟩, ⟨areaIndex (0,1,8),true,(12573/125000)⟩, ⟨areaIndex (0,7,8),true,(61537/500000)⟩,
   ⟨areaIndex (0,2,7),false,(727079/1000000)⟩, ⟨areaIndex (2,7,8),true,(33343/200000)⟩, ⟨areaIndex (2,3,8),true,(56963/200000)⟩,
   ⟨areaIndex (1,7,8),true,(150067/1000000)⟩, ⟨areaIndex (2,3,4),false,(325453/500000)⟩, ⟨areaIndex (2,4,5),false,(33029/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[45, 388, 7, 404, 14, 21],⟨areaIndex (0,5,8),true,(95147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 397, 400, 433, 432, 15],⟨areaIndex (0,2,7),true,(258247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 32, 398, 401, 22, 417],⟨areaIndex (1,3,7),true,(3597/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 399, 402, 22, 38],⟨areaIndex (2,3,7),true,(71173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 400, 403, 17, 15],⟨areaIndex (2,5,7),false,(578621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 395, 399, 404, 443, 442, 9],⟨areaIndex (0,1,7),true,(14393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[366, 395, 399, 405, 16, 414],⟨areaIndex (2,3,7),false,(8423/20000)⟩⟩, .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 7] ⟨areaIndex (0,2,3),false,(808361/1000000)⟩,
   .regular ⟨.polynomial 42,[37, 7, 403],⟨areaIndex (0,3,5),true,(425241/1000000)⟩⟩, .regular ⟨.polynomial 0,[435, 8, 400],⟨areaIndex (0,4,5),true,(281147/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 15, 398],⟨areaIndex (0,5,7),true,(311221/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 410],⟨areaIndex (1,3,4),true,(71151/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(71151/200000)⟩, ⟨areaIndex (0,5,7),true,(311221/1000000)⟩, ⟨areaIndex (0,4,5),true,(281147/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(425241/1000000)⟩, ⟨areaIndex (0,2,3),false,(808361/1000000)⟩, ⟨areaIndex (2,3,7),false,(8423/20000)⟩,
   ⟨areaIndex (0,1,7),true,(14393/125000)⟩, ⟨areaIndex (2,5,7),false,(578621/1000000)⟩, ⟨areaIndex (2,3,7),true,(71173/500000)⟩,
   ⟨areaIndex (1,3,7),true,(3597/25000)⟩, ⟨areaIndex (0,2,7),true,(258247/1000000)⟩, ⟨areaIndex (0,5,8),true,(95147/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[423, 21, 400],⟨areaIndex (1,5,7),true,(336067/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 38, 412],⟨areaIndex (2,3,4),true,(169747/500000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 418, 409],⟨areaIndex (2,3,5),true,(94163/200000)⟩⟩, .regular ⟨.polynomial 27,[419, 22, 403],⟨areaIndex (2,5,7),true,(70543/200000)⟩⟩,
   .regular ⟨.polynomial 43,[448, 413, 39, 424, 26],⟨areaIndex (0,3,9),true,(15173/100000)⟩⟩, .regular ⟨.polynomial 3,[5, 413, 432, 416, 29],⟨areaIndex (1,3,7),true,(35973/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 414, 3, 417, 30],⟨areaIndex (2,3,7),true,(142377/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 416, 427, 36, 29],⟨areaIndex (3,5,9),true,(60697/250000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 408, 9, 424, 15],⟨areaIndex (0,5,8),true,(47601/500000)⟩⟩, .regular ⟨.polynomial 36,[46, 417, 5, 420, 14],⟨areaIndex (4,5,7),true,(50443/500000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 426, 420, 36, 448, 7, 33],⟨areaIndex (0,3,8),true,(237369/1000000)⟩⟩, .regular ⟨.polynomial 29,[454, 419, 13, 4, 37, 422, 34],⟨areaIndex (0,3,7),true,(9249/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(9249/62500)⟩, ⟨areaIndex (0,3,8),true,(237369/1000000)⟩, ⟨areaIndex (4,5,7),true,(50443/500000)⟩,
   ⟨areaIndex (0,5,8),true,(47601/500000)⟩, ⟨areaIndex (3,5,9),true,(60697/250000)⟩, ⟨areaIndex (2,3,7),true,(142377/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(35973/250000)⟩, ⟨areaIndex (0,3,9),true,(15173/100000)⟩, ⟨areaIndex (2,5,7),true,(70543/200000)⟩,
   ⟨areaIndex (2,3,5),true,(94163/200000)⟩, ⟨areaIndex (2,3,4),true,(169747/500000)⟩, ⟨areaIndex (1,5,7),true,(336067/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[456, 2, 15, 49, 38, 423, 37],⟨areaIndex (0,4,7),true,(65647/500000)⟩⟩, .regular ⟨.polynomial 31,[440, 414, 40, 424, 439, 3, 41],⟨areaIndex (1,4,7),true,(11891/100000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 415, 429, 425, 434, 4, 42],⟨areaIndex (2,4,7),true,(10419/100000)⟩⟩, .regular ⟨.polynomial 33,[459, 418, 12, 453, 41, 425, 405],⟨areaIndex (2,4,8),true,(163161/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 427],⟨areaIndex (0,3,4),true,(186139/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 8, 424],⟨areaIndex (0,3,5),true,(425571/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[456, 9, 421],⟨areaIndex (0,4,5),true,(140601/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 36, 419],⟨areaIndex (0,5,7),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 6, 431],⟨areaIndex (1,3,4),true,(177901/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 6, 432],⟨areaIndex (2,3,4),true,(339567/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 438, 425],⟨areaIndex (2,4,5),true,(349161/1000000)⟩⟩, .regular ⟨.polynomial 37,[434, 431, 13],⟨areaIndex (3,4,5),true,(143443/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(143443/500000)⟩, ⟨areaIndex (2,4,5),true,(349161/1000000)⟩, ⟨areaIndex (2,3,4),true,(339567/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(177901/500000)⟩, ⟨areaIndex (0,5,7),true,(77819/250000)⟩, ⟨areaIndex (0,4,5),true,(140601/500000)⟩,
   ⟨areaIndex (0,3,5),true,(425571/1000000)⟩, ⟨areaIndex (0,3,4),true,(186139/500000)⟩, ⟨areaIndex (2,4,8),true,(163161/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(10419/100000)⟩, ⟨areaIndex (1,4,7),true,(11891/100000)⟩, ⟨areaIndex (0,4,7),true,(65647/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[1],⟨areaIndex (2,4,9),false,(650839/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (3,5,9),false,(593251/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [8, 0] ⟨areaIndex (0,5,9),true,(22347/125000)⟩, .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [454, 1] ⟨areaIndex (1,5,9),true,(194573/1000000)⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (0,2,5),true,(140601/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,5),false,(356557/500000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(105837/200000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,5),false,(660433/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (2,3,4),false,(650839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[421, 436, 24, 471, 39, 19, 32],⟨areaIndex (1,7,8),true,(150081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[422, 437, 25, 472, 478, 12, 31],⟨areaIndex (2,3,8),true,(35609/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[423, 438, 26, 473, 45, 20, 31],⟨areaIndex (2,7,8),true,(41691/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(41691/250000)⟩, ⟨areaIndex (2,3,8),true,(35609/125000)⟩, ⟨areaIndex (1,7,8),true,(150081/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(650839/1000000)⟩, ⟨areaIndex (2,4,5),false,(660433/1000000)⟩, ⟨areaIndex (3,4,5),false,(105837/200000)⟩,
   ⟨areaIndex (2,3,5),false,(356557/500000)⟩, ⟨areaIndex (0,2,5),true,(140601/500000)⟩, ⟨areaIndex (1,5,9),true,(194573/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(22347/125000)⟩, ⟨areaIndex (3,5,9),false,(593251/1000000)⟩, ⟨areaIndex (2,4,9),false,(650839/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[424, 439, 27, 474, 31, 445, 28],⟨areaIndex (3,8,9),true,(186133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[4, 448, 22, 30, 41, 431],⟨areaIndex (0,2,7),false,(727029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 449, 23, 31, 53, 27, 476],⟨areaIndex (0,7,8),true,(123149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[9, 446, 455, 4, 483, 10],⟨areaIndex (0,2,8),true,(14233/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 447, 456, 5, 10],⟨areaIndex (2,3,8),false,(263557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 448, 457, 6, 8, 10],⟨areaIndex (3,4,8),false,(517363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[49, 442, 6, 458, 435, 4],⟨areaIndex (0,2,8),false,(643343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[50, 443, 7, 459, 14, 23],⟨areaIndex (0,5,8),true,(95227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 34, 452, 455, 488, 487, 15],⟨areaIndex (0,2,7),true,(25827/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[14, 35, 453, 456, 435, 433],⟨areaIndex (0,5,7),false,(135187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[15, 36, 454, 457, 41, 483, 19],⟨areaIndex (0,7,9),true,(45989/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[16, 37, 455, 458, 26, 474],⟨areaIndex (1,3,7),true,(17991/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(17991/125000)⟩, ⟨areaIndex (0,7,9),true,(45989/250000)⟩, ⟨areaIndex (0,5,7),false,(135187/200000)⟩,
   ⟨areaIndex (0,2,7),true,(25827/100000)⟩, ⟨areaIndex (0,5,8),true,(95227/1000000)⟩, ⟨areaIndex (0,2,8),false,(643343/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(517363/1000000)⟩, ⟨areaIndex (2,3,8),false,(263557/500000)⟩, ⟨areaIndex (0,2,8),true,(14233/100000)⟩,
   ⟨areaIndex (0,7,8),true,(123149/1000000)⟩, ⟨areaIndex (0,2,7),false,(727029/1000000)⟩, ⟨areaIndex (3,8,9),true,(186133/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[17, 38, 456, 459, 428, 426],⟨areaIndex (1,5,7),false,(380807/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[18, 39, 457, 460, 27, 46],⟨areaIndex (2,3,7),true,(71209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[19, 40, 458, 461, 17, 27],⟨areaIndex (2,4,7),false,(180359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[20, 41, 459, 462, 21, 19],⟨areaIndex (2,5,7),false,(144633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[21, 42, 460, 463, 21],⟨areaIndex (4,5,7),false,(68637/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[11, 455, 459, 464, 503, 502, 69],⟨areaIndex (0,1,7),true,(57573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[426, 455, 459, 465, 21, 474],⟨areaIndex (2,3,7),false,(84221/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,9, true⟩,[427, 456, 460, 466, 430, 30],⟨areaIndex (2,7,9),false,(10357/20000)⟩⟩,
   .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [15, 13] ⟨areaIndex (0,2,3),false,(161649/200000)⟩, .regular ⟨.polynomial 42,[46, 13, 464],⟨areaIndex (0,3,5),true,(106399/250000)⟩⟩,
   .regular ⟨.polynomial 0,[496, 14, 461],⟨areaIndex (0,4,5),true,(281227/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 20, 459],⟨areaIndex (0,5,7),true,(19461/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(19461/62500)⟩, ⟨areaIndex (0,4,5),true,(281227/1000000)⟩, ⟨areaIndex (0,3,5),true,(106399/250000)⟩,
   ⟨areaIndex (0,2,3),false,(161649/200000)⟩, ⟨areaIndex (2,7,9),false,(10357/20000)⟩, ⟨areaIndex (2,3,7),false,(84221/200000)⟩,
   ⟨areaIndex (0,1,7),true,(57573/500000)⟩, ⟨areaIndex (4,5,7),false,(68637/200000)⟩, ⟨areaIndex (2,5,7),false,(144633/250000)⟩,
   ⟨areaIndex (2,4,7),false,(180359/500000)⟩, ⟨areaIndex (2,3,7),true,(71209/500000)⟩, ⟨areaIndex (1,5,7),false,(380807/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[12, 46, 471],⟨areaIndex (1,3,4),true,(177919/500000)⟩⟩, .regular ⟨.polynomial 24,[484, 27, 461],⟨areaIndex (1,5,7),true,(336081/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 47, 473],⟨areaIndex (2,3,4),true,(42451/125000)⟩⟩, .regular ⟨.polynomial 26,[28, 479, 470],⟨areaIndex (2,3,5),true,(58859/125000)⟩⟩,
   .regular ⟨.polynomial 27,[480, 28, 464],⟨areaIndex (2,5,7),true,(88191/250000)⟩⟩, .regular ⟨.polynomial 27,[13, 481, 465],⟨areaIndex (2,7,8),false,(98133/250000)⟩⟩,
   .regular ⟨.polynomial 43,[510, 475, 49, 486, 33],⟨areaIndex (0,3,9),true,(151797/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 475, 494, 478, 36],⟨areaIndex (1,3,7),true,(71967/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 476, 4, 479, 37],⟨areaIndex (2,3,7),true,(28487/200000)⟩⟩, .regular ⟨.polynomial 44,[5, 478, 489, 45, 36],⟨areaIndex (3,5,9),true,(121423/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 479, 507, 46, 461],⟨areaIndex (4,5,9),true,(21219/100000)⟩⟩, .regular ⟨.polynomial 39,[42, 471, 11, 487, 19],⟨areaIndex (0,5,8),true,(95257/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(95257/1000000)⟩, ⟨areaIndex (4,5,9),true,(21219/100000)⟩, ⟨areaIndex (3,5,9),true,(121423/500000)⟩,
   ⟨areaIndex (2,3,7),true,(28487/200000)⟩, ⟨areaIndex (1,3,7),true,(71967/500000)⟩, ⟨areaIndex (0,3,9),true,(151797/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(98133/250000)⟩, ⟨areaIndex (2,5,7),true,(88191/250000)⟩, ⟨areaIndex (2,3,5),true,(58859/125000)⟩,
   ⟨areaIndex (2,3,4),true,(42451/125000)⟩, ⟨areaIndex (1,5,7),true,(336081/1000000)⟩, ⟨areaIndex (1,3,4),true,(177919/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 36,[57, 480, 7, 483, 17],⟨areaIndex (4,5,7),true,(100917/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 45, 49, 502, 50, 499, 43],⟨areaIndex (1,4,9),true,(175611/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 490, 484, 45, 512, 10, 42],⟨areaIndex (0,3,8),true,(237523/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 490, 38, 46, 8, 491, 45],⟨areaIndex (0,8,9),true,(12417/100000)⟩⟩,
   .regular ⟨.polynomial 50,[525, 483, 514, 503, 92, 52, 466],⟨areaIndex (1,4,8),true,(23893/250000)⟩⟩, .regular ⟨.polynomial 29,[520, 485, 18, 8, 48, 488, 45],⟨areaIndex (0,3,7),true,(148073/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[522, 5, 20, 63, 49, 489, 48],⟨areaIndex (0,4,7),true,(26281/200000)⟩⟩, .regular ⟨.polynomial 31,[506, 480, 51, 490, 505, 6, 53],⟨areaIndex (1,4,7),true,(11893/100000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 481, 495, 491, 500, 7, 54],⟨areaIndex (2,4,7),true,(52107/500000)⟩⟩, .regular ⟨.polynomial 33,[525, 484, 17, 519, 52, 491, 471],⟨areaIndex (2,4,8),true,(163199/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[491, 17, 500, 490, 502, 9, 49],⟨areaIndex (5,7,9),true,(178931/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 4, 494],⟨areaIndex (0,3,4),true,(186239/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(186239/500000)⟩, ⟨areaIndex (5,7,9),true,(178931/1000000)⟩, ⟨areaIndex (2,4,8),true,(163199/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(52107/500000)⟩, ⟨areaIndex (1,4,7),true,(11893/100000)⟩, ⟨areaIndex (0,4,7),true,(26281/200000)⟩,
   ⟨areaIndex (0,3,7),true,(148073/1000000)⟩, ⟨areaIndex (1,4,8),true,(23893/250000)⟩, ⟨areaIndex (0,8,9),true,(12417/100000)⟩,
   ⟨areaIndex (0,3,8),true,(237523/1000000)⟩, ⟨areaIndex (1,4,9),true,(175611/1000000)⟩, ⟨areaIndex (4,5,7),true,(100917/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 12,[9, 12, 491],⟨areaIndex (0,3,5),true,(21289/50000)⟩⟩, .regular ⟨.polynomial 40,[523, 13, 488],⟨areaIndex (0,4,5),true,(281257/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 47, 486],⟨areaIndex (0,5,7),true,(155703/500000)⟩⟩, .regular ⟨.polynomial 34,[19, 7, 498],⟨areaIndex (1,3,4),true,(44483/125000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 511, 491],⟨areaIndex (1,4,5),true,(70393/250000)⟩⟩, .regular ⟨.polynomial 13,[20, 8, 500],⟨areaIndex (2,3,4),true,(339649/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 506, 493],⟨areaIndex (2,4,5),true,(349199/1000000)⟩⟩, .regular ⟨.polynomial 37,[502, 499, 18],⟨areaIndex (3,4,5),true,(286917/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8],⟨areaIndex (0,1,3),false,(313761/500000)⟩⟩, .regular ⟨.polynomial 45,[2],⟨areaIndex (2,4,9),false,(650801/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[23],⟨areaIndex (2,5,9),false,(78781/100000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (3,5,9),false,(29661/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(29661/50000)⟩, ⟨areaIndex (2,5,9),false,(78781/100000)⟩, ⟨areaIndex (2,4,9),false,(650801/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(313761/500000)⟩, ⟨areaIndex (3,4,5),true,(286917/1000000)⟩, ⟨areaIndex (2,4,5),true,(349199/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(339649/1000000)⟩, ⟨areaIndex (1,4,5),true,(70393/250000)⟩, ⟨areaIndex (1,3,4),true,(44483/125000)⟩,
   ⟨areaIndex (0,5,7),true,(155703/500000)⟩, ⟨areaIndex (0,4,5),true,(281257/1000000)⟩, ⟨areaIndex (0,3,5),true,(21289/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 46 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [11, 0] ⟨areaIndex (0,5,9),true,(178877/1000000)⟩, .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [524, 1] ⟨areaIndex (1,5,9),true,(194587/1000000)⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (0,2,5),true,(281257/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (2,3,5),false,(713083/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36],⟨areaIndex (3,4,5),false,(66141/125000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (2,4,5),false,(660351/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(650801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[494, 514, 24, 25, 10, 501],⟨areaIndex (0,1,7),false,(282117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[492, 507, 32, 542, 554, 16, 531],⟨areaIndex (1,3,8),true,(116123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[493, 508, 33, 543, 51, 25, 43],⟨areaIndex (1,7,8),true,(18761/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[494, 509, 34, 544, 551, 32, 8],⟨areaIndex (1,8,9),true,(121941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[495, 510, 35, 545, 551, 17, 43],⟨areaIndex (2,3,8),true,(35613/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35613/125000)⟩, ⟨areaIndex (1,8,9),true,(121941/1000000)⟩, ⟨areaIndex (1,7,8),true,(18761/125000)⟩,
   ⟨areaIndex (1,3,8),true,(116123/500000)⟩, ⟨areaIndex (0,1,7),false,(282117/500000)⟩, ⟨areaIndex (2,3,4),false,(650801/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(660351/1000000)⟩, ⟨areaIndex (3,4,5),false,(66141/125000)⟩, ⟨areaIndex (2,3,5),false,(713083/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(281257/1000000)⟩, ⟨areaIndex (1,5,9),true,(194587/1000000)⟩, ⟨areaIndex (0,5,9),true,(178877/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[496, 511, 36, 546, 63, 27, 43],⟨areaIndex (2,7,8),true,(20849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[497, 512, 37, 547, 42, 518, 39],⟨areaIndex (3,8,9),true,(931/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[498, 513, 38, 548, 63, 511, 27],⟨areaIndex (7,8,9),true,(120493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[65, 511, 72, 39, 508, 7],⟨areaIndex (0,1,8),false,(47839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[9, 523, 31, 43, 55, 506],⟨areaIndex (0,2,7),false,(727001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 524, 32, 44, 73, 38, 551],⟨areaIndex (0,7,8),true,(15399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[11, 525, 33, 45, 499, 498],⟨areaIndex (1,2,7),false,(81487/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, false⟩,[12, 526, 34, 46, 51, 14],⟨areaIndex (3,5,7),false,(301497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 523, 532, 8, 567, 566, 564],⟨areaIndex (0,1,8),true,(20117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[17, 524, 533, 9, 561, 18],⟨areaIndex (0,2,8),true,(142371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[18, 525, 534, 10, 562, 508],⟨areaIndex (0,3,8),false,(124113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[19, 526, 535, 11, 553, 499],⟨areaIndex (1,3,8),false,(719767/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(719767/1000000)⟩, ⟨areaIndex (0,3,8),false,(124113/200000)⟩, ⟨areaIndex (0,2,8),true,(142371/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(20117/200000)⟩, ⟨areaIndex (3,5,7),false,(301497/1000000)⟩, ⟨areaIndex (1,2,7),false,(81487/125000)⟩,
   ⟨areaIndex (0,7,8),true,(15399/125000)⟩, ⟨areaIndex (0,2,7),false,(727001/1000000)⟩, ⟨areaIndex (0,1,8),false,(47839/100000)⟩,
   ⟨areaIndex (7,8,9),true,(120493/1000000)⟩, ⟨areaIndex (3,8,9),true,(931/5000)⟩, ⟨areaIndex (2,7,8),true,(20849/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 527, 536, 12, 20],⟨areaIndex (2,3,8),false,(527083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[21, 528, 537, 13, 18, 20],⟨areaIndex (3,4,8),false,(517311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[22, 529, 538, 14, 22],⟨areaIndex (3,5,8),false,(335179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[23, 530, 539, 15, 498, 27],⟨areaIndex (3,8,9),false,(100591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[24, 531, 540, 16, 22, 23],⟨areaIndex (4,5,8),false,(189701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[25, 532, 541, 17, 74, 536, 72],⟨areaIndex (4,7,8),false,(14727/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[26, 533, 542, 18, 32, 535, 481],⟨areaIndex (4,8,9),false,(101939/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[75, 527, 18, 543, 520, 14],⟨areaIndex (0,2,8),false,(321659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[76, 528, 19, 544, 571, 516, 49],⟨areaIndex (0,4,8),false,(41281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[77, 529, 20, 545, 30, 42],⟨areaIndex (0,5,8),true,(95271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[78, 530, 21, 546, 85, 84],⟨areaIndex (0,7,8),false,(417103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[79, 531, 22, 547, 572, 517, 463],⟨areaIndex (0,8,9),false,(43621/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(43621/62500)⟩, ⟨areaIndex (0,7,8),false,(417103/1000000)⟩, ⟨areaIndex (0,5,8),true,(95271/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(41281/125000)⟩, ⟨areaIndex (0,2,8),false,(321659/500000)⟩, ⟨areaIndex (4,8,9),false,(101939/200000)⟩,
   ⟨areaIndex (4,7,8),false,(14727/50000)⟩, ⟨areaIndex (4,5,8),false,(189701/500000)⟩, ⟨areaIndex (3,8,9),false,(100591/200000)⟩,
   ⟨areaIndex (3,5,8),false,(335179/1000000)⟩, ⟨areaIndex (3,4,8),false,(517311/1000000)⟩, ⟨areaIndex (2,3,8),false,(527083/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[80, 532, 23, 548, 515, 17],⟨areaIndex (1,2,8),false,(631227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[81, 533, 24, 549, 566, 511, 53],⟨areaIndex (1,4,8),false,(85437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[82, 534, 25, 550, 565, 85],⟨areaIndex (1,7,8),false,(501803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[83, 535, 26, 551, 564, 511, 465],⟨areaIndex (1,8,9),false,(29709/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[84, 536, 27, 552, 34, 55],⟨areaIndex (2,4,8),false,(215647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[85, 537, 28, 553, 85],⟨areaIndex (2,5,8),false,(15937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[86, 538, 29, 554, 43, 82],⟨areaIndex (2,8,9),false,(154443/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[38, 66, 547, 550, 583, 582, 40],⟨areaIndex (0,2,7),true,(258283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[39, 67, 548, 551, 531, 54],⟨areaIndex (0,4,7),false,(14389/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[40, 68, 549, 552, 531, 529],⟨areaIndex (0,5,7),false,(675913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[41, 69, 550, 553, 75, 579, 45],⟨areaIndex (0,7,9),true,(184021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[42, 70, 551, 554, 55, 570],⟨areaIndex (1,3,7),true,(71977/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(71977/500000)⟩, ⟨areaIndex (0,7,9),true,(184021/1000000)⟩, ⟨areaIndex (0,5,7),false,(675913/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(14389/31250)⟩, ⟨areaIndex (0,2,7),true,(258283/1000000)⟩, ⟨areaIndex (2,8,9),false,(154443/250000)⟩,
   ⟨areaIndex (2,5,8),false,(15937/50000)⟩, ⟨areaIndex (2,4,8),false,(215647/500000)⟩, ⟨areaIndex (1,8,9),false,(29709/40000)⟩,
   ⟨areaIndex (1,7,8),false,(501803/1000000)⟩, ⟨areaIndex (1,4,8),false,(85437/200000)⟩, ⟨areaIndex (1,2,8),false,(631227/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[43, 71, 552, 555, 525, 55],⟨areaIndex (1,4,7),false,(473451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[44, 72, 553, 556, 525, 523],⟨areaIndex (1,5,7),false,(761589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[45, 73, 554, 557, 572, 72, 48],⟨areaIndex (1,7,9),true,(62687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[46, 74, 555, 558, 57, 83],⟨areaIndex (2,3,7),true,(142457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[47, 75, 556, 559, 45, 57],⟨areaIndex (2,4,7),false,(72131/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[48, 76, 557, 560, 49, 47],⟨areaIndex (2,5,7),false,(578483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[49, 77, 558, 561, 49],⟨areaIndex (4,5,7),false,(42891/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,9, true⟩,[50, 78, 559, 562, 523, 80],⟨areaIndex (4,7,9),false,(328829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[51, 79, 560, 563, 56, 507],⟨areaIndex (5,7,9),false,(493971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[31, 555, 559, 564, 603, 602, 36],⟨areaIndex (0,1,7),true,(28787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[32, 556, 560, 565, 31, 29],⟨areaIndex (5,7,8),false,(60649/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[33, 557, 561, 566, 31, 28],⟨areaIndex (7,8,9),false,(416853/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(416853/1000000)⟩, ⟨areaIndex (5,7,8),false,(60649/200000)⟩, ⟨areaIndex (0,1,7),true,(28787/250000)⟩,
   ⟨areaIndex (5,7,9),false,(493971/1000000)⟩, ⟨areaIndex (4,7,9),false,(328829/1000000)⟩, ⟨areaIndex (4,5,7),false,(42891/125000)⟩,
   ⟨areaIndex (2,5,7),false,(578483/1000000)⟩, ⟨areaIndex (2,4,7),false,(72131/200000)⟩, ⟨areaIndex (2,3,7),true,(142457/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(62687/500000)⟩, ⟨areaIndex (1,5,7),false,(761589/1000000)⟩, ⟨areaIndex (1,4,7),false,(473451/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,3, true⟩,[528, 557, 561, 567, 547, 89],⟨areaIndex (0,3,7),false,(502237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[529, 558, 562, 568, 54, 577],⟨areaIndex (2,3,7),false,(10527/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,9, true⟩,[530, 559, 563, 569, 533, 64],⟨areaIndex (2,7,9),false,(20713/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,8, false⟩,[531, 560, 564, 570, 37, 49],⟨areaIndex (3,7,8),false,(63243/200000)⟩⟩,
   .support 22 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [39, 32] ⟨areaIndex (0,2,3),false,(40409/50000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(40409/50000)⟩, ⟨areaIndex (3,7,8),false,(63243/200000)⟩, ⟨areaIndex (2,7,9),false,(20713/40000)⟩,
   ⟨areaIndex (2,3,7),false,(10527/25000)⟩, ⟨areaIndex (0,3,7),false,(502237/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28552069659/62500000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(313761/500000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(40176471921/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(28787/250000)⟩,
   ⟨areaIndex (0,1,7),false,(282117/500000)⟩, ⟨areaIndex (0,1,8),true,(20117/200000)⟩, ⟨areaIndex (0,1,8),false,(47839/100000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(58342332817/100000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(40409/50000)⟩, ⟨areaIndex (0,2,4),true,(10612940151/31250000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(281257/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(258283/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(727001/1000000)⟩, ⟨areaIndex (0,2,8),true,(142371/1000000)⟩, ⟨areaIndex (0,2,8),false,(321659/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(71237079/125000000)⟩, ⟨areaIndex (0,3,4),true,(186239/500000)⟩,
   ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,3,5),true,(21289/50000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(148073/1000000)⟩, ⟨areaIndex (0,3,7),false,(502237/1000000)⟩, ⟨areaIndex (0,3,8),true,(237523/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(124113/200000)⟩, ⟨areaIndex (0,3,9),true,(151797/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(281257/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,4,7),true,(26281/200000)⟩,
   ⟨areaIndex (0,4,7),false,(14389/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(41281/125000)⟩,
   ⟨areaIndex (0,4,9),true,(38507396853/125000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(155703/500000)⟩,
   ⟨areaIndex (0,5,7),false,(675913/1000000)⟩, ⟨areaIndex (0,5,8),true,(95271/1000000)⟩, ⟨areaIndex (0,5,8),false,(412331/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(178877/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(15399/125000)⟩,
   ⟨areaIndex (0,7,8),false,(417103/1000000)⟩, ⟨areaIndex (0,7,9),true,(184021/1000000)⟩, ⟨areaIndex (0,7,9),false,(4499/6250)⟩,
   ⟨areaIndex (0,8,9),true,(12417/100000)⟩, ⟨areaIndex (0,8,9),false,(43621/62500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(81487/125000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(631227/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(104355741059/250000000000)⟩, ⟨areaIndex (1,3,4),true,(44483/125000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,3,5),true,(231587460079/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(71977/500000)⟩, ⟨areaIndex (1,3,7),false,(21017/40000)⟩, ⟨areaIndex (1,3,8),true,(116123/500000)⟩,
   ⟨areaIndex (1,3,8),false,(719767/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(70393/250000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,4,7),true,(11893/100000)⟩,
   ⟨areaIndex (1,4,7),false,(473451/1000000)⟩, ⟨areaIndex (1,4,8),true,(23893/250000)⟩, ⟨areaIndex (1,4,8),false,(85437/200000)⟩,
   ⟨areaIndex (1,4,9),true,(175611/1000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(336081/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(761589/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(45403/100000)⟩,
   ⟨areaIndex (1,5,9),true,(194587/1000000)⟩, ⟨areaIndex (1,5,9),false,(95116869861/100000000000)⟩, ⟨areaIndex (1,7,8),true,(18761/125000)⟩,
   ⟨areaIndex (1,7,8),false,(501803/1000000)⟩, ⟨areaIndex (1,7,9),true,(62687/500000)⟩, ⟨areaIndex (1,7,9),false,(698653/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(121941/1000000)⟩, ⟨areaIndex (1,8,9),false,(29709/40000)⟩, ⟨areaIndex (2,3,4),true,(339649/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(650801/1000000)⟩, ⟨areaIndex (2,3,5),true,(58859/125000)⟩, ⟨areaIndex (2,3,5),false,(713083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(142457/1000000)⟩, ⟨areaIndex (2,3,7),false,(10527/25000)⟩, ⟨areaIndex (2,3,8),true,(35613/125000)⟩,
   ⟨areaIndex (2,3,8),false,(527083/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(349199/1000000)⟩, ⟨areaIndex (2,4,5),false,(660351/1000000)⟩, ⟨areaIndex (2,4,7),true,(52107/500000)⟩,
   ⟨areaIndex (2,4,7),false,(72131/200000)⟩, ⟨areaIndex (2,4,8),true,(163199/1000000)⟩, ⟨areaIndex (2,4,8),false,(215647/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(650801/1000000)⟩, ⟨areaIndex (2,5,7),true,(88191/250000)⟩,
   ⟨areaIndex (2,5,7),false,(578483/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(15937/50000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(78781/100000)⟩, ⟨areaIndex (2,7,8),true,(20849/125000)⟩,
   ⟨areaIndex (2,7,8),false,(98133/250000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(20713/40000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(154443/250000)⟩, ⟨areaIndex (3,4,5),true,(286917/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(66141/125000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(78594784581/250000000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(517311/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(301497/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(335179/1000000)⟩, ⟨areaIndex (3,5,9),true,(121423/500000)⟩,
   ⟨areaIndex (3,5,9),false,(29661/50000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(63243/200000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(94647/250000)⟩, ⟨areaIndex (3,8,9),true,(931/5000)⟩,
   ⟨areaIndex (3,8,9),false,(100591/200000)⟩, ⟨areaIndex (4,5,7),true,(100917/1000000)⟩, ⟨areaIndex (4,5,7),false,(42891/125000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(189701/500000)⟩, ⟨areaIndex (4,5,9),true,(21219/100000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(14727/50000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(328829/1000000)⟩, ⟨areaIndex (4,8,9),true,(142311/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(101939/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(60649/200000)⟩,
   ⟨areaIndex (5,7,9),true,(178931/1000000)⟩, ⟨areaIndex (5,7,9),false,(493971/1000000)⟩, ⟨areaIndex (7,8,9),true,(120493/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(416853/1000000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmStage1
