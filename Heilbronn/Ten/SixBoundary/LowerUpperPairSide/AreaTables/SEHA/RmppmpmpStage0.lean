module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(32697/62500)), ((21139/200000),(11421/31250)), ((81743/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((81743/125000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11233/20000),(788577/1000000)), ((331989/1000000),(117717/200000)), ((40623/250000),(501843/1000000)), ((193791/500000),(39541/50000)), ((200553/250000),(1)), ((119863/1000000),(115589/250000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (2,5,7),false,(12988365731/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(117397901/125000000)⟩, ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(7943417037/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(116342082347/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(77124412869/250000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(33284153/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(21853953599/125000000000)⟩, ⟨areaIndex (1,2,4),true,(36059/125000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(404122511583/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(17307053963/125000000000)⟩, ⟨areaIndex (0,2,4),true,(81743/125000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(171409769887/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (12988365731/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (117397901/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (29803699663/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7943417037/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (116342082347/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (77124412869/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (33284153/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (21853953599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (36059/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (404122511583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17307053963/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (81743/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (171409769887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 0 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 4 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 1 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 1 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,4,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 0 1 3 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 3 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 1 3 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 7 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 2 3 4 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 9 0 2 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,5,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,5,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,5,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,2,3) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,5,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 4 0 7 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 9 2 4 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,4,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 9 0 1 4 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,3,5) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,4,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (4,5,9) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 3 7 1 2 4 5

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,3,5,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (2,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 3 1 5 7 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,3,8) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,3,5,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 5 9 0 2 4 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,2,3,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,3,4,7)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,3,4,7)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,3,7,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 33, 32],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 54, 59, 56, 17],⟨areaIndex (0,2,5),true,(68267/500000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 34, 0, 35, 4],⟨areaIndex (0,2,7),true,(110681/500000)⟩⟩, .regular ⟨.polynomial 3,[49, 35, 48, 36, 5],⟨areaIndex (1,2,7),true,(54869/500000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 37, 6],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 5,[42, 35, 40, 39, 8],⟨areaIndex (2,4,9),true,(1039/10000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 1, 47, 42, 13],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩, .regular ⟨.polynomial 7,[43, 27, 38, 0, 8],⟨areaIndex (3,5,8),true,(158181/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 28, 39, 30, 9],⟨areaIndex (4,5,8),true,(82941/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 68, 50, 64, 5, 63, 16],⟨areaIndex (0,4,7),true,(4277/31250)⟩⟩,
   .regular ⟨.polynomial 10,[42, 62, 30, 65, 41, 0, 20],⟨areaIndex (2,7,8),true,(64113/500000)⟩⟩, .regular ⟨.polynomial 11,[42, 62, 29, 66, 41, 63, 21],⟨areaIndex (2,8,9),true,(8013/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(8013/50000)⟩, ⟨areaIndex (2,7,8),true,(64113/500000)⟩, ⟨areaIndex (0,4,7),true,(4277/31250)⟩,
   ⟨areaIndex (4,5,8),true,(82941/500000)⟩, ⟨areaIndex (3,5,8),true,(158181/1000000)⟩, ⟨areaIndex (3,5,7),true,(5927/31250)⟩,
   ⟨areaIndex (2,4,9),true,(1039/10000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,2,7),true,(54869/500000)⟩,
   ⟨areaIndex (0,2,7),true,(110681/500000)⟩, ⟨areaIndex (0,2,5),true,(68267/500000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 61, 46, 68, 57, 64, 17],⟨areaIndex (0,2,8),true,(122087/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 54, 46, 73, 10, 56, 20],⟨areaIndex (0,4,7),true,(163663/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 55, 46, 57, 47, 56, 21],⟨areaIndex (4,5,7),true,(241119/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 56, 47, 58, 48, 57, 14],⟨areaIndex (1,2,3),true,(5131/15625)⟩⟩,
   .regular ⟨.polynomial 15,[66, 10, 35, 71, 64, 49, 18],⟨areaIndex (0,7,9),true,(1313/10000)⟩⟩, .regular ⟨.polynomial 16,[59, 50, 57, 54, 58, 51, 23],⟨areaIndex (3,5,7),true,(198413/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 49, 44, 16, 70, 54, 20],⟨areaIndex (0,3,8),true,(102221/1000000)⟩⟩, .regular ⟨.polynomial 18,[62, 51, 46, 64, 60, 53, 22],⟨areaIndex (1,4,7),true,(135471/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[81, 47, 75, 61, 79, 15, 26],⟨areaIndex (0,3,7),true,(22797/200000)⟩⟩, .regular ⟨.polynomial 20,[81, 12, 63, 73, 79, 47, 33],⟨areaIndex (1,4,8),true,(53071/500000)⟩⟩,
   .regular ⟨.polynomial 21,[77, 42, 55, 71, 8, 53, 35],⟨areaIndex (4,5,8),true,(20849/125000)⟩⟩, .regular ⟨.polynomial 22,[69, 42, 56, 61, 3, 53, 23],⟨areaIndex (1,2,7),true,(28361/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(28361/250000)⟩, ⟨areaIndex (4,5,8),true,(20849/125000)⟩, ⟨areaIndex (1,4,8),true,(53071/500000)⟩,
   ⟨areaIndex (0,3,7),true,(22797/200000)⟩, ⟨areaIndex (1,4,7),true,(135471/1000000)⟩, ⟨areaIndex (0,3,8),true,(102221/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(198413/1000000)⟩, ⟨areaIndex (0,7,9),true,(1313/10000)⟩, ⟨areaIndex (1,2,3),true,(5131/15625)⟩,
   ⟨areaIndex (4,5,7),true,(241119/1000000)⟩, ⟨areaIndex (0,4,7),true,(163663/1000000)⟩, ⟨areaIndex (0,2,8),true,(122087/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[61, 44, 52, 13, 58, 48, 27],⟨areaIndex (4,7,8),true,(18629/200000)⟩⟩, .regular ⟨.polynomial 24,[9, 44, 67, 54, 70, 48, 28],⟨areaIndex (1,7,9),true,(109843/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 9, 49],⟨areaIndex (0,3,9),true,(67657/200000)⟩⟩, .regular ⟨.polynomial 26,[79, 76, 4],⟨areaIndex (0,4,5),true,(44099/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 8, 61],⟨areaIndex (1,2,4),true,(68383/200000)⟩⟩, .regular ⟨.polynomial 28,[24, 18, 53],⟨areaIndex (2,3,8),true,(82979/250000)⟩⟩,
   .regular ⟨.polynomial 29,[63, 19, 5],⟨areaIndex (2,4,8),true,(314371/1000000)⟩⟩, .regular ⟨.polynomial 30,[62, 20, 51],⟨areaIndex (2,5,7),true,(157113/500000)⟩⟩,
   .regular ⟨.polynomial 31,[63, 20, 50],⟨areaIndex (2,5,9),true,(17313/50000)⟩⟩, .regular ⟨.polynomial 32,[15, 56, 52],⟨areaIndex (3,5,9),true,(384413/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 55, 53],⟨areaIndex (4,5,9),true,(427119/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(572881/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(572881/1000000)⟩, ⟨areaIndex (4,5,9),true,(427119/1000000)⟩, ⟨areaIndex (3,5,9),true,(384413/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17313/50000)⟩, ⟨areaIndex (2,5,7),true,(157113/500000)⟩, ⟨areaIndex (2,4,8),true,(314371/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(82979/250000)⟩, ⟨areaIndex (1,2,4),true,(68383/200000)⟩, ⟨areaIndex (0,4,5),true,(44099/125000)⟩,
   ⟨areaIndex (0,3,9),true,(67657/200000)⟩, ⟨areaIndex (1,7,9),true,(109843/1000000)⟩, ⟨areaIndex (4,7,8),true,(18629/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(32687/50000)⟩⟩, .regular ⟨.polynomial 35,[21],⟨areaIndex (1,2,5),true,(5131/15625)⟩⟩,
   .regular ⟨.polynomial 36,[10],⟨areaIndex (0,2,5),true,(44099/125000)⟩⟩, .regular ⟨.polynomial 37,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[55, 73, 26, 37, 13, 75, 65],⟨areaIndex (3,7,9),true,(951/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 0, 24, 20, 102, 25, 85],⟨areaIndex (1,2,7),true,(132263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[52, 19, 91, 94, 102, 85, 84],⟨areaIndex (1,3,8),true,(110077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[53, 20, 92, 95, 100, 23, 83],⟨areaIndex (1,7,8),true,(1881/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[54, 21, 93, 96, 23, 71, 26],⟨areaIndex (3,7,8),true,(22029/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[54, 65, 92, 94, 99, 73, 72],⟨areaIndex (3,4,8),true,(9909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[53, 41, 87, 4, 105, 101, 100],⟨areaIndex (0,4,7),true,(21279/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 42, 88, 5, 103, 34, 28],⟨areaIndex (0,7,8),true,(19731/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19731/200000)⟩, ⟨areaIndex (0,4,7),true,(21279/100000)⟩, ⟨areaIndex (3,4,8),true,(9909/100000)⟩,
   ⟨areaIndex (3,7,8),true,(22029/200000)⟩, ⟨areaIndex (1,7,8),true,(1881/15625)⟩, ⟨areaIndex (1,3,8),true,(110077/500000)⟩,
   ⟨areaIndex (1,2,7),true,(132263/1000000)⟩, ⟨areaIndex (3,7,9),true,(951/8000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(44099/125000)⟩, ⟨areaIndex (1,2,5),true,(5131/15625)⟩, ⟨areaIndex (4,5,9),false,(32687/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[55, 43, 89, 6, 26, 17, 2],⟨areaIndex (4,7,8),true,(129063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[53, 69, 5, 88, 92, 77, 76],⟨areaIndex (3,4,8),true,(25541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 42, 81, 20, 12, 92],⟨areaIndex (1,5,8),true,(119413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[53, 36, 19, 84, 112, 110, 109],⟨areaIndex (0,1,7),true,(30237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[54, 37, 20, 85, 87, 77, 18],⟨areaIndex (3,7,9),true,(123741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[55, 30, 84, 22, 114, 112, 111],⟨areaIndex (0,1,8),true,(101271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[55, 74, 43, 85, 15, 104],⟨areaIndex (0,5,8),true,(56547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[19, 73, 43, 86, 57, 49],⟨areaIndex (2,4,8),false,(115697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[20, 74, 44, 87, 92, 22],⟨areaIndex (3,5,8),true,(87533/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[20, 76, 78, 42, 28, 19, 101],⟨areaIndex (1,2,7),true,(32379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[21, 77, 79, 43, 21],⟨areaIndex (4,5,7),false,(23387/50000)⟩⟩, .regular ⟨.polynomial 38,[14, 79],⟨areaIndex (2,3,5),true,(141999/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(141999/200000)⟩, ⟨areaIndex (4,5,7),false,(23387/50000)⟩, ⟨areaIndex (1,2,7),true,(32379/200000)⟩,
   ⟨areaIndex (3,5,8),true,(87533/500000)⟩, ⟨areaIndex (2,4,8),false,(115697/200000)⟩, ⟨areaIndex (0,5,8),true,(56547/500000)⟩,
   ⟨areaIndex (0,1,8),true,(101271/1000000)⟩, ⟨areaIndex (3,7,9),true,(123741/1000000)⟩, ⟨areaIndex (0,1,7),true,(30237/250000)⟩,
   ⟨areaIndex (1,5,8),true,(119413/1000000)⟩, ⟨areaIndex (3,4,8),true,(25541/250000)⟩, ⟨areaIndex (4,7,8),true,(129063/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[11, 80],⟨areaIndex (2,4,5),true,(728913/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 44, 8],⟨areaIndex (0,3,9),true,(184513/500000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 45, 83],⟨areaIndex (0,4,9),true,(43709/100000)⟩⟩, .regular ⟨.polynomial 42,[8, 15, 83],⟨areaIndex (0,5,7),true,(304749/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 44, 97],⟨areaIndex (1,2,4),true,(195183/500000)⟩⟩, .regular ⟨.polynomial 44,[106, 39, 12],⟨areaIndex (1,3,9),true,(40823/125000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 22, 86],⟨areaIndex (1,5,7),true,(332797/1000000)⟩⟩, .regular ⟨.polynomial 46,[100, 56, 18],⟨areaIndex (2,4,8),true,(350289/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 15, 87],⟨areaIndex (3,5,9),true,(207577/500000)⟩⟩, .regular ⟨.polynomial 48,[24, 16, 86],⟨areaIndex (3,8,9),true,(163443/500000)⟩⟩,
   .regular ⟨.polynomial 49,[125, 101, 31, 2, 72],⟨areaIndex (0,2,8),true,(104583/500000)⟩⟩, .regular ⟨.polynomial 5,[108, 38, 106, 10, 31],⟨areaIndex (2,4,9),true,(119949/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(119949/1000000)⟩, ⟨areaIndex (0,2,8),true,(104583/500000)⟩, ⟨areaIndex (3,8,9),true,(163443/500000)⟩,
   ⟨areaIndex (3,5,9),true,(207577/500000)⟩, ⟨areaIndex (2,4,8),true,(350289/1000000)⟩, ⟨areaIndex (1,5,7),true,(332797/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40823/125000)⟩, ⟨areaIndex (1,2,4),true,(195183/500000)⟩, ⟨areaIndex (0,5,7),true,(304749/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(43709/100000)⟩, ⟨areaIndex (0,3,9),true,(184513/500000)⟩, ⟨areaIndex (2,4,5),true,(728913/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[11, 97, 0, 100, 35],⟨areaIndex (2,3,4),true,(120757/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 93, 9, 104, 74],⟨areaIndex (0,5,8),true,(14713/125000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 17, 116, 105, 34],⟨areaIndex (1,5,8),true,(62763/500000)⟩⟩, .regular ⟨.polynomial 53,[37, 6, 117, 42, 35],⟨areaIndex (1,5,9),true,(4771/12500)⟩⟩,
   .regular ⟨.polynomial 54,[15, 94, 107, 41, 40],⟨areaIndex (4,5,8),true,(187667/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 129, 97, 132, 108, 30, 87],⟨areaIndex (2,7,8),true,(141549/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[109, 15, 96, 133, 45, 130, 88],⟨areaIndex (2,8,9),true,(172273/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 120, 47, 122, 112, 121, 86],⟨areaIndex (4,5,7),true,(50849/200000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 121, 48, 123, 113, 122, 21],⟨areaIndex (1,2,3),true,(377231/1000000)⟩⟩, .regular ⟨.polynomial 55,[141, 114, 122, 136, 29, 8, 87],⟨areaIndex (0,3,7),true,(23547/200000)⟩⟩,
   .regular ⟨.polynomial 16,[124, 115, 15, 9, 123, 21, 88],⟨areaIndex (3,5,7),true,(21181/100000)⟩⟩, .regular ⟨.polynomial 17,[137, 114, 33, 44, 135, 23, 85],⟨areaIndex (0,3,8),true,(130389/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(130389/1000000)⟩, ⟨areaIndex (3,5,7),true,(21181/100000)⟩, ⟨areaIndex (0,3,7),true,(23547/200000)⟩,
   ⟨areaIndex (1,2,3),true,(377231/1000000)⟩, ⟨areaIndex (4,5,7),true,(50849/200000)⟩, ⟨areaIndex (2,8,9),true,(172273/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(141549/1000000)⟩, ⟨areaIndex (4,5,8),true,(187667/1000000)⟩, ⟨areaIndex (1,5,9),true,(4771/12500)⟩,
   ⟨areaIndex (1,5,8),true,(62763/500000)⟩, ⟨areaIndex (0,5,8),true,(14713/125000)⟩, ⟨areaIndex (2,3,4),true,(120757/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[0, 51, 14, 45, 22, 115, 44],⟨areaIndex (0,8,9),true,(214763/1000000)⟩⟩, .regular ⟨.polynomial 18,[128, 53, 112, 47, 126, 24, 45],⟨areaIndex (1,4,7),true,(83033/500000)⟩⟩,
   .regular ⟨.polynomial 57,[127, 117, 41, 48, 43, 54, 46],⟨areaIndex (1,7,8),true,(25137/200000)⟩⟩, .regular ⟨.polynomial 58,[44, 54, 17, 49, 21, 118, 47],⟨areaIndex (1,8,9),true,(58971/250000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 121, 55, 115, 123, 8, 48],⟨areaIndex (4,7,9),true,(104141/1000000)⟩⟩, .regular ⟨.polynomial 20,[149, 12, 131, 141, 147, 39, 101],⟨areaIndex (1,4,8),true,(111349/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 109, 123, 14, 4, 57, 53],⟨areaIndex (1,2,7),true,(49447/250000)⟩⟩, .regular ⟨.polynomial 60,[18, 110, 118, 58, 124, 22, 54],⟨areaIndex (2,3,7),true,(15687/125000)⟩⟩,
   .regular ⟨.polynomial 61,[147, 109, 144, 121, 21, 3, 36],⟨areaIndex (0,7,9),true,(157737/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 112, 135, 122, 55, 40, 53],⟨areaIndex (1,7,9),true,(145623/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[146, 20, 17],⟨areaIndex (0,4,5),true,(398371/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 10, 113],⟨areaIndex (0,5,9),true,(425467/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(425467/1000000)⟩, ⟨areaIndex (0,4,5),true,(398371/1000000)⟩, ⟨areaIndex (1,7,9),true,(145623/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(157737/1000000)⟩, ⟨areaIndex (2,3,7),true,(15687/125000)⟩, ⟨areaIndex (1,2,7),true,(49447/250000)⟩,
   ⟨areaIndex (1,4,8),true,(111349/1000000)⟩, ⟨areaIndex (4,7,9),true,(104141/1000000)⟩, ⟨areaIndex (1,8,9),true,(58971/250000)⟩,
   ⟨areaIndex (1,7,8),true,(25137/200000)⟩, ⟨areaIndex (1,4,7),true,(83033/500000)⟩, ⟨areaIndex (0,8,9),true,(214763/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[5, 137, 4],⟨areaIndex (1,2,3),true,(104071/250000)⟩⟩, .regular ⟨.polynomial 27,[6, 11, 130],⟨areaIndex (1,2,4),true,(228427/500000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 11, 118],⟨areaIndex (1,5,7),true,(344211/1000000)⟩⟩, .regular ⟨.polynomial 65,[24, 11, 117],⟨areaIndex (1,5,9),true,(45441/100000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 22, 51],⟨areaIndex (2,4,8),true,(90903/250000)⟩⟩, .regular ⟨.polynomial 30,[132, 23, 121],⟨areaIndex (2,5,7),true,(327549/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[133, 23, 120],⟨areaIndex (2,5,9),true,(358273/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 14, 122],⟨areaIndex (4,5,9),true,(225693/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(274307/500000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(641727/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (1,2,5),true,(104071/250000)⟩⟩, .regular ⟨.polynomial 36,[12],⟨areaIndex (0,2,5),true,(398371/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(398371/1000000)⟩, ⟨areaIndex (1,2,5),true,(104071/250000)⟩, ⟨areaIndex (4,5,9),false,(641727/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(274307/500000)⟩, ⟨areaIndex (4,5,9),true,(225693/500000)⟩, ⟨areaIndex (2,5,9),true,(358273/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(327549/1000000)⟩, ⟨areaIndex (2,4,8),true,(90903/250000)⟩, ⟨areaIndex (1,5,9),true,(45441/100000)⟩,
   ⟨areaIndex (1,5,7),true,(344211/1000000)⟩, ⟨areaIndex (1,2,4),true,(228427/500000)⟩, ⟨areaIndex (1,2,3),true,(104071/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[35],⟨areaIndex (2,4,5),false,(879243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[119, 32, 35, 161, 169, 152, 151],⟨areaIndex (1,3,8),true,(55071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[120, 33, 36, 162, 58, 24, 11],⟨areaIndex (1,7,8),true,(19319/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 34, 37, 163, 29, 138, 28],⟨areaIndex (3,7,8),true,(113223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[119, 20, 153, 21, 171, 167, 166],⟨areaIndex (0,4,7),true,(213493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[120, 21, 154, 22, 59, 42, 29],⟨areaIndex (0,7,8),true,(31007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[121, 22, 155, 23, 24, 13, 64],⟨areaIndex (4,7,8),true,(6943/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[6, 35, 13, 148, 176, 174, 173],⟨areaIndex (0,1,7),true,(12221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 36, 14, 149, 18, 9],⟨areaIndex (1,2,7),true,(8569/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 40, 148, 16, 178, 176, 175],⟨areaIndex (0,1,8),true,(101293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 3, 40, 151, 153, 143, 48],⟨areaIndex (3,7,9),true,(653/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 137, 40, 150, 11, 23],⟨areaIndex (0,5,8),true,(27931/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27931/200000)⟩, ⟨areaIndex (3,7,9),true,(653/5000)⟩, ⟨areaIndex (0,1,8),true,(101293/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8569/40000)⟩, ⟨areaIndex (0,1,7),true,(12221/100000)⟩, ⟨areaIndex (4,7,8),true,(6943/50000)⟩,
   ⟨areaIndex (0,7,8),true,(31007/250000)⟩, ⟨areaIndex (0,4,7),true,(213493/1000000)⟩, ⟨areaIndex (3,7,8),true,(113223/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(19319/125000)⟩, ⟨areaIndex (1,3,8),true,(55071/250000)⟩, ⟨areaIndex (2,4,5),false,(879243/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 138, 41, 151, 13, 20],⟨areaIndex (1,5,8),true,(73799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 139, 42, 152, 12, 49],⟨areaIndex (2,4,8),false,(112163/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 142],⟨areaIndex (2,3,5),true,(713073/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 143],⟨areaIndex (2,4,5),true,(73871/100000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 31, 5],⟨areaIndex (0,3,9),true,(50759/125000)⟩⟩, .regular ⟨.polynomial 41,[12, 32, 36],⟨areaIndex (0,4,9),true,(475371/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 41, 144],⟨areaIndex (0,5,9),true,(223709/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 168, 35],⟨areaIndex (1,2,3),true,(432721/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 42, 161],⟨areaIndex (1,2,4),true,(473291/1000000)⟩⟩, .regular ⟨.polynomial 44,[170, 35, 10],⟨areaIndex (1,3,9),true,(369223/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 19, 150],⟨areaIndex (1,5,7),true,(7903/20000)⟩⟩, .regular ⟨.polynomial 69,[10, 43, 149],⟨areaIndex (1,5,9),true,(238241/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(238241/500000)⟩, ⟨areaIndex (1,5,7),true,(7903/20000)⟩, ⟨areaIndex (1,3,9),true,(369223/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(473291/1000000)⟩, ⟨areaIndex (1,2,3),true,(432721/1000000)⟩, ⟨areaIndex (0,5,9),true,(223709/500000)⟩,
   ⟨areaIndex (0,4,9),true,(475371/1000000)⟩, ⟨areaIndex (0,3,9),true,(50759/125000)⟩, ⟨areaIndex (2,4,5),true,(73871/100000)⟩,
   ⟨areaIndex (2,3,5),true,(713073/1000000)⟩, ⟨areaIndex (2,4,8),false,(112163/200000)⟩, ⟨areaIndex (1,5,8),true,(73799/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[165, 54, 17],⟨areaIndex (2,4,8),true,(373409/1000000)⟩⟩, .regular ⟨.polynomial 47,[50, 14, 152],⟨areaIndex (3,5,9),true,(43541/100000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 15, 151],⟨areaIndex (3,8,9),true,(336823/1000000)⟩⟩, .regular ⟨.polynomial 49,[190, 166, 27, 2, 26],⟨areaIndex (0,2,8),true,(47671/200000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 33, 171, 12, 96],⟨areaIndex (2,4,9),true,(30861/250000)⟩⟩, .regular ⟨.polynomial 70,[196, 4, 189, 8, 152],⟨areaIndex (1,4,8),true,(30633/250000)⟩⟩,
   .regular ⟨.polynomial 71,[193, 88, 190, 65, 16],⟨areaIndex (0,3,4),true,(69577/500000)⟩⟩, .regular ⟨.polynomial 50,[15, 164, 2, 167, 33],⟨areaIndex (2,3,4),true,(7809/62500)⟩⟩,
   .regular ⟨.polynomial 72,[32, 158, 13, 171, 35],⟨areaIndex (0,5,8),true,(8961/62500)⟩⟩, .regular ⟨.polynomial 73,[34, 159, 9, 172, 36],⟨areaIndex (1,5,8),true,(151339/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 160, 173, 38, 37],⟨areaIndex (4,5,8),true,(100871/500000)⟩⟩, .regular ⟨.polynomial 11,[174, 17, 161, 198, 40, 195, 153],⟨areaIndex (2,8,9),true,(178301/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(178301/1000000)⟩, ⟨areaIndex (4,5,8),true,(100871/500000)⟩, ⟨areaIndex (1,5,8),true,(151339/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(8961/62500)⟩, ⟨areaIndex (2,3,4),true,(7809/62500)⟩, ⟨areaIndex (0,3,4),true,(69577/500000)⟩,
   ⟨areaIndex (1,4,8),true,(30633/250000)⟩, ⟨areaIndex (2,4,9),true,(30861/250000)⟩, ⟨areaIndex (0,2,8),true,(47671/200000)⟩,
   ⟨areaIndex (3,8,9),true,(336823/1000000)⟩, ⟨areaIndex (3,5,9),true,(43541/100000)⟩, ⟨areaIndex (2,4,8),true,(373409/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[20, 185, 42, 187, 177, 186, 151],⟨areaIndex (4,5,7),true,(258753/1000000)⟩⟩, .regular ⟨.polynomial 55,[205, 178, 186, 200, 29, 5, 151],⟨areaIndex (0,3,7),true,(11859/100000)⟩⟩,
   .regular ⟨.polynomial 74,[32, 9, 163, 201, 61, 179, 24],⟨areaIndex (0,7,9),true,(85679/500000)⟩⟩, .regular ⟨.polynomial 16,[189, 180, 16, 7, 188, 23, 153],⟨areaIndex (3,5,7),true,(224821/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 179, 98, 40, 200, 25, 39],⟨areaIndex (0,3,8),true,(136431/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 46, 14, 41, 24, 180, 109],⟨areaIndex (0,8,9),true,(243467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[193, 48, 177, 43, 191, 26, 110],⟨areaIndex (1,4,7),true,(5579/31250)⟩⟩, .regular ⟨.polynomial 58,[41, 48, 16, 44, 21, 182, 111],⟨areaIndex (1,8,9),true,(279463/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 185, 49, 179, 187, 7, 112],⟨areaIndex (4,7,9),true,(13489/125000)⟩⟩, .regular ⟨.polynomial 22,[24, 172, 186, 21, 2, 50, 47],⟨areaIndex (1,2,7),true,(237313/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 173, 181, 51, 187, 20, 48],⟨areaIndex (2,3,7),true,(16641/125000)⟩⟩, .regular ⟨.polynomial 75,[188, 173, 40, 52, 22, 174, 49],⟨areaIndex (2,7,8),true,(145117/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(145117/1000000)⟩, ⟨areaIndex (2,3,7),true,(16641/125000)⟩, ⟨areaIndex (1,2,7),true,(237313/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(13489/125000)⟩, ⟨areaIndex (1,8,9),true,(279463/1000000)⟩, ⟨areaIndex (1,4,7),true,(5579/31250)⟩,
   ⟨areaIndex (0,8,9),true,(243467/1000000)⟩, ⟨areaIndex (0,3,8),true,(136431/1000000)⟩, ⟨areaIndex (3,5,7),true,(224821/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(85679/500000)⟩, ⟨areaIndex (0,3,7),true,(11859/100000)⟩, ⟨areaIndex (4,5,7),true,(258753/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[28, 175, 198, 185, 49, 37, 116],⟨areaIndex (1,7,9),true,(166453/1000000)⟩⟩, .regular ⟨.polynomial 26,[209, 16, 14],⟨areaIndex (0,4,5),true,(219059/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 8, 176],⟨areaIndex (0,5,9),true,(479843/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 200, 4],⟨areaIndex (1,2,3),true,(463441/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 9, 193],⟨areaIndex (1,2,4),true,(508841/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 50, 181],⟨areaIndex (1,5,7),true,(398891/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[20, 10, 180],⟨areaIndex (1,5,9),true,(261901/500000)⟩⟩, .regular ⟨.polynomial 29,[196, 7, 48],⟨areaIndex (2,4,8),true,(376977/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[195, 8, 184],⟨areaIndex (2,5,7),true,(331117/1000000)⟩⟩, .regular ⟨.polynomial 31,[196, 21, 183],⟨areaIndex (2,5,9),true,(364301/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 13, 185],⟨areaIndex (4,5,9),true,(91933/200000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(108067/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(108067/200000)⟩, ⟨areaIndex (4,5,9),true,(91933/200000)⟩, ⟨areaIndex (2,5,9),true,(364301/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(331117/1000000)⟩, ⟨areaIndex (2,4,8),true,(376977/1000000)⟩, ⟨areaIndex (1,5,9),true,(261901/500000)⟩,
   ⟨areaIndex (1,5,7),true,(398891/1000000)⟩, ⟨areaIndex (1,2,4),true,(508841/1000000)⟩, ⟨areaIndex (1,2,3),true,(463441/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(479843/1000000)⟩, ⟨areaIndex (0,4,5),true,(219059/500000)⟩, ⟨areaIndex (1,7,9),true,(166453/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(635699/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (1,2,5),true,(463441/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12],⟨areaIndex (0,2,5),true,(219059/500000)⟩⟩, .regular ⟨.polynomial 66,[31],⟨areaIndex (2,4,5),false,(54691/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[182, 29, 31, 224, 232, 215, 214],⟨areaIndex (1,3,8),true,(220371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[183, 30, 32, 225, 57, 22, 11],⟨areaIndex (1,7,8),true,(165779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[184, 31, 33, 226, 28, 201, 26],⟨areaIndex (3,7,8),true,(115453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[182, 20, 216, 21, 234, 230, 36],⟨areaIndex (0,4,7),true,(107163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[183, 21, 217, 22, 58, 40, 27],⟨areaIndex (0,7,8),true,(5267/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[184, 22, 218, 23, 39, 13, 127],⟨areaIndex (4,7,8),true,(142897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[6, 33, 13, 211, 239, 237, 236],⟨areaIndex (0,1,7),true,(122669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 34, 14, 212, 18, 9],⟨areaIndex (1,2,7),true,(241797/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(241797/1000000)⟩, ⟨areaIndex (0,1,7),true,(122669/1000000)⟩, ⟨areaIndex (4,7,8),true,(142897/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5267/40000)⟩, ⟨areaIndex (0,4,7),true,(107163/500000)⟩, ⟨areaIndex (3,7,8),true,(115453/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(165779/1000000)⟩, ⟨areaIndex (1,3,8),true,(220371/1000000)⟩, ⟨areaIndex (2,4,5),false,(54691/62500)⟩,
   ⟨areaIndex (0,2,5),true,(219059/500000)⟩, ⟨areaIndex (1,2,5),true,(463441/1000000)⟩, ⟨areaIndex (4,5,9),false,(635699/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 37, 211, 16, 241, 239, 238],⟨areaIndex (0,1,8),true,(101333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[59, 3, 25, 214, 216, 206, 46],⟨areaIndex (3,7,9),true,(133433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 200, 38, 213, 11, 23],⟨areaIndex (0,5,8),true,(31599/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 201, 39, 214, 13, 20],⟨areaIndex (1,5,8),true,(169919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 202, 40, 215, 12, 47],⟨areaIndex (2,4,8),false,(552589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 203, 41, 216, 61, 18],⟨areaIndex (4,5,8),true,(103129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[17, 205, 33, 41, 17],⟨areaIndex (4,5,7),false,(434787/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 207],⟨areaIndex (2,3,5),true,(715303/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 208],⟨areaIndex (2,4,5),true,(742747/1000000)⟩⟩, .regular ⟨.polynomial 40,[43, 42, 7],⟨areaIndex (0,3,9),true,(423381/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[242, 7, 4],⟨areaIndex (0,4,5),true,(457253/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 44, 38],⟨areaIndex (0,4,9),true,(123399/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(123399/250000)⟩, ⟨areaIndex (0,4,5),true,(457253/1000000)⟩, ⟨areaIndex (0,3,9),true,(423381/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(742747/1000000)⟩, ⟨areaIndex (2,3,5),true,(715303/1000000)⟩, ⟨areaIndex (4,5,7),false,(434787/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103129/500000)⟩, ⟨areaIndex (2,4,8),false,(552589/1000000)⟩, ⟨areaIndex (1,5,8),true,(169919/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31599/200000)⟩, ⟨areaIndex (3,7,9),true,(133433/1000000)⟩, ⟨areaIndex (0,1,8),true,(101333/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[9, 42, 210],⟨areaIndex (0,5,9),true,(247231/500000)⟩⟩, .regular ⟨.polynomial 68,[13, 234, 38],⟨areaIndex (1,2,3),true,(18717/40000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 43, 227],⟨areaIndex (1,2,4),true,(20533/40000)⟩⟩, .regular ⟨.polynomial 44,[236, 38, 13],⟨areaIndex (1,3,9),true,(196443/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 22, 216],⟨areaIndex (1,5,7),true,(214349/500000)⟩⟩, .regular ⟨.polynomial 69,[13, 45, 215],⟨areaIndex (1,5,9),true,(271191/500000)⟩⟩,
   .regular ⟨.polynomial 46,[231, 42, 20],⟨areaIndex (2,4,8),true,(190507/500000)⟩⟩, .regular ⟨.polynomial 47,[51, 17, 218],⟨areaIndex (3,5,9),true,(225627/500000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 18, 217],⟨areaIndex (3,8,9),true,(170943/500000)⟩⟩, .regular ⟨.polynomial 49,[256, 232, 30, 2, 29],⟨areaIndex (0,2,8),true,(32533/125000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 36, 237, 13, 162],⟨areaIndex (2,4,9),true,(63171/500000)⟩⟩, .regular ⟨.polynomial 77,[12, 230, 27, 231, 16],⟨areaIndex (0,3,4),true,(143649/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(143649/1000000)⟩, ⟨areaIndex (2,4,9),true,(63171/500000)⟩, ⟨areaIndex (0,2,8),true,(32533/125000)⟩,
   ⟨areaIndex (3,8,9),true,(170943/500000)⟩, ⟨areaIndex (3,5,9),true,(225627/500000)⟩, ⟨areaIndex (2,4,8),true,(190507/500000)⟩,
   ⟨areaIndex (1,5,9),true,(271191/500000)⟩, ⟨areaIndex (1,5,7),true,(214349/500000)⟩, ⟨areaIndex (1,3,9),true,(196443/500000)⟩,
   ⟨areaIndex (1,2,4),true,(20533/40000)⟩, ⟨areaIndex (1,2,3),true,(18717/40000)⟩, ⟨areaIndex (0,5,9),true,(247231/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[15, 229, 1, 232, 35],⟨areaIndex (2,3,4),true,(127143/1000000)⟩⟩, .regular ⟨.polynomial 72,[34, 223, 12, 236, 37],⟨areaIndex (0,5,8),true,(160511/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 224, 8, 237, 38],⟨areaIndex (1,5,8),true,(173117/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 225, 238, 40, 39],⟨areaIndex (4,5,8),true,(206953/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[239, 16, 226, 263, 42, 260, 218],⟨areaIndex (2,8,9),true,(22651/125000)⟩⟩, .regular ⟨.polynomial 14,[20, 250, 44, 252, 242, 251, 216],⟨areaIndex (4,5,7),true,(260149/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[270, 243, 251, 265, 31, 5, 216],⟨areaIndex (0,3,7),true,(29753/250000)⟩⟩, .regular ⟨.polynomial 74,[34, 8, 228, 266, 61, 244, 26],⟨areaIndex (0,7,9),true,(90569/500000)⟩⟩,
   .regular ⟨.polynomial 16,[254, 245, 15, 7, 253, 23, 218],⟨areaIndex (3,5,7),true,(231923/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 244, 163, 42, 265, 25, 41],⟨areaIndex (0,3,8),true,(142439/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 48, 13, 43, 24, 245, 174],⟨areaIndex (0,8,9),true,(265767/1000000)⟩⟩, .regular ⟨.polynomial 18,[258, 50, 242, 45, 256, 26, 175],⟨areaIndex (1,4,7),true,(11527/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(11527/62500)⟩, ⟨areaIndex (0,8,9),true,(265767/1000000)⟩, ⟨areaIndex (0,3,8),true,(142439/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(231923/1000000)⟩, ⟨areaIndex (0,7,9),true,(90569/500000)⟩, ⟨areaIndex (0,3,7),true,(29753/250000)⟩,
   ⟨areaIndex (4,5,7),true,(260149/1000000)⟩, ⟨areaIndex (2,8,9),true,(22651/125000)⟩, ⟨areaIndex (4,5,8),true,(206953/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(173117/1000000)⟩, ⟨areaIndex (0,5,8),true,(160511/1000000)⟩, ⟨areaIndex (2,3,4),true,(127143/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[43, 50, 15, 46, 20, 247, 176],⟨areaIndex (1,8,9),true,(4742/15625)⟩⟩, .regular ⟨.polynomial 59,[17, 250, 51, 244, 252, 7, 177],⟨areaIndex (4,7,9),true,(55149/500000)⟩⟩,
   .regular ⟨.polynomial 78,[277, 236, 270, 20, 37, 51, 226],⟨areaIndex (1,4,8),true,(25669/200000)⟩⟩, .regular ⟨.polynomial 22,[24, 238, 252, 21, 3, 53, 50],⟨areaIndex (1,2,7),true,(130069/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 239, 247, 54, 253, 20, 51],⟨areaIndex (2,3,7),true,(17239/125000)⟩⟩, .regular ⟨.polynomial 75,[254, 239, 43, 55, 22, 240, 52],⟨areaIndex (2,7,8),true,(37809/250000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 241, 264, 251, 52, 40, 182],⟨areaIndex (1,7,9),true,(178301/1000000)⟩⟩, .regular ⟨.polynomial 26,[275, 17, 15],⟨areaIndex (0,4,5),true,(28779/62500)⟩⟩,
   .regular ⟨.polynomial 62,[18, 9, 242],⟨areaIndex (0,5,9),true,(259639/500000)⟩⟩, .regular ⟨.polynomial 63,[5, 266, 4],⟨areaIndex (1,2,3),true,(9821/20000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 10, 259],⟨areaIndex (1,2,4),true,(53757/100000)⟩⟩, .regular ⟨.polynomial 79,[8, 20, 19],⟨areaIndex (1,4,5),true,(101683/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(101683/200000)⟩, ⟨areaIndex (1,2,4),true,(53757/100000)⟩, ⟨areaIndex (1,2,3),true,(9821/20000)⟩,
   ⟨areaIndex (0,5,9),true,(259639/500000)⟩, ⟨areaIndex (0,4,5),true,(28779/62500)⟩, ⟨areaIndex (1,7,9),true,(178301/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(37809/250000)⟩, ⟨areaIndex (2,3,7),true,(17239/125000)⟩, ⟨areaIndex (1,2,7),true,(130069/500000)⟩,
   ⟨areaIndex (1,4,8),true,(25669/200000)⟩, ⟨areaIndex (4,7,9),true,(55149/500000)⟩, ⟨areaIndex (1,8,9),true,(4742/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 64,[21, 54, 248],⟨areaIndex (1,5,7),true,(53987/125000)⟩⟩, .regular ⟨.polynomial 65,[22, 12, 247],⟨areaIndex (1,5,9),true,(113921/200000)⟩⟩,
   .regular ⟨.polynomial 29,[263, 8, 52],⟨areaIndex (2,4,8),true,(387133/1000000)⟩⟩, .regular ⟨.polynomial 30,[262, 9, 251],⟨areaIndex (2,5,7),true,(84309/250000)⟩⟩,
   .regular ⟨.polynomial 31,[263, 23, 250],⟨areaIndex (2,5,9),true,(45901/125000)⟩⟩, .regular ⟨.polynomial 32,[20, 51, 252],⟨areaIndex (3,5,9),true,(114589/250000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 16, 253],⟨areaIndex (4,5,9),true,(463447/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(536553/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(79099/125000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(9821/20000)⟩⟩,
   .regular ⟨.polynomial 36,[14],⟨areaIndex (0,2,5),true,(28779/62500)⟩⟩, .regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(872857/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(872857/1000000)⟩, ⟨areaIndex (0,2,5),true,(28779/62500)⟩, ⟨areaIndex (1,2,5),true,(9821/20000)⟩,
   ⟨areaIndex (4,5,9),false,(79099/125000)⟩, ⟨areaIndex (2,5,9),false,(536553/1000000)⟩, ⟨areaIndex (4,5,9),true,(463447/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(114589/250000)⟩, ⟨areaIndex (2,5,9),true,(45901/125000)⟩, ⟨areaIndex (2,5,7),true,(84309/250000)⟩,
   ⟨areaIndex (2,4,8),true,(387133/1000000)⟩, ⟨areaIndex (1,5,9),true,(113921/200000)⟩, ⟨areaIndex (1,5,7),true,(53987/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[250, 32, 34, 292, 300, 283, 282],⟨areaIndex (1,3,8),true,(55101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[251, 33, 35, 293, 62, 25, 12],⟨areaIndex (1,7,8),true,(172509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[252, 34, 36, 294, 31, 269, 29],⟨areaIndex (3,7,8),true,(116589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[250, 22, 284, 23, 302, 298, 39],⟨areaIndex (0,4,7),true,(54387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[251, 23, 285, 24, 63, 42, 30],⟨areaIndex (0,7,8),true,(69019/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[252, 24, 286, 25, 17, 56, 273],⟨areaIndex (4,5,7),true,(262621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[253, 25, 287, 26, 27, 15, 196],⟨areaIndex (4,7,8),true,(72777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 1, 15, 280, 308, 306, 305],⟨areaIndex (0,1,7),true,(61647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 40, 279, 17, 309, 307, 306],⟨areaIndex (0,1,8),true,(50677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[64, 2, 27, 282, 284, 274, 48],⟨areaIndex (3,7,9),true,(134887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 268, 41, 281, 11, 25],⟨areaIndex (0,5,8),true,(169817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 269, 42, 282, 13, 21],⟨areaIndex (1,5,8),true,(183841/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(183841/1000000)⟩, ⟨areaIndex (0,5,8),true,(169817/1000000)⟩, ⟨areaIndex (3,7,9),true,(134887/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(50677/500000)⟩, ⟨areaIndex (0,1,7),true,(61647/500000)⟩, ⟨areaIndex (4,7,8),true,(72777/500000)⟩,
   ⟨areaIndex (4,5,7),true,(262621/1000000)⟩, ⟨areaIndex (0,7,8),true,(69019/500000)⟩, ⟨areaIndex (0,4,7),true,(54387/250000)⟩,
   ⟨areaIndex (3,7,8),true,(116589/1000000)⟩, ⟨areaIndex (1,7,8),true,(172509/1000000)⟩, ⟨areaIndex (1,3,8),true,(55101/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 270, 43, 283, 12, 49],⟨areaIndex (2,4,8),false,(548377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 271, 44, 284, 65, 19],⟨areaIndex (3,5,8),true,(50857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 272, 45, 285, 65, 19],⟨areaIndex (4,5,8),true,(209067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[18, 274, 37, 9, 18],⟨areaIndex (4,5,7),false,(214747/500000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 276],⟨areaIndex (2,3,5),true,(716439/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 277],⟨areaIndex (2,4,5),true,(186351/250000)⟩⟩,
   .regular ⟨.polynomial 40,[47, 46, 8],⟨areaIndex (0,3,9),true,(435037/1000000)⟩⟩, .regular ⟨.polynomial 76,[311, 8, 4],⟨areaIndex (0,4,5),true,(117971/250000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 48, 42],⟨areaIndex (0,4,9),true,(63623/125000)⟩⟩, .regular ⟨.polynomial 67,[10, 46, 279],⟨areaIndex (0,5,9),true,(66073/125000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 10, 8],⟨areaIndex (1,3,5),true,(607673/1000000)⟩⟩, .regular ⟨.polynomial 44,[304, 40, 13],⟨areaIndex (1,3,9),true,(101547/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(101547/250000)⟩, ⟨areaIndex (1,3,5),true,(607673/1000000)⟩, ⟨areaIndex (0,5,9),true,(66073/125000)⟩,
   ⟨areaIndex (0,4,9),true,(63623/125000)⟩, ⟨areaIndex (0,4,5),true,(117971/250000)⟩, ⟨areaIndex (0,3,9),true,(435037/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(186351/250000)⟩, ⟨areaIndex (2,3,5),true,(716439/1000000)⟩, ⟨areaIndex (4,5,7),false,(214747/500000)⟩,
   ⟨areaIndex (4,5,8),true,(209067/1000000)⟩, ⟨areaIndex (3,5,8),true,(50857/250000)⟩, ⟨areaIndex (2,4,8),false,(548377/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 81,[45, 12, 9],⟨areaIndex (1,4,5),true,(521253/1000000)⟩⟩, .regular ⟨.polynomial 69,[13, 48, 283],⟨areaIndex (1,5,9),true,(580329/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[299, 44, 19],⟨areaIndex (2,4,8),true,(38979/100000)⟩⟩, .regular ⟨.polynomial 47,[54, 17, 286],⟨areaIndex (3,5,9),true,(45981/100000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 18, 285],⟨areaIndex (3,8,9),true,(86119/250000)⟩⟩, .regular ⟨.polynomial 82,[23, 51, 288],⟨areaIndex (4,5,9),true,(465919/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[325, 301, 31, 3, 30],⟨areaIndex (0,2,8),true,(34413/125000)⟩⟩, .regular ⟨.polynomial 5,[66, 38, 306, 13, 231],⟨areaIndex (2,4,9),true,(25581/200000)⟩⟩,
   .regular ⟨.polynomial 77,[12, 299, 28, 300, 16],⟨areaIndex (0,3,4),true,(29857/200000)⟩⟩, .regular ⟨.polynomial 50,[15, 298, 1, 301, 36],⟨areaIndex (2,3,4),true,(32087/250000)⟩⟩,
   .regular ⟨.polynomial 72,[35, 292, 12, 305, 38],⟨areaIndex (0,5,8),true,(17143/100000)⟩⟩, .regular ⟨.polynomial 73,[37, 293, 9, 306, 39],⟨areaIndex (1,5,8),true,(1857/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1857/10000)⟩, ⟨areaIndex (0,5,8),true,(17143/100000)⟩, ⟨areaIndex (2,3,4),true,(32087/250000)⟩,
   ⟨areaIndex (0,3,4),true,(29857/200000)⟩, ⟨areaIndex (2,4,9),true,(25581/200000)⟩, ⟨areaIndex (0,2,8),true,(34413/125000)⟩,
   ⟨areaIndex (4,5,9),true,(465919/1000000)⟩, ⟨areaIndex (3,8,9),true,(86119/250000)⟩, ⟨areaIndex (3,5,9),true,(45981/100000)⟩,
   ⟨areaIndex (2,4,8),true,(38979/100000)⟩, ⟨areaIndex (1,5,9),true,(580329/1000000)⟩, ⟨areaIndex (1,4,5),true,(521253/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 83,[19, 294, 307, 8, 40],⟨areaIndex (3,5,8),true,(203877/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 295, 308, 7, 41],⟨areaIndex (4,5,8),true,(52489/250000)⟩⟩,
   .regular ⟨.polynomial 11,[309, 17, 296, 333, 45, 330, 288],⟨areaIndex (2,8,9),true,(183401/1000000)⟩⟩, .regular ⟨.polynomial 74,[34, 7, 296, 334, 64, 312, 26],⟨areaIndex (0,7,9),true,(188171/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 311, 230, 41, 332, 23, 40],⟨areaIndex (0,3,8),true,(29227/200000)⟩⟩, .regular ⟨.polynomial 56,[0, 48, 12, 42, 22, 312, 241],⟨areaIndex (0,8,9),true,(139327/500000)⟩⟩,
   .regular ⟨.polynomial 18,[325, 50, 309, 44, 323, 24, 242],⟨areaIndex (1,4,7),true,(94329/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 50, 14, 45, 19, 314, 243],⟨areaIndex (1,8,9),true,(15869/50000)⟩⟩,
   .regular ⟨.polynomial 19,[345, 311, 339, 325, 343, 63, 290],⟨areaIndex (0,3,7),true,(119999/1000000)⟩⟩, .regular ⟨.polynomial 84,[27, 326, 20, 64, 47, 312, 291],⟨areaIndex (3,5,7),true,(240857/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 319, 53, 313, 321, 40, 246],⟨areaIndex (4,7,9),true,(111727/1000000)⟩⟩, .regular ⟨.polynomial 78,[346, 305, 339, 21, 38, 17, 295],⟨areaIndex (1,4,8),true,(66543/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(66543/500000)⟩, ⟨areaIndex (4,7,9),true,(111727/1000000)⟩, ⟨areaIndex (3,5,7),true,(240857/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(119999/1000000)⟩, ⟨areaIndex (1,8,9),true,(15869/50000)⟩, ⟨areaIndex (1,4,7),true,(94329/500000)⟩,
   ⟨areaIndex (0,8,9),true,(139327/500000)⟩, ⟨areaIndex (0,3,8),true,(29227/200000)⟩, ⟨areaIndex (0,7,9),true,(188171/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(183401/1000000)⟩, ⟨areaIndex (4,5,8),true,(52489/250000)⟩, ⟨areaIndex (3,5,8),true,(203877/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[61, 307, 321, 22, 5, 55, 51],⟨areaIndex (1,2,7),true,(68443/250000)⟩⟩, .regular ⟨.polynomial 60,[15, 308, 316, 56, 322, 21, 52],⟨areaIndex (2,3,7),true,(140407/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[323, 308, 43, 57, 23, 309, 53],⟨areaIndex (2,7,8),true,(155419/1000000)⟩⟩, .regular ⟨.polynomial 24,[65, 310, 28, 320, 53, 41, 251],⟨areaIndex (1,7,9),true,(92843/500000)⟩⟩,
   .regular ⟨.polynomial 26,[344, 17, 14],⟨areaIndex (0,4,5),true,(237193/500000)⟩⟩, .regular ⟨.polynomial 62,[18, 11, 311],⟨areaIndex (0,5,9),true,(135771/250000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 335, 4],⟨areaIndex (1,2,3),true,(507179/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 12, 328],⟨areaIndex (1,2,4),true,(55543/100000)⟩⟩,
   .regular ⟨.polynomial 85,[55, 20, 19],⟨areaIndex (1,3,5),true,(609981/1000000)⟩⟩, .regular ⟨.polynomial 79,[9, 21, 19],⟨areaIndex (1,4,5),true,(264371/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 56, 318],⟨areaIndex (1,5,7),true,(451209/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 15, 317],⟨areaIndex (1,5,9),true,(7451/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(7451/12500)⟩, ⟨areaIndex (1,5,7),true,(451209/1000000)⟩, ⟨areaIndex (1,4,5),true,(264371/500000)⟩,
   ⟨areaIndex (1,3,5),true,(609981/1000000)⟩, ⟨areaIndex (1,2,4),true,(55543/100000)⟩, ⟨areaIndex (1,2,3),true,(507179/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(135771/250000)⟩, ⟨areaIndex (0,4,5),true,(237193/500000)⟩, ⟨areaIndex (1,7,9),true,(92843/500000)⟩,
   ⟨areaIndex (2,7,8),true,(155419/1000000)⟩, ⟨areaIndex (2,3,7),true,(140407/1000000)⟩, ⟨areaIndex (1,2,7),true,(68443/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[333, 9, 53],⟨areaIndex (2,4,8),true,(393973/1000000)⟩⟩, .regular ⟨.polynomial 30,[332, 10, 321],⟨areaIndex (2,5,7),true,(341419/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[333, 23, 320],⟨areaIndex (2,5,9),true,(369401/1000000)⟩⟩, .regular ⟨.polynomial 33,[57, 16, 322],⟨areaIndex (4,5,9),true,(116837/250000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(133163/250000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(630599/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(507179/1000000)⟩⟩, .regular ⟨.polynomial 36,[14],⟨areaIndex (0,2,5),true,(237193/500000)⟩⟩,
   .regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(217913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[319, 31, 34, 361, 369, 352, 12],⟨areaIndex (1,3,8),true,(55223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[320, 32, 35, 362, 62, 27, 11],⟨areaIndex (1,7,8),true,(177039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[321, 33, 36, 363, 26, 338, 25],⟨areaIndex (3,7,8),true,(118027/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(118027/1000000)⟩, ⟨areaIndex (1,7,8),true,(177039/1000000)⟩, ⟨areaIndex (1,3,8),true,(55223/250000)⟩,
   ⟨areaIndex (2,4,5),false,(217913/250000)⟩, ⟨areaIndex (0,2,5),true,(237193/500000)⟩, ⟨areaIndex (1,2,5),true,(507179/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(630599/1000000)⟩, ⟨areaIndex (2,5,9),false,(133163/250000)⟩, ⟨areaIndex (4,5,9),true,(116837/250000)⟩,
   ⟨areaIndex (2,5,9),true,(369401/1000000)⟩, ⟨areaIndex (2,5,7),true,(341419/1000000)⟩, ⟨areaIndex (2,4,8),true,(393973/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[319, 22, 353, 23, 371, 367, 39],⟨areaIndex (0,4,7),true,(55347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[320, 23, 354, 24, 64, 42, 32],⟨areaIndex (0,7,8),true,(142329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[321, 24, 355, 25, 16, 56, 342],⟨areaIndex (4,5,7),true,(268583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[322, 25, 356, 26, 27, 14, 265],⟨areaIndex (4,7,8),true,(36881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 1, 14, 349, 377, 375, 374],⟨areaIndex (0,1,7),true,(1933/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 39, 348, 16, 378, 376, 375],⟨areaIndex (0,1,8),true,(20273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 2, 27, 351, 353, 343, 49],⟨areaIndex (3,7,9),true,(4239/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 337, 40, 350, 11, 25],⟨areaIndex (0,5,8),true,(11103/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 338, 41, 351, 13, 20],⟨areaIndex (1,5,8),true,(96313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 339, 42, 352, 12, 49],⟨areaIndex (2,4,8),false,(544943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 340, 43, 353, 64, 18],⟨areaIndex (4,5,8),true,(6617/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[17, 342, 36, 8, 17],⟨areaIndex (4,5,7),false,(26617/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(26617/62500)⟩, ⟨areaIndex (4,5,8),true,(6617/31250)⟩, ⟨areaIndex (2,4,8),false,(544943/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(96313/500000)⟩, ⟨areaIndex (0,5,8),true,(11103/62500)⟩, ⟨areaIndex (3,7,9),true,(4239/31250)⟩,
   ⟨areaIndex (0,1,8),true,(20273/200000)⟩, ⟨areaIndex (0,1,7),true,(1933/15625)⟩, ⟨areaIndex (4,7,8),true,(36881/250000)⟩,
   ⟨areaIndex (4,5,7),true,(268583/1000000)⟩, ⟨areaIndex (0,7,8),true,(142329/1000000)⟩, ⟨areaIndex (0,4,7),true,(55347/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[8, 344],⟨areaIndex (2,4,5),true,(373687/500000)⟩⟩, .regular ⟨.polynomial 40,[40, 45, 6],⟨areaIndex (0,3,9),true,(221909/500000)⟩⟩,
   .regular ⟨.polynomial 76,[378, 6, 3],⟨areaIndex (0,4,5),true,(60299/125000)⟩⟩, .regular ⟨.polynomial 41,[14, 47, 40],⟨areaIndex (0,4,9),true,(260643/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 46, 346],⟨areaIndex (0,5,9),true,(274651/500000)⟩⟩, .regular ⟨.polynomial 44,[370, 37, 10],⟨areaIndex (1,3,9),true,(207167/500000)⟩⟩,
   .regular ⟨.polynomial 81,[42, 9, 7],⟨areaIndex (1,4,5),true,(33591/62500)⟩⟩, .regular ⟨.polynomial 45,[10, 20, 351],⟨areaIndex (1,5,7),true,(92533/200000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 48, 350],⟨areaIndex (1,5,9),true,(301503/500000)⟩⟩, .regular ⟨.polynomial 86,[43, 31, 47],⟨areaIndex (2,3,5),true,(722683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[367, 43, 18],⟨areaIndex (2,4,8),true,(395943/1000000)⟩⟩, .regular ⟨.polynomial 47,[49, 16, 354],⟨areaIndex (3,5,9),true,(93901/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(93901/200000)⟩, ⟨areaIndex (2,4,8),true,(395943/1000000)⟩, ⟨areaIndex (2,3,5),true,(722683/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(301503/500000)⟩, ⟨areaIndex (1,5,7),true,(92533/200000)⟩, ⟨areaIndex (1,4,5),true,(33591/62500)⟩,
   ⟨areaIndex (1,3,9),true,(207167/500000)⟩, ⟨areaIndex (0,5,9),true,(274651/500000)⟩, ⟨areaIndex (0,4,9),true,(260643/500000)⟩,
   ⟨areaIndex (0,4,5),true,(60299/125000)⟩, ⟨areaIndex (0,3,9),true,(221909/500000)⟩, ⟨areaIndex (2,4,5),true,(373687/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[24, 17, 353],⟨areaIndex (3,8,9),true,(13867/40000)⟩⟩, .regular ⟨.polynomial 82,[22, 50, 356],⟨areaIndex (4,5,9),true,(47331/100000)⟩⟩,
   .regular ⟨.polynomial 49,[393, 369, 30, 3, 29],⟨areaIndex (0,2,8),true,(285259/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 36, 374, 14, 299],⟨areaIndex (2,4,9),true,(25781/200000)⟩⟩,
   .regular ⟨.polynomial 77,[13, 367, 27, 368, 16],⟨areaIndex (0,3,4),true,(19211/125000)⟩⟩, .regular ⟨.polynomial 50,[16, 366, 1, 369, 35],⟨areaIndex (2,3,4),true,(8077/62500)⟩⟩,
   .regular ⟨.polynomial 72,[34, 360, 13, 373, 37],⟨areaIndex (0,5,8),true,(178733/1000000)⟩⟩, .regular ⟨.polynomial 73,[36, 361, 10, 374, 38],⟨areaIndex (1,5,8),true,(48459/250000)⟩⟩,
   .regular ⟨.polynomial 83,[10, 362, 375, 8, 39],⟨areaIndex (3,5,8),true,(208153/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 363, 376, 7, 40],⟨areaIndex (4,5,8),true,(213129/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[377, 18, 364, 401, 43, 398, 356],⟨areaIndex (2,8,9),true,(92569/500000)⟩⟩, .regular ⟨.polynomial 87,[15, 382, 366, 52, 14, 57, 307],⟨areaIndex (1,7,9),true,(192791/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(192791/1000000)⟩, ⟨areaIndex (2,8,9),true,(92569/500000)⟩, ⟨areaIndex (4,5,8),true,(213129/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(208153/1000000)⟩, ⟨areaIndex (1,5,8),true,(48459/250000)⟩, ⟨areaIndex (0,5,8),true,(178733/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8077/62500)⟩, ⟨areaIndex (0,3,4),true,(19211/125000)⟩, ⟨areaIndex (2,4,9),true,(25781/200000)⟩,
   ⟨areaIndex (0,2,8),true,(285259/1000000)⟩, ⟨areaIndex (4,5,9),true,(47331/100000)⟩, ⟨areaIndex (3,8,9),true,(13867/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 74,[34, 8, 365, 403, 66, 381, 26],⟨areaIndex (0,7,9),true,(24103/125000)⟩⟩, .regular ⟨.polynomial 17,[8, 380, 299, 41, 401, 15, 40],⟨areaIndex (0,3,8),true,(29821/200000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 47, 13, 42, 24, 381, 310],⟨areaIndex (0,8,9),true,(143777/500000)⟩⟩, .regular ⟨.polynomial 18,[394, 49, 378, 44, 392, 26, 311],⟨areaIndex (1,4,7),true,(191281/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 49, 15, 45, 22, 383, 312],⟨areaIndex (1,8,9),true,(326303/1000000)⟩⟩, .regular ⟨.polynomial 19,[414, 380, 408, 394, 412, 63, 359],⟨areaIndex (0,3,7),true,(2411/20000)⟩⟩,
   .regular ⟨.polynomial 84,[29, 395, 23, 64, 47, 381, 360],⟨areaIndex (3,5,7),true,(49527/200000)⟩⟩, .regular ⟨.polynomial 59,[19, 388, 52, 382, 390, 40, 315],⟨areaIndex (4,7,9),true,(113557/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[415, 374, 408, 23, 38, 18, 364],⟨areaIndex (1,4,8),true,(136339/1000000)⟩⟩, .regular ⟨.polynomial 22,[61, 376, 390, 24, 5, 54, 51],⟨areaIndex (1,2,7),true,(17681/62500)⟩⟩,
   .regular ⟨.polynomial 60,[16, 377, 385, 55, 391, 22, 52],⟨areaIndex (2,3,7),true,(142779/1000000)⟩⟩, .regular ⟨.polynomial 75,[392, 377, 43, 56, 24, 378, 53],⟨areaIndex (2,7,8),true,(158527/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(158527/1000000)⟩, ⟨areaIndex (2,3,7),true,(142779/1000000)⟩, ⟨areaIndex (1,2,7),true,(17681/62500)⟩,
   ⟨areaIndex (1,4,8),true,(136339/1000000)⟩, ⟨areaIndex (4,7,9),true,(113557/1000000)⟩, ⟨areaIndex (3,5,7),true,(49527/200000)⟩,
   ⟨areaIndex (0,3,7),true,(2411/20000)⟩, ⟨areaIndex (1,8,9),true,(326303/1000000)⟩, ⟨areaIndex (1,4,7),true,(191281/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(143777/500000)⟩, ⟨areaIndex (0,3,8),true,(29821/200000)⟩, ⟨areaIndex (0,7,9),true,(24103/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[412, 17, 14],⟨areaIndex (0,4,5),true,(242431/500000)⟩⟩, .regular ⟨.polynomial 62,[18, 10, 379],⟨areaIndex (0,5,9),true,(559287/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 403, 3],⟨areaIndex (1,2,3),true,(20747/40000)⟩⟩, .regular ⟨.polynomial 27,[5, 11, 396],⟨areaIndex (1,2,4),true,(567177/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[54, 20, 19],⟨areaIndex (1,3,5),true,(622881/1000000)⟩⟩, .regular ⟨.polynomial 79,[8, 21, 19],⟨areaIndex (1,4,5),true,(67913/125000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 55, 386],⟨areaIndex (1,5,7),true,(3711/8000)⟩⟩, .regular ⟨.polynomial 65,[23, 14, 385],⟨areaIndex (1,5,9),true,(613139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[401, 8, 52],⟨areaIndex (2,4,8),true,(399051/1000000)⟩⟩, .regular ⟨.polynomial 30,[400, 9, 389],⟨areaIndex (2,5,7),true,(344527/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[401, 23, 388],⟨areaIndex (2,5,9),true,(185569/500000)⟩⟩, .regular ⟨.polynomial 33,[56, 15, 390],⟨areaIndex (4,5,9),true,(23757/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(23757/50000)⟩, ⟨areaIndex (2,5,9),true,(185569/500000)⟩, ⟨areaIndex (2,5,7),true,(344527/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(399051/1000000)⟩, ⟨areaIndex (1,5,9),true,(613139/1000000)⟩, ⟨areaIndex (1,5,7),true,(3711/8000)⟩,
   ⟨areaIndex (1,4,5),true,(67913/125000)⟩, ⟨areaIndex (1,3,5),true,(622881/1000000)⟩, ⟨areaIndex (1,2,4),true,(567177/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(20747/40000)⟩, ⟨areaIndex (0,5,9),true,(559287/1000000)⟩, ⟨areaIndex (0,4,5),true,(242431/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(26243/50000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(314431/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(20747/40000)⟩⟩, .regular ⟨.polynomial 36,[14],⟨areaIndex (0,2,5),true,(242431/500000)⟩⟩,
   .regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(54423/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[387, 31, 34, 429, 437, 420, 12],⟨areaIndex (1,3,8),true,(111229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[388, 32, 35, 430, 61, 26, 11],⟨areaIndex (1,7,8),true,(11253/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[389, 33, 36, 431, 25, 406, 24],⟨areaIndex (3,7,8),true,(119101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[387, 21, 421, 22, 439, 435, 39],⟨areaIndex (0,4,7),true,(224371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[388, 22, 422, 23, 63, 42, 31],⟨areaIndex (0,7,8),true,(36367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[389, 23, 423, 24, 16, 57, 410],⟨areaIndex (4,5,7),true,(68333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[390, 24, 424, 25, 26, 14, 333],⟨areaIndex (4,7,8),true,(148979/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(148979/1000000)⟩, ⟨areaIndex (4,5,7),true,(68333/250000)⟩, ⟨areaIndex (0,7,8),true,(36367/250000)⟩,
   ⟨areaIndex (0,4,7),true,(224371/1000000)⟩, ⟨areaIndex (3,7,8),true,(119101/1000000)⟩, ⟨areaIndex (1,7,8),true,(11253/62500)⟩,
   ⟨areaIndex (1,3,8),true,(111229/500000)⟩, ⟨areaIndex (2,4,5),false,(54423/62500)⟩, ⟨areaIndex (0,2,5),true,(242431/500000)⟩,
   ⟨areaIndex (1,2,5),true,(20747/40000)⟩, ⟨areaIndex (4,5,9),false,(314431/500000)⟩, ⟨areaIndex (2,5,9),false,(26243/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 1, 14, 417, 445, 443, 442],⟨areaIndex (0,1,7),true,(124023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 39, 416, 16, 446, 444, 443],⟨areaIndex (0,1,8),true,(50687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[64, 2, 26, 419, 421, 411, 49],⟨areaIndex (3,7,9),true,(34073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 405, 40, 418, 11, 25],⟨areaIndex (0,5,8),true,(46253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[15, 406, 41, 419, 13, 20],⟨areaIndex (1,5,8),true,(100273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 407, 42, 420, 12, 49],⟨areaIndex (2,4,8),false,(107869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 408, 43, 421, 65, 18],⟨areaIndex (4,5,8),true,(216617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[17, 410, 35, 8, 17],⟨areaIndex (4,5,7),false,(84461/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 412],⟨areaIndex (2,4,5),true,(748829/1000000)⟩⟩, .regular ⟨.polynomial 40,[39, 44, 6],⟨areaIndex (0,3,9),true,(224833/500000)⟩⟩,
   .regular ⟨.polynomial 76,[446, 6, 3],⟨areaIndex (0,4,5),true,(494629/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 46, 39],⟨areaIndex (0,4,9),true,(8293/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(8293/15625)⟩, ⟨areaIndex (0,4,5),true,(494629/1000000)⟩, ⟨areaIndex (0,3,9),true,(224833/500000)⟩,
   ⟨areaIndex (2,4,5),true,(748829/1000000)⟩, ⟨areaIndex (4,5,7),false,(84461/200000)⟩, ⟨areaIndex (4,5,8),true,(216617/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(107869/200000)⟩, ⟨areaIndex (1,5,8),true,(100273/500000)⟩, ⟨areaIndex (0,5,8),true,(46253/250000)⟩,
   ⟨areaIndex (3,7,9),true,(34073/250000)⟩, ⟨areaIndex (0,1,8),true,(50687/500000)⟩, ⟨areaIndex (0,1,7),true,(124023/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[8, 45, 414],⟨areaIndex (0,5,9),true,(282783/500000)⟩⟩, .regular ⟨.polynomial 44,[438, 49, 10],⟨areaIndex (1,3,9),true,(422083/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[41, 9, 7],⟨areaIndex (1,4,5),true,(276751/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 20, 419],⟨areaIndex (1,5,7),true,(236797/500000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 47, 418],⟨areaIndex (1,5,9),true,(619849/1000000)⟩⟩, .regular ⟨.polynomial 86,[42, 31, 46],⟨areaIndex (2,3,5),true,(734941/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[435, 42, 18],⟨areaIndex (2,4,8),true,(200253/500000)⟩⟩, .regular ⟨.polynomial 47,[48, 16, 422],⟨areaIndex (3,5,9),true,(476927/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 17, 421],⟨areaIndex (3,8,9),true,(348393/1000000)⟩⟩, .regular ⟨.polynomial 82,[22, 49, 424],⟨areaIndex (4,5,9),true,(479889/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[461, 437, 30, 3, 29],⟨areaIndex (0,2,8),true,(73213/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 36, 442, 14, 367],⟨areaIndex (2,4,9),true,(64831/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(64831/500000)⟩, ⟨areaIndex (0,2,8),true,(73213/250000)⟩, ⟨areaIndex (4,5,9),true,(479889/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(348393/1000000)⟩, ⟨areaIndex (3,5,9),true,(476927/1000000)⟩, ⟨areaIndex (2,4,8),true,(200253/500000)⟩,
   ⟨areaIndex (2,3,5),true,(734941/1000000)⟩, ⟨areaIndex (1,5,9),true,(619849/1000000)⟩, ⟨areaIndex (1,5,7),true,(236797/500000)⟩,
   ⟨areaIndex (1,4,5),true,(276751/500000)⟩, ⟨areaIndex (1,3,9),true,(422083/1000000)⟩, ⟨areaIndex (0,5,9),true,(282783/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 77,[13, 435, 27, 436, 16],⟨areaIndex (0,3,4),true,(79169/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 434, 1, 437, 35],⟨areaIndex (2,3,4),true,(32479/250000)⟩⟩,
   .regular ⟨.polynomial 72,[34, 428, 13, 441, 37],⟨areaIndex (0,5,8),true,(1489/8000)⟩⟩, .regular ⟨.polynomial 73,[36, 429, 10, 442, 38],⟨areaIndex (1,5,8),true,(40347/200000)⟩⟩,
   .regular ⟨.polynomial 83,[10, 430, 443, 8, 39],⟨areaIndex (3,5,8),true,(214731/1000000)⟩⟩, .regular ⟨.polynomial 54,[20, 431, 444, 7, 40],⟨areaIndex (4,5,8),true,(54429/250000)⟩⟩,
   .regular ⟨.polynomial 11,[445, 18, 432, 469, 43, 466, 424],⟨areaIndex (2,8,9),true,(186481/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 450, 434, 52, 14, 56, 375],⟨areaIndex (1,7,9),true,(199319/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[34, 8, 433, 471, 65, 449, 26],⟨areaIndex (0,7,9),true,(39463/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 448, 367, 41, 469, 15, 40],⟨areaIndex (0,3,8),true,(152291/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 47, 13, 42, 24, 449, 378],⟨areaIndex (0,8,9),true,(147333/500000)⟩⟩, .regular ⟨.polynomial 18,[462, 49, 446, 44, 460, 26, 379],⟨areaIndex (1,4,7),true,(9659/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(9659/50000)⟩, ⟨areaIndex (0,8,9),true,(147333/500000)⟩, ⟨areaIndex (0,3,8),true,(152291/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(39463/200000)⟩, ⟨areaIndex (1,7,9),true,(199319/1000000)⟩, ⟨areaIndex (2,8,9),true,(186481/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(54429/250000)⟩, ⟨areaIndex (3,5,8),true,(214731/1000000)⟩, ⟨areaIndex (1,5,8),true,(40347/200000)⟩,
   ⟨areaIndex (0,5,8),true,(1489/8000)⟩, ⟨areaIndex (2,3,4),true,(32479/250000)⟩, ⟨areaIndex (0,3,4),true,(79169/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[42, 49, 15, 45, 22, 451, 380],⟨areaIndex (1,8,9),true,(166769/500000)⟩⟩, .regular ⟨.polynomial 19,[482, 448, 476, 462, 480, 62, 427],⟨areaIndex (0,3,7),true,(60537/500000)⟩⟩,
   .regular ⟨.polynomial 84,[29, 463, 23, 63, 47, 449, 428],⟨areaIndex (3,5,7),true,(253783/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 456, 52, 450, 458, 40, 383],⟨areaIndex (4,7,9),true,(114983/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[483, 442, 476, 23, 38, 18, 432],⟨areaIndex (1,4,8),true,(69441/500000)⟩⟩, .regular ⟨.polynomial 22,[61, 444, 458, 24, 5, 54, 51],⟨areaIndex (1,2,7),true,(144777/500000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 445, 453, 55, 459, 22, 52],⟨areaIndex (2,3,7),true,(144629/1000000)⟩⟩, .regular ⟨.polynomial 75,[460, 445, 43, 56, 24, 446, 53],⟨areaIndex (2,7,8),true,(80453/500000)⟩⟩,
   .regular ⟨.polynomial 26,[480, 17, 14],⟨areaIndex (0,4,5),true,(496841/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 10, 447],⟨areaIndex (0,5,9),true,(573791/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 471, 3],⟨areaIndex (1,2,3),true,(527183/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 11, 464],⟨areaIndex (1,2,4),true,(287867/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(287867/500000)⟩, ⟨areaIndex (1,2,3),true,(527183/1000000)⟩, ⟨areaIndex (0,5,9),true,(573791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(496841/1000000)⟩, ⟨areaIndex (2,7,8),true,(80453/500000)⟩, ⟨areaIndex (2,3,7),true,(144629/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(144777/500000)⟩, ⟨areaIndex (1,4,8),true,(69441/500000)⟩, ⟨areaIndex (4,7,9),true,(114983/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(253783/1000000)⟩, ⟨areaIndex (0,3,7),true,(60537/500000)⟩, ⟨areaIndex (1,8,9),true,(166769/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 85,[54, 20, 19],⟨areaIndex (1,3,5),true,(159731/250000)⟩⟩, .regular ⟨.polynomial 79,[8, 21, 19],⟨areaIndex (1,4,5),true,(558333/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 55, 454],⟨areaIndex (1,5,7),true,(474783/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 14, 453],⟨areaIndex (1,5,9),true,(628273/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[469, 8, 52],⟨areaIndex (2,4,8),true,(80577/200000)⟩⟩, .regular ⟨.polynomial 30,[468, 9, 457],⟨areaIndex (2,5,7),true,(173453/500000)⟩⟩,
   .regular ⟨.polynomial 31,[469, 23, 456],⟨areaIndex (2,5,9),true,(372481/1000000)⟩⟩, .regular ⟨.polynomial 33,[56, 15, 458],⟨areaIndex (4,5,9),true,(96263/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(103737/200000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(627519/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(527183/1000000)⟩⟩, .regular ⟨.polynomial 36,[14],⟨areaIndex (0,2,5),true,(496841/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(496841/1000000)⟩, ⟨areaIndex (1,2,5),true,(527183/1000000)⟩, ⟨areaIndex (4,5,9),false,(627519/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(103737/200000)⟩, ⟨areaIndex (4,5,9),true,(96263/200000)⟩, ⟨areaIndex (2,5,9),true,(372481/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(173453/500000)⟩, ⟨areaIndex (2,4,8),true,(80577/200000)⟩, ⟨areaIndex (1,5,9),true,(628273/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(474783/1000000)⟩, ⟨areaIndex (1,4,5),true,(558333/1000000)⟩, ⟨areaIndex (1,3,5),true,(159731/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(217521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[455, 31, 34, 497, 505, 488, 12],⟨areaIndex (1,3,8),true,(22441/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[456, 32, 35, 498, 61, 26, 11],⟨areaIndex (1,7,8),true,(91327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[457, 33, 36, 499, 25, 474, 24],⟨areaIndex (3,7,8),true,(30037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[455, 21, 489, 22, 507, 503, 39],⟨areaIndex (0,4,7),true,(56869/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[456, 22, 490, 23, 63, 42, 31],⟨areaIndex (0,7,8),true,(37069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[457, 23, 491, 24, 16, 57, 478],⟨areaIndex (4,5,7),true,(277859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[458, 24, 492, 25, 26, 14, 401],⟨areaIndex (4,7,8),true,(75057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 1, 14, 485, 513, 511, 510],⟨areaIndex (0,1,7),true,(62131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[8, 2, 15, 486, 467, 463],⟨areaIndex (0,5,7),false,(27719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 40, 485, 17, 515, 513, 512],⟨areaIndex (0,1,8),true,(5069/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[10, 41, 486, 18, 415, 483],⟨areaIndex (3,5,8),false,(47517/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(47517/125000)⟩, ⟨areaIndex (0,1,8),true,(5069/50000)⟩, ⟨areaIndex (0,5,7),false,(27719/40000)⟩,
   ⟨areaIndex (0,1,7),true,(62131/500000)⟩, ⟨areaIndex (4,7,8),true,(75057/500000)⟩, ⟨areaIndex (4,5,7),true,(277859/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(37069/250000)⟩, ⟨areaIndex (0,4,7),true,(56869/250000)⟩, ⟨areaIndex (3,7,8),true,(30037/250000)⟩,
   ⟨areaIndex (1,7,8),true,(91327/500000)⟩, ⟨areaIndex (1,3,8),true,(22441/100000)⟩, ⟨areaIndex (2,4,5),false,(217521/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 4, 28, 489, 491, 481, 51],⟨areaIndex (3,7,9),true,(137037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 475, 42, 488, 13, 27],⟨areaIndex (0,5,8),true,(191963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[17, 476, 43, 489, 15, 22],⟨areaIndex (1,5,8),true,(51793/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[18, 477, 44, 490, 14, 51],⟨areaIndex (2,4,8),false,(21393/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 478, 45, 491, 67, 20],⟨areaIndex (4,5,8),true,(55141/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[19, 480, 37, 10, 19],⟨areaIndex (4,5,7),false,(26221/62500)⟩⟩,
   .regular ⟨.polynomial 39,[10, 482],⟨areaIndex (2,4,5),true,(187491/250000)⟩⟩, .regular ⟨.polynomial 40,[41, 46, 6],⟨areaIndex (0,3,9),true,(227713/500000)⟩⟩,
   .regular ⟨.polynomial 76,[516, 6, 3],⟨areaIndex (0,4,5),true,(505527/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 46, 483],⟨areaIndex (0,5,9),true,(579629/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[507, 50, 9],⟨areaIndex (1,3,9),true,(107339/250000)⟩⟩, .regular ⟨.polynomial 81,[42, 8, 6],⟨areaIndex (1,4,5),true,(283309/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(283309/500000)⟩, ⟨areaIndex (1,3,9),true,(107339/250000)⟩, ⟨areaIndex (0,5,9),true,(579629/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(505527/1000000)⟩, ⟨areaIndex (0,3,9),true,(227713/500000)⟩, ⟨areaIndex (2,4,5),true,(187491/250000)⟩,
   ⟨areaIndex (4,5,7),false,(26221/62500)⟩, ⟨areaIndex (4,5,8),true,(55141/250000)⟩, ⟨areaIndex (2,4,8),false,(21393/40000)⟩,
   ⟨areaIndex (1,5,8),true,(51793/250000)⟩, ⟨areaIndex (0,5,8),true,(191963/1000000)⟩, ⟨areaIndex (3,7,9),true,(137037/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 45,[9, 21, 488],⟨areaIndex (1,5,7),true,(241413/500000)⟩⟩, .regular ⟨.polynomial 69,[10, 48, 487],⟨areaIndex (1,5,9),true,(63371/100000)⟩⟩,
   .regular ⟨.polynomial 86,[43, 32, 47],⟨areaIndex (2,3,5),true,(372659/500000)⟩⟩, .regular ⟨.polynomial 88,[44, 43, 23],⟨areaIndex (2,3,8),true,(425683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[505, 44, 20],⟨areaIndex (2,4,8),true,(20201/50000)⟩⟩, .regular ⟨.polynomial 47,[50, 16, 492],⟨areaIndex (3,5,9),true,(24191/50000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 17, 491],⟨areaIndex (3,8,9),true,(70037/200000)⟩⟩, .regular ⟨.polynomial 82,[24, 51, 494],⟨areaIndex (4,5,9),true,(242921/500000)⟩⟩,
   .regular ⟨.polynomial 49,[531, 507, 32, 3, 31],⟨areaIndex (0,2,8),true,(300603/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 38, 512, 14, 437],⟨areaIndex (2,4,9),true,(130251/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[13, 505, 29, 506, 16],⟨areaIndex (0,3,4),true,(162487/1000000)⟩⟩, .regular ⟨.polynomial 89,[11, 506, 59, 507, 17],⟨areaIndex (1,3,4),true,(168427/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(168427/1000000)⟩, ⟨areaIndex (0,3,4),true,(162487/1000000)⟩, ⟨areaIndex (2,4,9),true,(130251/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(300603/1000000)⟩, ⟨areaIndex (4,5,9),true,(242921/500000)⟩, ⟨areaIndex (3,8,9),true,(70037/200000)⟩,
   ⟨areaIndex (3,5,9),true,(24191/50000)⟩, ⟨areaIndex (2,4,8),true,(20201/50000)⟩, ⟨areaIndex (2,3,8),true,(425683/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(372659/500000)⟩, ⟨areaIndex (1,5,9),true,(63371/100000)⟩, ⟨areaIndex (1,5,7),true,(241413/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 50,[17, 505, 2, 508, 38],⟨areaIndex (2,3,4),true,(2609/20000)⟩⟩, .regular ⟨.polynomial 72,[37, 499, 15, 512, 40],⟨areaIndex (0,5,8),true,(19301/100000)⟩⟩,
   .regular ⟨.polynomial 73,[39, 500, 12, 513, 41],⟨areaIndex (1,5,8),true,(208147/1000000)⟩⟩, .regular ⟨.polynomial 83,[12, 501, 514, 9, 42],⟨areaIndex (3,5,8),true,(220383/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 502, 515, 8, 43],⟨areaIndex (4,5,8),true,(221579/1000000)⟩⟩, .regular ⟨.polynomial 90,[13, 503, 516, 10, 29],⟨areaIndex (2,8,9),true,(37963/200000)⟩⟩,
   .regular ⟨.polynomial 87,[17, 521, 505, 55, 16, 59, 446],⟨areaIndex (1,7,9),true,(51153/250000)⟩⟩, .regular ⟨.polynomial 74,[37, 9, 504, 542, 68, 520, 27],⟨areaIndex (0,7,9),true,(201063/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 519, 438, 44, 540, 17, 43],⟨areaIndex (0,3,8),true,(15537/100000)⟩⟩, .regular ⟨.polynomial 56,[0, 50, 14, 45, 25, 520, 449],⟨areaIndex (0,8,9),true,(302329/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 52, 517, 47, 531, 27, 450],⟨areaIndex (1,4,7),true,(48843/250000)⟩⟩, .regular ⟨.polynomial 58,[45, 52, 16, 48, 24, 522, 451],⟨areaIndex (1,8,9),true,(84931/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(84931/250000)⟩, ⟨areaIndex (1,4,7),true,(48843/250000)⟩, ⟨areaIndex (0,8,9),true,(302329/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(15537/100000)⟩, ⟨areaIndex (0,7,9),true,(201063/1000000)⟩, ⟨areaIndex (1,7,9),true,(51153/250000)⟩,
   ⟨areaIndex (2,8,9),true,(37963/200000)⟩, ⟨areaIndex (4,5,8),true,(221579/1000000)⟩, ⟨areaIndex (3,5,8),true,(220383/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(208147/1000000)⟩, ⟨areaIndex (0,5,8),true,(19301/100000)⟩, ⟨areaIndex (2,3,4),true,(2609/20000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 19,[553, 519, 547, 533, 551, 65, 498],⟨areaIndex (0,3,7),true,(121483/1000000)⟩⟩, .regular ⟨.polynomial 84,[30, 534, 25, 66, 50, 520, 499],⟨areaIndex (3,5,7),true,(16169/62500)⟩⟩,
   .regular ⟨.polynomial 59,[20, 527, 55, 521, 529, 43, 454],⟨areaIndex (4,7,9),true,(29073/250000)⟩⟩, .regular ⟨.polynomial 78,[554, 513, 547, 25, 40, 19, 503],⟨areaIndex (1,4,8),true,(28207/200000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 515, 529, 26, 5, 57, 54],⟨areaIndex (1,2,7),true,(295211/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 516, 524, 58, 530, 23, 55],⟨areaIndex (2,3,7),true,(146239/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[531, 516, 46, 59, 25, 517, 56],⟨areaIndex (2,7,8),true,(162763/1000000)⟩⟩, .regular ⟨.polynomial 26,[551, 17, 14],⟨areaIndex (0,4,5),true,(507589/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 10, 518],⟨areaIndex (0,5,9),true,(588339/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 542, 3],⟨areaIndex (1,2,3),true,(10689/20000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 11, 535],⟨areaIndex (1,2,4),true,(583583/1000000)⟩⟩, .regular ⟨.polynomial 85,[57, 20, 19],⟨areaIndex (1,3,5),true,(32647/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(32647/50000)⟩, ⟨areaIndex (1,2,4),true,(583583/1000000)⟩, ⟨areaIndex (1,2,3),true,(10689/20000)⟩,
   ⟨areaIndex (0,5,9),true,(588339/1000000)⟩, ⟨areaIndex (0,4,5),true,(507589/1000000)⟩, ⟨areaIndex (2,7,8),true,(162763/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(146239/1000000)⟩, ⟨areaIndex (1,2,7),true,(295211/1000000)⟩, ⟨areaIndex (1,4,8),true,(28207/200000)⟩,
   ⟨areaIndex (4,7,9),true,(29073/250000)⟩, ⟨areaIndex (3,5,7),true,(16169/62500)⟩, ⟨areaIndex (0,3,7),true,(121483/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 79,[8, 21, 19],⟨areaIndex (1,4,5),true,(570761/1000000)⟩⟩, .regular ⟨.polynomial 64,[22, 58, 525],⟨areaIndex (1,5,7),true,(483801/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 14, 524],⟨areaIndex (1,5,9),true,(640871/1000000)⟩⟩, .regular ⟨.polynomial 29,[540, 8, 55],⟨areaIndex (2,4,8),true,(405877/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[539, 9, 528],⟨areaIndex (2,5,7),true,(348763/1000000)⟩⟩, .regular ⟨.polynomial 31,[540, 23, 527],⟨areaIndex (2,5,9),true,(75163/200000)⟩⟩,
   .regular ⟨.polynomial 33,[59, 15, 529],⟨areaIndex (4,5,9),true,(487151/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(512849/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(124837/200000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(10689/20000)⟩⟩,
   .regular ⟨.polynomial 36,[14],⟨areaIndex (0,2,5),true,(507589/1000000)⟩⟩, .regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(17391/20000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(17391/20000)⟩, ⟨areaIndex (0,2,5),true,(507589/1000000)⟩, ⟨areaIndex (1,2,5),true,(10689/20000)⟩,
   ⟨areaIndex (4,5,9),false,(124837/200000)⟩, ⟨areaIndex (2,5,9),false,(512849/1000000)⟩, ⟨areaIndex (4,5,9),true,(487151/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(75163/200000)⟩, ⟨areaIndex (2,5,7),true,(348763/1000000)⟩, ⟨areaIndex (2,4,8),true,(405877/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(640871/1000000)⟩, ⟨areaIndex (1,5,7),true,(483801/1000000)⟩, ⟨areaIndex (1,4,5),true,(570761/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[526, 31, 34, 568, 576, 36, 12],⟨areaIndex (1,3,8),true,(227307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[527, 32, 35, 569, 64, 26, 11],⟨areaIndex (1,7,8),true,(37009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[528, 33, 36, 570, 25, 545, 24],⟨areaIndex (3,7,8),true,(24199/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[65, 539, 69, 37, 40, 547, 546],⟨areaIndex (3,4,8),true,(4093/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[527, 22, 561, 23, 579, 575, 41],⟨areaIndex (0,4,7),true,(9209/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[528, 23, 562, 24, 66, 44, 32],⟨areaIndex (0,7,8),true,(151043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[529, 24, 563, 25, 17, 59, 550],⟨areaIndex (4,5,7),true,(28171/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[530, 25, 564, 26, 27, 15, 3],⟨areaIndex (4,7,8),true,(151159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[528, 544, 6, 41, 44, 552, 551],⟨areaIndex (3,4,8),true,(51207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 2, 16, 558, 586, 584, 583],⟨areaIndex (0,1,7),true,(3889/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[10, 3, 17, 559, 540, 536],⟨areaIndex (0,5,7),false,(173231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 42, 558, 19, 588, 586, 585],⟨areaIndex (0,1,8),true,(50693/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(50693/500000)⟩, ⟨areaIndex (0,5,7),false,(173231/250000)⟩, ⟨areaIndex (0,1,7),true,(3889/31250)⟩,
   ⟨areaIndex (3,4,8),true,(51207/500000)⟩, ⟨areaIndex (4,7,8),true,(151159/1000000)⟩, ⟨areaIndex (4,5,7),true,(28171/100000)⟩,
   ⟨areaIndex (0,7,8),true,(151043/1000000)⟩, ⟨areaIndex (0,4,7),true,(9209/40000)⟩, ⟨areaIndex (3,4,8),true,(4093/40000)⟩,
   ⟨areaIndex (3,7,8),true,(24199/200000)⟩, ⟨areaIndex (1,7,8),true,(37009/200000)⟩, ⟨areaIndex (1,3,8),true,(227307/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[12, 43, 559, 20, 488, 556],⟨areaIndex (3,5,8),false,(376691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[69, 5, 30, 562, 564, 554, 54],⟨areaIndex (3,7,9),true,(137721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 548, 44, 561, 15, 29],⟨areaIndex (0,5,8),true,(39747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[19, 549, 45, 562, 17, 24],⟨areaIndex (1,5,8),true,(53283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[20, 550, 46, 563, 16, 54],⟨areaIndex (2,4,8),false,(530563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[21, 551, 47, 564, 70, 22],⟨areaIndex (4,5,8),true,(112169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[21, 553, 39, 11, 21],⟨areaIndex (4,5,7),false,(414893/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 555],⟨areaIndex (2,4,5),true,(751009/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 48, 6],⟨areaIndex (0,3,9),true,(460267/1000000)⟩⟩, .regular ⟨.polynomial 76,[589, 6, 3],⟨areaIndex (0,4,5),true,(516073/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 48, 556],⟨areaIndex (0,5,9),true,(37129/62500)⟩⟩, .regular ⟨.polynomial 44,[580, 52, 9],⟨areaIndex (1,3,9),true,(435333/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(435333/1000000)⟩, ⟨areaIndex (0,5,9),true,(37129/62500)⟩, ⟨areaIndex (0,4,5),true,(516073/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(460267/1000000)⟩, ⟨areaIndex (2,4,5),true,(751009/1000000)⟩, ⟨areaIndex (4,5,7),false,(414893/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(112169/500000)⟩, ⟨areaIndex (2,4,8),false,(530563/1000000)⟩, ⟨areaIndex (1,5,8),true,(53283/250000)⟩,
   ⟨areaIndex (0,5,8),true,(39747/200000)⟩, ⟨areaIndex (3,7,9),true,(137721/1000000)⟩, ⟨areaIndex (3,5,8),false,(376691/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 81,[44, 8, 6],⟨areaIndex (1,4,5),true,(115701/200000)⟩⟩, .regular ⟨.polynomial 45,[9, 23, 561],⟨areaIndex (1,5,7),true,(491177/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 50, 560],⟨areaIndex (1,5,9),true,(20183/31250)⟩⟩, .regular ⟨.polynomial 86,[45, 34, 49],⟨areaIndex (2,3,5),true,(376853/500000)⟩⟩,
   .regular ⟨.polynomial 88,[46, 45, 25],⟨areaIndex (2,3,8),true,(429997/1000000)⟩⟩, .regular ⟨.polynomial 46,[578, 46, 21],⟨areaIndex (2,4,8),true,(203461/500000)⟩⟩,
   .regular ⟨.polynomial 47,[52, 16, 565],⟨areaIndex (3,5,9),true,(19577/40000)⟩⟩, .regular ⟨.polynomial 48,[28, 17, 564],⟨areaIndex (3,8,9),true,(87929/250000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 53, 567],⟨areaIndex (4,5,9),true,(245501/500000)⟩⟩, .regular ⟨.polynomial 49,[604, 580, 34, 3, 33],⟨areaIndex (0,2,8),true,(76869/250000)⟩⟩,
   .regular ⟨.polynomial 5,[69, 40, 585, 14, 510],⟨areaIndex (2,4,9),true,(131057/1000000)⟩⟩, .regular ⟨.polynomial 77,[13, 578, 30, 579, 16],⟨areaIndex (0,3,4),true,(33457/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(33457/200000)⟩, ⟨areaIndex (2,4,9),true,(131057/1000000)⟩, ⟨areaIndex (0,2,8),true,(76869/250000)⟩,
   ⟨areaIndex (4,5,9),true,(245501/500000)⟩, ⟨areaIndex (3,8,9),true,(87929/250000)⟩, ⟨areaIndex (3,5,9),true,(19577/40000)⟩,
   ⟨areaIndex (2,4,8),true,(203461/500000)⟩, ⟨areaIndex (2,3,8),true,(429997/1000000)⟩, ⟨areaIndex (2,3,5),true,(376853/500000)⟩,
   ⟨areaIndex (1,5,9),true,(20183/31250)⟩, ⟨areaIndex (1,5,7),true,(491177/1000000)⟩, ⟨areaIndex (1,4,5),true,(115701/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 89,[11, 579, 61, 580, 17],⟨areaIndex (1,3,4),true,(173467/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 578, 2, 581, 40],⟨areaIndex (2,3,4),true,(65711/500000)⟩⟩,
   .regular ⟨.polynomial 72,[39, 572, 15, 585, 42],⟨areaIndex (0,5,8),true,(199773/1000000)⟩⟩, .regular ⟨.polynomial 73,[41, 573, 12, 586, 43],⟨areaIndex (1,5,8),true,(53509/250000)⟩⟩,
   .regular ⟨.polynomial 83,[12, 574, 587, 9, 44],⟨areaIndex (3,5,8),true,(225429/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 575, 588, 8, 45],⟨areaIndex (4,5,8),true,(112613/500000)⟩⟩,
   .regular ⟨.polynomial 90,[13, 576, 589, 10, 29],⟨areaIndex (2,8,9),true,(96497/500000)⟩⟩, .regular ⟨.polynomial 87,[17, 594, 578, 57, 16, 61, 519],⟨areaIndex (1,7,9),true,(209297/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[38, 9, 577, 615, 70, 593, 27],⟨areaIndex (0,7,9),true,(20493/100000)⟩⟩, .regular ⟨.polynomial 17,[9, 592, 36, 46, 613, 17, 45],⟨areaIndex (0,3,8),true,(39571/250000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 52, 14, 47, 25, 593, 522],⟨areaIndex (0,8,9),true,(309611/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 54, 590, 49, 604, 27, 523],⟨areaIndex (1,4,7),true,(198507/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(198507/1000000)⟩, ⟨areaIndex (0,8,9),true,(309611/1000000)⟩, ⟨areaIndex (0,3,8),true,(39571/250000)⟩,
   ⟨areaIndex (0,7,9),true,(20493/100000)⟩, ⟨areaIndex (1,7,9),true,(209297/1000000)⟩, ⟨areaIndex (2,8,9),true,(96497/500000)⟩,
   ⟨areaIndex (4,5,8),true,(112613/500000)⟩, ⟨areaIndex (3,5,8),true,(225429/1000000)⟩, ⟨areaIndex (1,5,8),true,(53509/250000)⟩,
   ⟨areaIndex (0,5,8),true,(199773/1000000)⟩, ⟨areaIndex (2,3,4),true,(65711/500000)⟩, ⟨areaIndex (1,3,4),true,(173467/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 58,[47, 54, 16, 50, 24, 595, 524],⟨areaIndex (1,8,9),true,(34607/100000)⟩⟩, .regular ⟨.polynomial 19,[626, 592, 620, 606, 624, 67, 571],⟨areaIndex (0,3,7),true,(60919/500000)⟩⟩,
   .regular ⟨.polynomial 84,[30, 607, 25, 68, 52, 593, 572],⟨areaIndex (3,5,7),true,(65779/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 600, 57, 594, 602, 44, 527],⟨areaIndex (4,7,9),true,(117603/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[627, 586, 620, 25, 40, 19, 576],⟨areaIndex (1,4,8),true,(35729/250000)⟩⟩, .regular ⟨.polynomial 22,[66, 588, 602, 26, 5, 59, 56],⟨areaIndex (1,2,7),true,(151349/500000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 589, 597, 60, 603, 23, 57],⟨areaIndex (2,3,7),true,(9281/62500)⟩⟩, .regular ⟨.polynomial 75,[604, 589, 47, 61, 25, 590, 58],⟨areaIndex (2,7,8),true,(20687/125000)⟩⟩,
   .regular ⟨.polynomial 26,[624, 17, 14],⟨areaIndex (0,4,5),true,(517999/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 10, 591],⟨areaIndex (0,5,9),true,(37649/62500)⟩⟩,
   .regular ⟨.polynomial 63,[4, 615, 3],⟨areaIndex (1,2,3),true,(272097/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 11, 608],⟨areaIndex (1,2,4),true,(118841/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(118841/200000)⟩, ⟨areaIndex (1,2,3),true,(272097/500000)⟩, ⟨areaIndex (0,5,9),true,(37649/62500)⟩,
   ⟨areaIndex (0,4,5),true,(517999/1000000)⟩, ⟨areaIndex (2,7,8),true,(20687/125000)⟩, ⟨areaIndex (2,3,7),true,(9281/62500)⟩,
   ⟨areaIndex (1,2,7),true,(151349/500000)⟩, ⟨areaIndex (1,4,8),true,(35729/250000)⟩, ⟨areaIndex (4,7,9),true,(117603/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(65779/250000)⟩, ⟨areaIndex (0,3,7),true,(60919/500000)⟩, ⟨areaIndex (1,8,9),true,(34607/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 85,[59, 20, 19],⟨areaIndex (1,3,5),true,(166693/250000)⟩⟩, .regular ⟨.polynomial 79,[8, 21, 19],⟨areaIndex (1,4,5),true,(291089/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 60, 598],⟨areaIndex (1,5,7),true,(492081/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 14, 597],⟨areaIndex (1,5,9),true,(326553/500000)⟩⟩,
   .regular ⟨.polynomial 91,[9, 71, 13],⟨areaIndex (2,3,5),true,(6083/8000)⟩⟩, .regular ⟨.polynomial 29,[614, 9, 57],⟨areaIndex (2,4,8),true,(81931/200000)⟩⟩,
   .regular ⟨.polynomial 30,[613, 10, 602],⟨areaIndex (2,5,7),true,(43937/125000)⟩⟩, .regular ⟨.polynomial 31,[614, 24, 601],⟨areaIndex (2,5,9),true,(189497/500000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 16, 603],⟨areaIndex (4,5,9),true,(492313/1000000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(507687/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(310503/500000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(272097/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(272097/500000)⟩, ⟨areaIndex (4,5,9),false,(310503/500000)⟩, ⟨areaIndex (2,5,9),false,(507687/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(492313/1000000)⟩, ⟨areaIndex (2,5,9),true,(189497/500000)⟩, ⟨areaIndex (2,5,7),true,(43937/125000)⟩,
   ⟨areaIndex (2,4,8),true,(81931/200000)⟩, ⟨areaIndex (2,3,5),true,(6083/8000)⟩, ⟨areaIndex (1,5,9),true,(326553/500000)⟩,
   ⟨areaIndex (1,5,7),true,(492081/1000000)⟩, ⟨areaIndex (1,4,5),true,(291089/500000)⟩, ⟨areaIndex (1,3,5),true,(166693/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 36,[15],⟨areaIndex (0,2,5),true,(517999/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (3,4,5),false,(1917/8000)⟩⟩,
   .regular ⟨.polynomial 66,[36],⟨areaIndex (2,4,5),false,(434289/500000)⟩⟩, .regular ⟨.polynomial 66,[55],⟨areaIndex (2,3,4),false,(248991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[602, 34, 37, 644, 652, 39, 15],⟨areaIndex (1,3,8),true,(115607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[603, 35, 38, 645, 67, 29, 14],⟨areaIndex (1,7,8),true,(9379/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[604, 36, 39, 646, 28, 621, 27],⟨areaIndex (3,7,8),true,(761/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[68, 615, 73, 40, 43, 623, 622],⟨areaIndex (3,4,8),true,(10297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[603, 25, 637, 26, 655, 651, 44],⟨areaIndex (0,4,7),true,(116691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[604, 26, 638, 27, 69, 47, 35],⟨areaIndex (0,7,8),true,(7691/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[605, 27, 639, 28, 20, 62, 626],⟨areaIndex (4,5,7),true,(142923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[606, 28, 640, 29, 30, 17, 3],⟨areaIndex (4,7,8),true,(76307/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(76307/500000)⟩, ⟨areaIndex (4,5,7),true,(142923/500000)⟩, ⟨areaIndex (0,7,8),true,(7691/50000)⟩,
   ⟨areaIndex (0,4,7),true,(116691/500000)⟩, ⟨areaIndex (3,4,8),true,(10297/100000)⟩, ⟨areaIndex (3,7,8),true,(761/6250)⟩,
   ⟨areaIndex (1,7,8),true,(9379/50000)⟩, ⟨areaIndex (1,3,8),true,(115607/500000)⟩, ⟨areaIndex (2,3,4),false,(248991/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(434289/500000)⟩, ⟨areaIndex (3,4,5),false,(1917/8000)⟩, ⟨areaIndex (0,2,5),true,(517999/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[604, 620, 6, 44, 47, 628, 627],⟨areaIndex (3,4,8),true,(103043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 2, 18, 634, 616, 28],⟨areaIndex (0,4,7),false,(187483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[11, 3, 19, 635, 608, 24],⟨areaIndex (1,4,7),false,(316489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 4, 20, 636, 11, 13],⟨areaIndex (3,4,7),false,(147227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[13, 46, 635, 22, 564, 632],⟨areaIndex (3,5,8),false,(372153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[72, 5, 33, 638, 640, 630, 57],⟨areaIndex (3,7,9),true,(138349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[20, 624, 47, 637, 17, 32],⟨areaIndex (0,5,8),true,(41047/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[21, 625, 48, 638, 19, 27],⟨areaIndex (1,5,8),true,(8773/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[22, 626, 49, 639, 17, 57],⟨areaIndex (2,4,8),false,(32897/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[23, 627, 50, 640, 73, 24],⟨areaIndex (4,5,8),true,(56939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[23, 629, 42, 11, 23],⟨areaIndex (4,5,7),false,(410403/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 631],⟨areaIndex (2,4,5),true,(47029/62500)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(47029/62500)⟩, ⟨areaIndex (4,5,7),false,(410403/1000000)⟩, ⟨areaIndex (4,5,8),true,(56939/250000)⟩,
   ⟨areaIndex (2,4,8),false,(32897/62500)⟩, ⟨areaIndex (1,5,8),true,(8773/40000)⟩, ⟨areaIndex (0,5,8),true,(41047/200000)⟩,
   ⟨areaIndex (3,7,9),true,(138349/1000000)⟩, ⟨areaIndex (3,5,8),false,(372153/1000000)⟩, ⟨areaIndex (3,4,7),false,(147227/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(316489/1000000)⟩, ⟨areaIndex (0,4,7),false,(187483/500000)⟩, ⟨areaIndex (3,4,8),true,(103043/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 40,[46, 51, 6],⟨areaIndex (0,3,9),true,(465117/1000000)⟩⟩, .regular ⟨.polynomial 76,[665, 6, 3],⟨areaIndex (0,4,5),true,(525991/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 51, 632],⟨areaIndex (0,5,9),true,(303923/500000)⟩⟩, .regular ⟨.polynomial 44,[656, 55, 9],⟨areaIndex (1,3,9),true,(220323/500000)⟩⟩,
   .regular ⟨.polynomial 81,[47, 8, 6],⟨areaIndex (1,4,5),true,(589997/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 23, 637],⟨areaIndex (1,5,7),true,(99981/200000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 53, 636],⟨areaIndex (1,5,9),true,(131679/200000)⟩⟩, .regular ⟨.polynomial 86,[48, 36, 52],⟨areaIndex (2,3,5),true,(190777/250000)⟩⟩,
   .regular ⟨.polynomial 88,[49, 48, 25],⟨areaIndex (2,3,8),true,(54469/125000)⟩⟩, .regular ⟨.polynomial 46,[654, 49, 21],⟨areaIndex (2,4,8),true,(41111/100000)⟩⟩,
   .regular ⟨.polynomial 47,[55, 16, 641],⟨areaIndex (3,5,9),true,(98893/200000)⟩⟩, .regular ⟨.polynomial 48,[28, 17, 640],⟨areaIndex (3,8,9),true,(353109/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(353109/1000000)⟩, ⟨areaIndex (3,5,9),true,(98893/200000)⟩, ⟨areaIndex (2,4,8),true,(41111/100000)⟩,
   ⟨areaIndex (2,3,8),true,(54469/125000)⟩, ⟨areaIndex (2,3,5),true,(190777/250000)⟩, ⟨areaIndex (1,5,9),true,(131679/200000)⟩,
   ⟨areaIndex (1,5,7),true,(99981/200000)⟩, ⟨areaIndex (1,4,5),true,(589997/1000000)⟩, ⟨areaIndex (1,3,9),true,(220323/500000)⟩,
   ⟨areaIndex (0,5,9),true,(303923/500000)⟩, ⟨areaIndex (0,4,5),true,(525991/1000000)⟩, ⟨areaIndex (0,3,9),true,(465117/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 82,[25, 56, 643],⟨areaIndex (4,5,9),true,(496449/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 41, 660, 13, 585],⟨areaIndex (2,4,9),true,(132069/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[12, 653, 29, 654, 15],⟨areaIndex (0,3,4),true,(86039/500000)⟩⟩, .regular ⟨.polynomial 89,[10, 654, 63, 655, 16],⟨areaIndex (1,3,4),true,(4467/25000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 653, 2, 656, 41],⟨areaIndex (2,3,4),true,(26493/200000)⟩⟩, .regular ⟨.polynomial 72,[40, 647, 14, 660, 43],⟨areaIndex (0,5,8),true,(51559/250000)⟩⟩,
   .regular ⟨.polynomial 73,[42, 648, 11, 661, 44],⟨areaIndex (1,5,8),true,(110147/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 649, 662, 6, 45],⟨areaIndex (4,5,8),true,(11439/50000)⟩⟩,
   .regular ⟨.polynomial 90,[11, 650, 663, 8, 27],⟨areaIndex (2,8,9),true,(98567/500000)⟩⟩, .regular ⟨.polynomial 87,[15, 668, 652, 58, 14, 62, 593],⟨areaIndex (1,7,9),true,(214851/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[36, 8, 651, 689, 71, 667, 25],⟨areaIndex (0,7,9),true,(52211/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 666, 34, 46, 687, 15, 44],⟨areaIndex (0,3,8),true,(10099/62500)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(10099/62500)⟩, ⟨areaIndex (0,7,9),true,(52211/250000)⟩, ⟨areaIndex (1,7,9),true,(214851/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(98567/500000)⟩, ⟨areaIndex (4,5,8),true,(11439/50000)⟩, ⟨areaIndex (1,5,8),true,(110147/500000)⟩,
   ⟨areaIndex (0,5,8),true,(51559/250000)⟩, ⟨areaIndex (2,3,4),true,(26493/200000)⟩, ⟨areaIndex (1,3,4),true,(4467/25000)⟩,
   ⟨areaIndex (0,3,4),true,(86039/500000)⟩, ⟨areaIndex (2,4,9),true,(132069/1000000)⟩, ⟨areaIndex (4,5,9),true,(496449/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 56,[0, 52, 12, 47, 23, 667, 596],⟨areaIndex (0,8,9),true,(158437/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 54, 664, 49, 678, 25, 597],⟨areaIndex (1,4,7),true,(202199/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 54, 14, 50, 22, 669, 598],⟨areaIndex (1,8,9),true,(176829/500000)⟩⟩, .regular ⟨.polynomial 19,[700, 666, 694, 680, 698, 68, 645],⟨areaIndex (0,3,7),true,(122337/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 673, 56, 667, 675, 41, 600],⟨areaIndex (4,7,9),true,(11887/100000)⟩⟩, .regular ⟨.polynomial 92,[696, 660, 674, 26, 44, 57, 54],⟨areaIndex (0,2,7),true,(5178/15625)⟩⟩,
   .regular ⟨.polynomial 22,[66, 661, 675, 23, 4, 58, 55],⟨areaIndex (1,2,7),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 60,[14, 662, 670, 59, 676, 20, 56],⟨areaIndex (2,3,7),true,(37661/250000)⟩⟩,
   .regular ⟨.polynomial 75,[677, 662, 44, 60, 22, 663, 57],⟨areaIndex (2,7,8),true,(21079/125000)⟩⟩, .regular ⟨.polynomial 93,[3, 5, 1],⟨areaIndex (0,2,3),true,(604373/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[6, 44, 42],⟨areaIndex (0,3,4),false,(24991/62500)⟩⟩, .regular ⟨.polynomial 25,[7, 12, 41],⟨areaIndex (0,3,9),true,(46953/100000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(46953/100000)⟩, ⟨areaIndex (0,3,4),false,(24991/62500)⟩, ⟨areaIndex (0,2,3),true,(604373/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21079/125000)⟩, ⟨areaIndex (2,3,7),true,(37661/250000)⟩, ⟨areaIndex (1,2,7),true,(62197/200000)⟩,
   ⟨areaIndex (0,2,7),true,(5178/15625)⟩, ⟨areaIndex (4,7,9),true,(11887/100000)⟩, ⟨areaIndex (0,3,7),true,(122337/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(176829/500000)⟩, ⟨areaIndex (1,4,7),true,(202199/1000000)⟩, ⟨areaIndex (0,8,9),true,(158437/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 26,[700, 18, 16],⟨areaIndex (0,4,5),true,(33001/62500)⟩⟩, .regular ⟨.polynomial 62,[19, 12, 667],⟨areaIndex (0,5,9),true,(61611/100000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 691, 6],⟨areaIndex (1,2,3),true,(554629/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 13, 684],⟨areaIndex (1,2,4),true,(75773/125000)⟩⟩,
   .regular ⟨.polynomial 95,[693, 49, 48],⟨areaIndex (1,3,4),false,(92679/250000)⟩⟩, .regular ⟨.polynomial 96,[694, 19, 47],⟨areaIndex (1,3,9),true,(2231/5000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 15, 672],⟨areaIndex (1,5,9),true,(83369/125000)⟩⟩, .regular ⟨.polynomial 28,[11, 10, 60],⟨areaIndex (2,3,8),true,(110259/250000)⟩⟩,
   .regular ⟨.polynomial 29,[689, 11, 56],⟨areaIndex (2,4,8),true,(207123/500000)⟩⟩, .regular ⟨.polynomial 30,[688, 12, 677],⟨areaIndex (2,5,7),true,(44329/125000)⟩⟩,
   .regular ⟨.polynomial 31,[689, 25, 676],⟨areaIndex (2,5,9),true,(191567/500000)⟩⟩, .regular ⟨.polynomial 33,[60, 18, 678],⟨areaIndex (4,5,9),true,(124429/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(124429/250000)⟩, ⟨areaIndex (2,5,9),true,(191567/500000)⟩, ⟨areaIndex (2,5,7),true,(44329/125000)⟩,
   ⟨areaIndex (2,4,8),true,(207123/500000)⟩, ⟨areaIndex (2,3,8),true,(110259/250000)⟩, ⟨areaIndex (1,5,9),true,(83369/125000)⟩,
   ⟨areaIndex (1,3,9),true,(2231/5000)⟩, ⟨areaIndex (1,3,4),false,(92679/250000)⟩, ⟨areaIndex (1,2,4),true,(75773/125000)⟩,
   ⟨areaIndex (1,2,3),true,(554629/1000000)⟩, ⟨areaIndex (0,5,9),true,(61611/100000)⟩, ⟨areaIndex (0,4,5),true,(33001/62500)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 34,[0],⟨areaIndex (2,5,9),false,(125571/250000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (1,2,5),true,(554629/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13],⟨areaIndex (0,2,5),true,(33001/62500)⟩⟩, .regular ⟨.polynomial 66,[34],⟨areaIndex (2,4,5),false,(173507/200000)⟩⟩,
   .regular ⟨.polynomial 66,[52],⟨areaIndex (2,3,4),false,(15471/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[1, 33, 696, 8, 13, 3],⟨areaIndex (1,2,8),true,(329817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[5, 684, 33, 697, 3, 16],⟨areaIndex (0,5,8),true,(211839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[6, 685, 34, 698, 5, 12],⟨areaIndex (1,5,8),true,(11309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[7, 686, 35, 699, 56, 8],⟨areaIndex (4,5,8),true,(57869/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(57869/250000)⟩, ⟨areaIndex (1,5,8),true,(11309/50000)⟩, ⟨areaIndex (0,5,8),true,(211839/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(329817/1000000)⟩, ⟨areaIndex (2,3,4),false,(15471/62500)⟩, ⟨areaIndex (2,4,5),false,(173507/200000)⟩,
   ⟨areaIndex (0,2,5),true,(33001/62500)⟩, ⟨areaIndex (1,2,5),true,(554629/1000000)⟩, ⟨areaIndex (2,5,9),false,(125571/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(604373/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33001/62500)⟩, ⟨areaIndex (0,3,4),false,(24991/62500)⟩, ⟨areaIndex (0,3,9),true,(46953/100000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(211839/1000000)⟩, ⟨areaIndex (0,5,9),true,(61611/100000)⟩,
   ⟨areaIndex (0,8,9),true,(158437/500000)⟩, ⟨areaIndex (1,2,3),true,(554629/1000000)⟩, ⟨areaIndex (1,2,7),true,(62197/200000)⟩,
   ⟨areaIndex (1,2,8),true,(329817/1000000)⟩, ⟨areaIndex (1,3,4),false,(92679/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(2231/5000)⟩, ⟨areaIndex (1,5,8),true,(11309/50000)⟩, ⟨areaIndex (2,3,4),false,(15471/62500)⟩,
   ⟨areaIndex (2,3,8),true,(110259/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(47029/62500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(207123/500000)⟩, ⟨areaIndex (2,5,7),true,(44329/125000)⟩,
   ⟨areaIndex (2,5,9),true,(191567/500000)⟩, ⟨areaIndex (4,5,8),true,(57869/250000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmpStage0
