module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(152931/250000)), ((21139/200000),(57397/100000)), ((521547/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((521547/1000000),(881577/1000000)), ((508139/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54431/250000),(752767/1000000)), ((119863/1000000),(19491/31250)), ((177587/1000000),(17069/25000)), ((269103/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(44539/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(208539047813/250000000000)⟩, ⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(376608059061/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(478453/1000000)⟩, ⟨areaIndex (1,5,9),false,(12120322421/12500000000)⟩,
   ⟨areaIndex (1,4,9),false,(211114932931/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(669637573/1000000000)⟩,
   ⟨areaIndex (0,1,4),false,(190535146117/250000000000)⟩, ⟨areaIndex (0,1,3),false,(19530089143/25000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(213440260801/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(79251404857/250000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(22761694461/50000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(521547/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (208539047813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286559739199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (376608059061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (478453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (12120322421/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (211114932931/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (669637573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (190535146117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19530089143/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (213440260801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (79251404857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (22761694461/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (521547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 2 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(2,5,9),(2,3,9)]), ((110889/40000),[(2,5,9)]), ((110889/40000),[(2,3,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((833/1000) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (833/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,4,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 0 3 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 7 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 2 3 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 8 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 0 1 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,5,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 0 1 3 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 3 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,2,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,2,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,2,3,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 7 2 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 3 7 0 1 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 7 1 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 5 0 3 4 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 3 5 7 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,2,9) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 0 2 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 7 2 3 4 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,4,5) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 5 0 3 4 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,4,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,1,7,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,2,4,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,5,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def terms83 : SignedPoly := [((1),[(3,4,7),(2,4,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,3,4)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 2) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   clause83_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 21],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 26, 24],⟨areaIndex (4,5,8),false,(4839/12500)⟩⟩,
   .regular ⟨.polynomial 2,[61, 51, 59, 56, 17],⟨areaIndex (0,2,5),true,(48843/500000)⟩⟩, .regular ⟨.polynomial 3,[62, 34, 0, 48, 16],⟨areaIndex (1,2,5),true,(104127/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 28, 36, 30, 8],⟨areaIndex (3,5,9),true,(68603/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 31, 54, 40, 7],⟨areaIndex (0,3,4),true,(25317/125000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 27, 54, 37, 16],⟨areaIndex (2,4,8),true,(72847/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 38, 56, 3, 14],⟨areaIndex (0,2,5),true,(21233/200000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 34, 57, 49, 15],⟨areaIndex (0,3,5),true,(2711/15625)⟩⟩, .regular ⟨.polynomial 9,[61, 30, 57, 38, 8],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 0, 36, 62, 44, 58, 12],⟨areaIndex (0,3,8),true,(14701/100000)⟩⟩, .regular ⟨.polynomial 11,[42, 67, 60, 55, 3, 48, 24],⟨areaIndex (1,5,7),true,(28461/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(28461/250000)⟩, ⟨areaIndex (0,3,8),true,(14701/100000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2711/15625)⟩, ⟨areaIndex (0,2,5),true,(21233/200000)⟩, ⟨areaIndex (2,4,8),true,(72847/500000)⟩,
   ⟨areaIndex (0,3,4),true,(25317/125000)⟩, ⟨areaIndex (3,5,9),true,(68603/500000)⟩, ⟨areaIndex (1,2,5),true,(104127/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48843/500000)⟩, ⟨areaIndex (4,5,8),false,(4839/12500)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 59, 61, 39, 4, 31, 25],⟨areaIndex (5,7,9),true,(28461/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 3, 34],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[47],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[33, 57, 67, 73, 68, 60, 49],⟨areaIndex (2,7,9),true,(57571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[32, 54, 65, 74, 12, 60, 42],⟨areaIndex (3,4,7),true,(33511/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[33, 55, 66, 75, 10, 60, 14],⟨areaIndex (3,5,7),true,(37283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[34, 56, 67, 76, 9, 59, 42],⟨areaIndex (3,7,8),true,(31583/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[33, 3, 68, 74, 7, 52, 41],⟨areaIndex (4,5,7),true,(168039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[34, 4, 69, 75, 70, 15, 40],⟨areaIndex (4,7,8),true,(100061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[35, 5, 70, 76, 13, 52, 40],⟨areaIndex (5,7,8),true,(119391/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(119391/1000000)⟩, ⟨areaIndex (4,7,8),true,(100061/1000000)⟩, ⟨areaIndex (4,5,7),true,(168039/500000)⟩,
   ⟨areaIndex (3,7,8),true,(31583/250000)⟩, ⟨areaIndex (3,5,7),true,(37283/200000)⟩, ⟨areaIndex (3,4,7),true,(33511/250000)⟩,
   ⟨areaIndex (2,7,9),true,(57571/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (5,7,9),true,(28461/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[34, 45, 14, 72, 80, 61, 12],⟨areaIndex (1,7,8),true,(47749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[35, 46, 15, 73, 10, 27],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 56, 59, 85, 84, 83],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[29, 48, 56, 20, 12, 13],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[30, 49, 57, 21, 60, 52, 23],⟨areaIndex (3,8,9),true,(20061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 5, 57, 59, 60, 22],⟨areaIndex (2,4,7),true,(61417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 6, 58, 60, 62, 25, 1],⟨areaIndex (3,7,9),true,(20107/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 7, 59, 61, 33, 29],⟨areaIndex (4,5,7),false,(136057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[33, 53, 55, 57, 87, 86, 17],⟨areaIndex (0,2,8),true,(19987/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 9, 10, 54, 57, 28, 2],⟨areaIndex (3,8,9),true,(25133/250000)⟩⟩,
   .support 17 ⟨areaIndex (2,5,9), areaIndex (2,3,9), areaIndex (2,3,5), (110889/40000)⟩ [18, 37] ⟨areaIndex (2,5,9),false,(834347/1000000)⟩, .regular ⟨.polynomial 18,[63, 12],⟨areaIndex (2,4,5),true,(699911/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(699911/1000000)⟩, ⟨areaIndex (2,5,9),false,(834347/1000000)⟩, ⟨areaIndex (3,8,9),true,(25133/250000)⟩,
   ⟨areaIndex (0,2,8),true,(19987/62500)⟩, ⟨areaIndex (4,5,7),false,(136057/200000)⟩, ⟨areaIndex (3,7,9),true,(20107/200000)⟩,
   ⟨areaIndex (2,4,7),true,(61417/500000)⟩, ⟨areaIndex (3,8,9),true,(20061/200000)⟩, ⟨areaIndex (0,5,8),true,(60729/500000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (2,5,8),false,(635747/1000000)⟩, ⟨areaIndex (1,7,8),true,(47749/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[84, 8, 57],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩, .regular ⟨.polynomial 20,[77, 74, 18],⟨areaIndex (1,3,4),true,(80011/250000)⟩⟩,
   .regular ⟨.polynomial 21,[78, 13, 17],⟨areaIndex (1,3,8),true,(31483/100000)⟩⟩, .regular ⟨.polynomial 22,[69, 67, 15],⟨areaIndex (2,5,8),true,(305391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 22, 27],⟨areaIndex (2,5,9),true,(160993/500000)⟩⟩, .regular ⟨.polynomial 24,[95, 71, 26, 11, 43],⟨areaIndex (0,2,7),true,(761/8000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 1, 74, 6, 26],⟨areaIndex (2,4,9),true,(28633/200000)⟩⟩, .regular ⟨.polynomial 26,[7, 71, 36, 73, 17],⟨areaIndex (2,4,7),true,(61849/500000)⟩⟩,
   .regular ⟨.polynomial 27,[99, 68, 38, 76, 27],⟨areaIndex (0,3,9),true,(146349/1000000)⟩⟩, .regular ⟨.polynomial 4,[79, 69, 77, 71, 28],⟨areaIndex (3,5,9),true,(53633/250000)⟩⟩,
   .regular ⟨.polynomial 5,[100, 72, 9, 81, 48],⟨areaIndex (0,3,4),true,(206359/1000000)⟩⟩, .regular ⟨.polynomial 6,[101, 68, 95, 11, 57],⟨areaIndex (2,4,8),true,(146403/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(146403/1000000)⟩, ⟨areaIndex (0,3,4),true,(206359/1000000)⟩, ⟨areaIndex (3,5,9),true,(53633/250000)⟩,
   ⟨areaIndex (0,3,9),true,(146349/1000000)⟩, ⟨areaIndex (2,4,7),true,(61849/500000)⟩, ⟨areaIndex (2,4,9),true,(28633/200000)⟩,
   ⟨areaIndex (0,2,7),true,(761/8000)⟩, ⟨areaIndex (2,5,9),true,(160993/500000)⟩, ⟨areaIndex (2,5,8),true,(305391/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(31483/100000)⟩, ⟨areaIndex (1,3,4),true,(80011/250000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[12, 72, 5, 74, 48],⟨areaIndex (2,3,4),true,(125917/1000000)⟩⟩, .regular ⟨.polynomial 29,[34, 75, 12, 83, 51],⟨areaIndex (0,3,5),true,(59993/250000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 71, 13, 10, 52],⟨areaIndex (0,5,8),true,(17109/125000)⟩⟩, .regular ⟨.polynomial 10,[2, 0, 77, 18, 85, 99, 53],⟨areaIndex (0,3,8),true,(165789/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 25, 15, 96, 37, 89, 65],⟨areaIndex (1,5,7),true,(77841/500000)⟩⟩, .regular ⟨.polynomial 31,[77, 97, 10, 93, 85, 90, 36],⟨areaIndex (1,7,9),true,(2501/25000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 39, 101, 88, 9, 84, 19],⟨areaIndex (0,3,7),true,(98577/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 11, 14, 36, 87, 33, 39],⟨areaIndex (4,7,9),true,(140017/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 8, 15, 81, 88, 77, 40],⟨areaIndex (4,8,9),true,(97089/1000000)⟩⟩, .regular ⟨.polynomial 35,[81, 17, 14, 80, 89, 78, 40],⟨areaIndex (5,8,9),true,(16459/100000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 105, 21, 40, 43, 2, 71],⟨areaIndex (5,7,9),true,(39927/250000)⟩⟩, .regular ⟨.polynomial 36,[10, 0, 85, 41, 23, 28, 43],⟨areaIndex (4,7,9),true,(170041/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(170041/1000000)⟩, ⟨areaIndex (5,7,9),true,(39927/250000)⟩, ⟨areaIndex (5,8,9),true,(16459/100000)⟩,
   ⟨areaIndex (4,8,9),true,(97089/1000000)⟩, ⟨areaIndex (4,7,9),true,(140017/1000000)⟩, ⟨areaIndex (0,3,7),true,(98577/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(2501/25000)⟩, ⟨areaIndex (1,5,7),true,(77841/500000)⟩, ⟨areaIndex (0,3,8),true,(165789/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17109/125000)⟩, ⟨areaIndex (0,3,5),true,(59993/250000)⟩, ⟨areaIndex (2,3,4),true,(125917/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[33, 5, 100],⟨areaIndex (0,1,3),true,(38571/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 108, 43],⟨areaIndex (0,2,9),true,(303267/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[110, 11, 83],⟨areaIndex (0,4,5),true,(40359/125000)⟩⟩, .regular ⟨.polynomial 39,[93, 45, 4],⟨areaIndex (2,5,9),true,(7357/20000)⟩⟩,
   .regular ⟨.polynomial 40,[85, 7, 6],⟨areaIndex (4,5,9),true,(354679/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (0,2,5),true,(40359/125000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(874083/1000000)⟩⟩, .regular ⟨.polynomial 16,[31],⟨areaIndex (2,3,4),false,(300089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[84, 108, 13, 41, 6, 111, 100],⟨areaIndex (2,7,9),true,(118031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[83, 15, 116, 42, 19, 110, 23],⟨areaIndex (3,5,7),true,(251761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[84, 16, 117, 43, 18, 31, 36],⟨areaIndex (3,7,8),true,(70021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[83, 2, 118, 29, 8, 35, 6],⟨areaIndex (4,5,7),true,(377757/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(377757/1000000)⟩, ⟨areaIndex (3,7,8),true,(70021/500000)⟩, ⟨areaIndex (3,5,7),true,(251761/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(118031/1000000)⟩, ⟨areaIndex (2,3,4),false,(300089/1000000)⟩, ⟨areaIndex (2,4,5),false,(874083/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(40359/125000)⟩, ⟨areaIndex (4,5,9),true,(354679/1000000)⟩, ⟨areaIndex (2,5,9),true,(7357/20000)⟩,
   ⟨areaIndex (0,4,5),true,(40359/125000)⟩, ⟨areaIndex (0,2,9),true,(303267/1000000)⟩, ⟨areaIndex (0,1,3),true,(38571/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[84, 3, 119, 30, 120, 24, 15],⟨areaIndex (4,7,8),true,(25179/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[85, 4, 120, 31, 22, 33, 15],⟨areaIndex (5,7,8),true,(163253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[84, 95, 23, 122, 47, 111, 21],⟨areaIndex (1,7,8),true,(25847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[85, 96, 24, 123, 9, 8],⟨areaIndex (2,5,8),false,(12517/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[86, 97, 25, 124, 31, 100, 30],⟨areaIndex (3,8,9),true,(113961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[85, 7, 24, 117, 120, 109, 13],⟨areaIndex (2,7,9),true,(59407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[83, 19, 24, 25, 40, 104, 102],⟨areaIndex (3,4,7),true,(74793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 9, 109, 112, 138, 18, 136],⟨areaIndex (0,1,7),true,(24161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 8, 110, 36, 134, 14],⟨areaIndex (0,2,7),true,(101183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 9, 111, 37, 14],⟨areaIndex (4,5,7),false,(131477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 103, 42, 34, 16, 19],⟨areaIndex (0,5,8),true,(147159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 9, 111, 113, 47, 35],⟨areaIndex (2,4,7),true,(393/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(393/3125)⟩, ⟨areaIndex (0,5,8),true,(147159/1000000)⟩, ⟨areaIndex (4,5,7),false,(131477/200000)⟩,
   ⟨areaIndex (0,2,7),true,(101183/1000000)⟩, ⟨areaIndex (0,1,7),true,(24161/200000)⟩, ⟨areaIndex (3,4,7),true,(74793/500000)⟩,
   ⟨areaIndex (2,7,9),true,(59407/500000)⟩, ⟨areaIndex (3,8,9),true,(113961/1000000)⟩, ⟨areaIndex (2,5,8),false,(12517/20000)⟩,
   ⟨areaIndex (1,7,8),true,(25847/250000)⟩, ⟨areaIndex (5,7,8),true,(163253/1000000)⟩, ⟨areaIndex (4,7,8),true,(25179/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 10, 112, 114, 116, 38, 7],⟨areaIndex (3,7,9),true,(57087/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 11, 12, 106, 109, 39, 0],⟨areaIndex (3,8,9),true,(22923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[86, 28, 29, 107, 140, 20, 24],⟨areaIndex (0,2,8),true,(174309/500000)⟩⟩, .regular ⟨.polynomial 18,[115, 14],⟨areaIndex (2,4,5),true,(350283/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 33, 128],⟨areaIndex (0,1,3),true,(156191/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 34, 122],⟨areaIndex (0,2,3),true,(7319/25000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 7, 111],⟨areaIndex (0,4,5),true,(333159/1000000)⟩⟩, .regular ⟨.polynomial 43,[135, 128, 7],⟨areaIndex (1,2,4),true,(3897/12500)⟩⟩,
   .regular ⟨.polynomial 20,[132, 129, 13],⟨areaIndex (1,3,4),true,(167793/500000)⟩⟩, .regular ⟨.polynomial 44,[133, 40, 23],⟨areaIndex (1,3,5),true,(500443/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[134, 19, 23],⟨areaIndex (1,3,8),true,(33643/100000)⟩⟩, .regular ⟨.polynomial 45,[128, 125, 25],⟨areaIndex (2,3,5),true,(437761/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(437761/1000000)⟩, ⟨areaIndex (1,3,8),true,(33643/100000)⟩, ⟨areaIndex (1,3,5),true,(500443/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(167793/500000)⟩, ⟨areaIndex (1,2,4),true,(3897/12500)⟩, ⟨areaIndex (0,4,5),true,(333159/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(7319/25000)⟩, ⟨areaIndex (0,1,3),true,(156191/500000)⟩, ⟨areaIndex (2,4,5),true,(350283/500000)⟩,
   ⟨areaIndex (0,2,8),true,(174309/500000)⟩, ⟨areaIndex (3,8,9),true,(22923/200000)⟩, ⟨areaIndex (3,7,9),true,(57087/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[126, 124, 22],⟨areaIndex (2,5,8),true,(349253/1000000)⟩⟩, .regular ⟨.polynomial 23,[127, 19, 38],⟨areaIndex (2,5,9),true,(185761/500000)⟩⟩,
   .regular ⟨.polynomial 3,[157, 10, 32, 6, 111],⟨areaIndex (1,2,5),true,(47021/250000)⟩⟩, .regular ⟨.polynomial 24,[153, 129, 33, 15, 32],⟨areaIndex (0,2,7),true,(12743/125000)⟩⟩,
   .regular ⟨.polynomial 25,[51, 2, 132, 12, 84],⟨areaIndex (2,4,9),true,(155247/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 129, 53, 131, 25],⟨areaIndex (2,4,7),true,(125857/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 126, 55, 134, 34],⟨areaIndex (0,3,9),true,(154681/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 127, 135, 129, 35],⟨areaIndex (3,5,9),true,(22213/100000)⟩⟩,
   .regular ⟨.polynomial 5,[158, 130, 13, 55, 37],⟨areaIndex (0,3,4),true,(214467/1000000)⟩⟩, .regular ⟨.polynomial 6,[159, 126, 153, 17, 115],⟨areaIndex (2,4,8),true,(146481/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 130, 5, 132, 106],⟨areaIndex (2,3,4),true,(130031/1000000)⟩⟩, .regular ⟨.polynomial 29,[41, 133, 16, 11, 40],⟨areaIndex (0,3,5),true,(269911/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(269911/1000000)⟩, ⟨areaIndex (2,3,4),true,(130031/1000000)⟩, ⟨areaIndex (2,4,8),true,(146481/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(214467/1000000)⟩, ⟨areaIndex (3,5,9),true,(22213/100000)⟩, ⟨areaIndex (0,3,9),true,(154681/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(125857/1000000)⟩, ⟨areaIndex (2,4,9),true,(155247/1000000)⟩, ⟨areaIndex (0,2,7),true,(12743/125000)⟩,
   ⟨areaIndex (1,2,5),true,(47021/250000)⟩, ⟨areaIndex (2,5,9),true,(185761/500000)⟩, ⟨areaIndex (2,5,8),true,(349253/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[42, 129, 17, 11, 41],⟨areaIndex (0,5,8),true,(167471/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 130, 147, 12, 42],⟨areaIndex (1,5,8),true,(5867/40000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 1, 136, 23, 14, 158, 43],⟨areaIndex (0,3,8),true,(36553/200000)⟩⟩, .regular ⟨.polynomial 11,[23, 31, 20, 155, 45, 148, 124],⟨areaIndex (1,5,7),true,(165207/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[136, 156, 11, 152, 144, 149, 44],⟨areaIndex (1,7,9),true,(21151/200000)⟩⟩, .regular ⟨.polynomial 32,[28, 47, 160, 17, 10, 143, 78],⟨areaIndex (0,3,7),true,(55109/500000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 135, 20, 162, 171, 139, 125],⟨areaIndex (1,4,8),true,(47857/500000)⟩⟩, .regular ⟨.polynomial 34,[11, 9, 17, 140, 147, 136, 99],⟨areaIndex (4,8,9),true,(52523/500000)⟩⟩,
   .regular ⟨.polynomial 35,[140, 19, 15, 139, 148, 137, 48],⟨areaIndex (5,8,9),true,(18517/100000)⟩⟩, .regular ⟨.polynomial 12,[29, 164, 26, 39, 51, 57, 130],⟨areaIndex (5,7,9),true,(90541/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 0, 144, 40, 30, 33, 102],⟨areaIndex (4,7,9),true,(47393/250000)⟩⟩, .regular ⟨.polynomial 37,[39, 5, 159],⟨areaIndex (0,1,3),true,(324023/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(324023/1000000)⟩, ⟨areaIndex (4,7,9),true,(47393/250000)⟩, ⟨areaIndex (5,7,9),true,(90541/500000)⟩,
   ⟨areaIndex (5,8,9),true,(18517/100000)⟩, ⟨areaIndex (4,8,9),true,(52523/500000)⟩, ⟨areaIndex (1,4,8),true,(47857/500000)⟩,
   ⟨areaIndex (0,3,7),true,(55109/500000)⟩, ⟨areaIndex (1,7,9),true,(21151/200000)⟩, ⟨areaIndex (1,5,7),true,(165207/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(36553/200000)⟩, ⟨areaIndex (1,5,8),true,(5867/40000)⟩, ⟨areaIndex (0,5,8),true,(167471/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[20, 6, 153],⟨areaIndex (0,2,3),true,(152581/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 168, 43],⟨areaIndex (0,2,9),true,(156879/500000)⟩⟩,
   .regular ⟨.polynomial 13,[170, 13, 143],⟨areaIndex (0,4,5),true,(353471/1000000)⟩⟩, .regular ⟨.polynomial 49,[163, 11, 53],⟨areaIndex (1,3,5),true,(31873/62500)⟩⟩,
   .regular ⟨.polynomial 50,[9, 14, 145],⟨areaIndex (1,4,5),true,(335389/1000000)⟩⟩, .regular ⟨.polynomial 39,[155, 47, 7],⟨areaIndex (2,5,9),true,(6139/15625)⟩⟩,
   .regular ⟨.polynomial 40,[147, 10, 9],⟨areaIndex (4,5,9),true,(23951/62500)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(353471/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (2,4,5),false,(869969/1000000)⟩⟩, .regular ⟨.polynomial 16,[41],⟨areaIndex (2,3,4),false,(149717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[146, 170, 16, 50, 8, 173, 162],⟨areaIndex (2,7,9),true,(1491/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[145, 18, 178, 51, 23, 7, 27],⟨areaIndex (3,5,7),true,(269651/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(269651/1000000)⟩, ⟨areaIndex (2,7,9),true,(1491/12500)⟩, ⟨areaIndex (2,3,4),false,(149717/500000)⟩,
   ⟨areaIndex (2,4,5),false,(869969/1000000)⟩, ⟨areaIndex (0,2,5),true,(353471/1000000)⟩, ⟨areaIndex (4,5,9),true,(23951/62500)⟩,
   ⟨areaIndex (2,5,9),true,(6139/15625)⟩, ⟨areaIndex (1,4,5),true,(335389/1000000)⟩, ⟨areaIndex (1,3,5),true,(31873/62500)⟩,
   ⟨areaIndex (0,4,5),true,(353471/1000000)⟩, ⟨areaIndex (0,2,9),true,(156879/500000)⟩, ⟨areaIndex (0,2,3),true,(152581/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[146, 19, 179, 52, 21, 37, 46],⟨areaIndex (3,7,8),true,(156183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[145, 2, 180, 33, 10, 45, 6],⟨areaIndex (4,5,7),true,(404353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[146, 3, 181, 34, 182, 28, 18],⟨areaIndex (4,7,8),true,(6371/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[147, 4, 182, 35, 26, 38, 18],⟨areaIndex (5,7,8),true,(19443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[146, 157, 27, 184, 56, 173, 24],⟨areaIndex (1,7,8),true,(104987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[147, 158, 28, 185, 16, 30, 41],⟨areaIndex (2,3,8),true,(93953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[148, 159, 29, 186, 10, 9],⟨areaIndex (2,5,8),false,(123811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[149, 160, 30, 187, 36, 163, 35],⟨areaIndex (3,8,9),true,(11587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[148, 8, 28, 180, 183, 172, 14],⟨areaIndex (2,7,9),true,(121167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[146, 23, 28, 29, 48, 167, 165],⟨areaIndex (3,4,7),true,(15859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[126, 10, 172, 175, 201, 22, 199],⟨areaIndex (0,1,7),true,(122799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 9, 173, 41, 197, 15],⟨areaIndex (0,2,7),true,(106889/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(106889/1000000)⟩, ⟨areaIndex (0,1,7),true,(122799/1000000)⟩, ⟨areaIndex (3,4,7),true,(15859/100000)⟩,
   ⟨areaIndex (2,7,9),true,(121167/1000000)⟩, ⟨areaIndex (3,8,9),true,(11587/100000)⟩, ⟨areaIndex (2,5,8),false,(123811/200000)⟩,
   ⟨areaIndex (2,3,8),true,(93953/500000)⟩, ⟨areaIndex (1,7,8),true,(104987/1000000)⟩, ⟨areaIndex (5,7,8),true,(19443/100000)⟩,
   ⟨areaIndex (4,7,8),true,(6371/62500)⟩, ⟨areaIndex (4,5,7),true,(404353/1000000)⟩, ⟨areaIndex (3,7,8),true,(156183/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 10, 174, 42, 15],⟨areaIndex (4,5,7),false,(81389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[16, 166, 48, 39, 17, 22],⟨areaIndex (0,5,8),true,(22461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[17, 167, 49, 40, 47, 21],⟨areaIndex (1,5,8),true,(154749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 11, 175, 177, 51, 9],⟨areaIndex (2,3,7),true,(93993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 12, 176, 178, 60, 42],⟨areaIndex (2,4,7),true,(127251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 13, 177, 179, 181, 45, 9],⟨areaIndex (3,7,9),true,(57917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 14, 15, 171, 174, 46, 0],⟨areaIndex (3,8,9),true,(116477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[151, 34, 35, 172, 205, 23, 29],⟨areaIndex (0,2,8),true,(72977/200000)⟩⟩,
   .regular ⟨.polynomial 18,[180, 17],⟨areaIndex (2,4,5),true,(350893/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 39, 193],⟨areaIndex (0,1,3),true,(326017/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 40, 6],⟨areaIndex (0,2,3),true,(3111/10000)⟩⟩, .regular ⟨.polynomial 19,[203, 9, 176],⟨areaIndex (0,4,5),true,(45711/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(45711/125000)⟩, ⟨areaIndex (0,2,3),true,(3111/10000)⟩, ⟨areaIndex (0,1,3),true,(326017/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350893/500000)⟩, ⟨areaIndex (0,2,8),true,(72977/200000)⟩, ⟨areaIndex (3,8,9),true,(116477/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57917/500000)⟩, ⟨areaIndex (2,4,7),true,(127251/1000000)⟩, ⟨areaIndex (2,3,7),true,(93993/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(154749/1000000)⟩, ⟨areaIndex (0,5,8),true,(22461/125000)⟩, ⟨areaIndex (4,5,7),false,(81389/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[200, 193, 7],⟨areaIndex (1,2,4),true,(313251/1000000)⟩⟩, .regular ⟨.polynomial 20,[197, 194, 15],⟨areaIndex (1,3,4),true,(34459/100000)⟩⟩,
   .regular ⟨.polynomial 44,[198, 46, 26],⟨areaIndex (1,3,5),true,(263929/500000)⟩⟩, .regular ⟨.polynomial 21,[199, 22, 26],⟨areaIndex (1,3,8),true,(35417/100000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 13, 181],⟨areaIndex (1,4,5),true,(343463/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 191, 29],⟨areaIndex (2,3,5),true,(114161/250000)⟩⟩,
   .regular ⟨.polynomial 22,[192, 190, 26],⟨areaIndex (2,5,8),true,(38043/100000)⟩⟩, .regular ⟨.polynomial 23,[193, 22, 45],⟨areaIndex (2,5,9),true,(395249/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[223, 11, 36, 7, 177],⟨areaIndex (1,2,5),true,(12477/62500)⟩⟩, .regular ⟨.polynomial 52,[37, 193, 13, 195, 26],⟨areaIndex (0,2,7),true,(107917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 2, 198, 13, 150],⟨areaIndex (2,4,9),true,(40451/250000)⟩⟩, .regular ⟨.polynomial 53,[5, 195, 29, 197, 28],⟨areaIndex (2,3,7),true,(9683/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(9683/100000)⟩, ⟨areaIndex (2,4,9),true,(40451/250000)⟩, ⟨areaIndex (0,2,7),true,(107917/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12477/62500)⟩, ⟨areaIndex (2,5,9),true,(395249/1000000)⟩, ⟨areaIndex (2,5,8),true,(38043/100000)⟩,
   ⟨areaIndex (2,3,5),true,(114161/250000)⟩, ⟨areaIndex (1,4,5),true,(343463/1000000)⟩, ⟨areaIndex (1,3,8),true,(35417/100000)⟩,
   ⟨areaIndex (1,3,5),true,(263929/500000)⟩, ⟨areaIndex (1,3,4),true,(34459/100000)⟩, ⟨areaIndex (1,2,4),true,(313251/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[15, 196, 62, 198, 29],⟨areaIndex (2,4,7),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 193, 64, 201, 39],⟨areaIndex (0,3,9),true,(163233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 194, 202, 196, 40],⟨areaIndex (3,5,9),true,(714/3125)⟩⟩, .regular ⟨.polynomial 5,[225, 197, 15, 64, 42],⟨areaIndex (0,3,4),true,(110959/500000)⟩⟩,
   .regular ⟨.polynomial 6,[226, 193, 220, 19, 182],⟨areaIndex (2,4,8),true,(36657/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 197, 6, 199, 173],⟨areaIndex (2,3,4),true,(3309/25000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 200, 18, 12, 45],⟨areaIndex (0,3,5),true,(305307/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 196, 19, 12, 46],⟨areaIndex (0,5,8),true,(98849/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 197, 15, 13, 47],⟨areaIndex (1,5,8),true,(85767/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 1, 203, 25, 15, 225, 48],⟨areaIndex (0,3,8),true,(24489/125000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 35, 22, 222, 50, 215, 191],⟨areaIndex (1,5,7),true,(173621/1000000)⟩⟩, .regular ⟨.polynomial 31,[203, 223, 12, 219, 211, 216, 49],⟨areaIndex (1,7,9),true,(108023/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(108023/1000000)⟩, ⟨areaIndex (1,5,7),true,(173621/1000000)⟩, ⟨areaIndex (0,3,8),true,(24489/125000)⟩,
   ⟨areaIndex (1,5,8),true,(85767/500000)⟩, ⟨areaIndex (0,5,8),true,(98849/500000)⟩, ⟨areaIndex (0,3,5),true,(305307/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(3309/25000)⟩, ⟨areaIndex (2,4,8),true,(36657/250000)⟩, ⟨areaIndex (0,3,4),true,(110959/500000)⟩,
   ⟨areaIndex (3,5,9),true,(714/3125)⟩, ⟨areaIndex (0,3,9),true,(163233/1000000)⟩, ⟨areaIndex (2,4,7),true,(63717/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[30, 52, 227, 18, 10, 210, 145],⟨areaIndex (0,3,7),true,(118167/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 202, 22, 229, 238, 206, 192],⟨areaIndex (1,4,8),true,(100051/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 9, 18, 207, 214, 203, 166],⟨areaIndex (4,8,9),true,(109443/1000000)⟩⟩, .regular ⟨.polynomial 35,[207, 20, 16, 206, 215, 204, 53],⟨areaIndex (5,8,9),true,(98647/500000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 231, 28, 43, 56, 65, 197],⟨areaIndex (5,7,9),true,(12519/62500)⟩⟩, .regular ⟨.polynomial 36,[11, 0, 211, 44, 32, 35, 169],⟨areaIndex (4,7,9),true,(39281/200000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 5, 226],⟨areaIndex (0,1,3),true,(166983/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 6, 19],⟨areaIndex (0,2,3),true,(161457/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 235, 47],⟨areaIndex (0,2,9),true,(80521/250000)⟩⟩, .regular ⟨.polynomial 13,[237, 13, 210],⟨areaIndex (0,4,5),true,(191849/500000)⟩⟩,
   .regular ⟨.polynomial 49,[230, 11, 58],⟨areaIndex (1,3,5),true,(33517/62500)⟩⟩, .regular ⟨.polynomial 50,[9, 14, 212],⟨areaIndex (1,4,5),true,(72917/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(72917/200000)⟩, ⟨areaIndex (1,3,5),true,(33517/62500)⟩, ⟨areaIndex (0,4,5),true,(191849/500000)⟩,
   ⟨areaIndex (0,2,9),true,(80521/250000)⟩, ⟨areaIndex (0,2,3),true,(161457/500000)⟩, ⟨areaIndex (0,1,3),true,(166983/500000)⟩,
   ⟨areaIndex (4,7,9),true,(39281/200000)⟩, ⟨areaIndex (5,7,9),true,(12519/62500)⟩, ⟨areaIndex (5,8,9),true,(98647/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109443/1000000)⟩, ⟨areaIndex (1,4,8),true,(100051/1000000)⟩, ⟨areaIndex (0,3,7),true,(118167/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[24, 222, 60],⟨areaIndex (2,3,5),true,(459481/1000000)⟩⟩, .regular ⟨.polynomial 39,[223, 52, 8],⟨areaIndex (2,5,9),true,(414471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[215, 11, 10],⟨areaIndex (4,5,9),true,(399737/1000000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,2,5),true,(191849/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (3,4,5),false,(540519/1000000)⟩⟩, .regular ⟨.polynomial 16,[23],⟨areaIndex (2,4,5),false,(21691/25000)⟩⟩,
   .regular ⟨.polynomial 16,[45],⟨areaIndex (2,3,4),false,(149107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[213, 19, 246, 56, 24, 8, 28],⟨areaIndex (3,5,7),true,(283619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[214, 20, 247, 57, 22, 40, 49],⟨areaIndex (3,7,8),true,(81151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[213, 60, 248, 35, 11, 48, 6],⟨areaIndex (4,5,7),true,(428817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[214, 61, 249, 36, 250, 29, 19],⟨areaIndex (4,7,8),true,(102743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[215, 62, 250, 37, 27, 40, 19],⟨areaIndex (5,7,8),true,(44381/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(44381/200000)⟩, ⟨areaIndex (4,7,8),true,(102743/1000000)⟩, ⟨areaIndex (4,5,7),true,(428817/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(81151/500000)⟩, ⟨areaIndex (3,5,7),true,(283619/1000000)⟩, ⟨areaIndex (2,3,4),false,(149107/500000)⟩,
   ⟨areaIndex (2,4,5),false,(21691/25000)⟩, ⟨areaIndex (3,4,5),false,(540519/1000000)⟩, ⟨areaIndex (0,2,5),true,(191849/500000)⟩,
   ⟨areaIndex (4,5,9),true,(399737/1000000)⟩, ⟨areaIndex (2,5,9),true,(414471/1000000)⟩, ⟨areaIndex (2,3,5),true,(459481/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 225, 28, 252, 61, 241, 25],⟨areaIndex (1,7,8),true,(53117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[215, 226, 29, 253, 17, 31, 12],⟨areaIndex (2,3,8),true,(24301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[216, 227, 30, 254, 10, 8],⟨areaIndex (2,5,8),false,(613661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[217, 228, 31, 255, 37, 231, 36],⟨areaIndex (3,8,9),true,(14707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[216, 8, 29, 248, 251, 240, 14],⟨areaIndex (2,7,9),true,(123193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[214, 24, 29, 30, 51, 235, 233],⟨areaIndex (3,4,7),true,(82847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[194, 10, 240, 42, 269, 23, 267],⟨areaIndex (0,1,7),true,(124081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 241, 42, 12, 14],⟨areaIndex (3,4,7),false,(362827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 10, 242, 43, 14],⟨areaIndex (4,5,7),false,(323603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 234, 50, 40, 17, 23],⟨areaIndex (0,5,8),true,(41873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[16, 235, 51, 41, 49, 22],⟨areaIndex (1,5,8),true,(36251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 11, 243, 245, 19, 63],⟨areaIndex (0,2,7),true,(113447/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(113447/1000000)⟩, ⟨areaIndex (1,5,8),true,(36251/200000)⟩, ⟨areaIndex (0,5,8),true,(41873/200000)⟩,
   ⟨areaIndex (4,5,7),false,(323603/500000)⟩, ⟨areaIndex (3,4,7),false,(362827/1000000)⟩, ⟨areaIndex (0,1,7),true,(124081/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(82847/500000)⟩, ⟨areaIndex (2,7,9),true,(123193/1000000)⟩, ⟨areaIndex (3,8,9),true,(14707/125000)⟩,
   ⟨areaIndex (2,5,8),false,(613661/1000000)⟩, ⟨areaIndex (2,3,8),true,(24301/125000)⟩, ⟨areaIndex (1,7,8),true,(53117/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 12, 244, 246, 23, 10],⟨areaIndex (2,3,7),true,(12387/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 13, 245, 247, 64, 44],⟨areaIndex (2,4,7),true,(2009/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 14, 246, 248, 250, 47, 10],⟨areaIndex (3,7,9),true,(29317/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 15, 16, 240, 243, 48, 0],⟨areaIndex (3,8,9),true,(58997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[220, 36, 37, 241, 274, 24, 31],⟨areaIndex (0,2,8),true,(5896/15625)⟩⟩, .regular ⟨.polynomial 18,[249, 18],⟨areaIndex (2,4,5),true,(702593/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 41, 262],⟨areaIndex (0,1,3),true,(20953/62500)⟩⟩, .regular ⟨.polynomial 42,[7, 42, 6],⟨areaIndex (0,2,3),true,(33071/100000)⟩⟩,
   .regular ⟨.polynomial 19,[272, 10, 245],⟨areaIndex (0,4,5),true,(79073/200000)⟩⟩, .regular ⟨.polynomial 43,[269, 262, 7],⟨areaIndex (1,2,4),true,(19661/62500)⟩⟩,
   .regular ⟨.polynomial 20,[266, 263, 16],⟨areaIndex (1,3,4),true,(175847/500000)⟩⟩, .regular ⟨.polynomial 44,[267, 48, 27],⟨areaIndex (1,3,5),true,(3439/6250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(3439/6250)⟩, ⟨areaIndex (1,3,4),true,(175847/500000)⟩, ⟨areaIndex (1,2,4),true,(19661/62500)⟩,
   ⟨areaIndex (0,4,5),true,(79073/200000)⟩, ⟨areaIndex (0,2,3),true,(33071/100000)⟩, ⟨areaIndex (0,1,3),true,(20953/62500)⟩,
   ⟨areaIndex (2,4,5),true,(702593/1000000)⟩, ⟨areaIndex (0,2,8),true,(5896/15625)⟩, ⟨areaIndex (3,8,9),true,(58997/500000)⟩,
   ⟨areaIndex (3,7,9),true,(29317/250000)⟩, ⟨areaIndex (2,4,7),true,(2009/15625)⟩, ⟨areaIndex (2,3,7),true,(12387/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[268, 23, 27],⟨areaIndex (1,3,8),true,(5649/15625)⟩⟩, .regular ⟨.polynomial 51,[47, 14, 250],⟨areaIndex (1,4,5),true,(187153/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 260, 30],⟨areaIndex (2,3,5),true,(95143/200000)⟩⟩, .regular ⟨.polynomial 22,[261, 259, 27],⟨areaIndex (2,5,8),true,(81581/200000)⟩⟩,
   .regular ⟨.polynomial 23,[262, 23, 47],⟨areaIndex (2,5,9),true,(416497/1000000)⟩⟩, .regular ⟨.polynomial 3,[292, 11, 37, 7, 246],⟨areaIndex (1,2,5),true,(105517/500000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 262, 13, 264, 27],⟨areaIndex (0,2,7),true,(23067/200000)⟩⟩, .regular ⟨.polynomial 25,[61, 2, 267, 13, 219],⟨areaIndex (2,4,9),true,(33417/200000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 264, 30, 266, 29],⟨areaIndex (2,3,7),true,(25389/250000)⟩⟩, .regular ⟨.polynomial 26,[15, 265, 64, 267, 30],⟨areaIndex (2,4,7),true,(64349/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 262, 66, 270, 39],⟨areaIndex (0,3,9),true,(8617/50000)⟩⟩, .regular ⟨.polynomial 55,[285, 263, 12, 271, 40],⟨areaIndex (1,3,9),true,(3467/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3467/25000)⟩, ⟨areaIndex (0,3,9),true,(8617/50000)⟩, ⟨areaIndex (2,4,7),true,(64349/500000)⟩,
   ⟨areaIndex (2,3,7),true,(25389/250000)⟩, ⟨areaIndex (2,4,9),true,(33417/200000)⟩, ⟨areaIndex (0,2,7),true,(23067/200000)⟩,
   ⟨areaIndex (1,2,5),true,(105517/500000)⟩, ⟨areaIndex (2,5,9),true,(416497/1000000)⟩, ⟨areaIndex (2,5,8),true,(81581/200000)⟩,
   ⟨areaIndex (2,3,5),true,(95143/200000)⟩, ⟨areaIndex (1,4,5),true,(187153/500000)⟩, ⟨areaIndex (1,3,8),true,(5649/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 4,[9, 264, 272, 266, 41],⟨areaIndex (3,5,9),true,(117681/500000)⟩⟩, .regular ⟨.polynomial 5,[295, 267, 16, 67, 43],⟨areaIndex (0,3,4),true,(228023/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[296, 263, 290, 20, 252],⟨areaIndex (2,4,8),true,(36681/250000)⟩⟩, .regular ⟨.polynomial 28,[21, 267, 7, 269, 243],⟨areaIndex (2,3,4),true,(16777/125000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 270, 19, 13, 46],⟨areaIndex (0,3,5),true,(68031/200000)⟩⟩, .regular ⟨.polynomial 30,[49, 266, 20, 13, 47],⟨areaIndex (0,5,8),true,(227001/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 267, 16, 14, 48],⟨areaIndex (1,5,8),true,(198593/1000000)⟩⟩, .regular ⟨.polynomial 56,[287, 45, 284, 47, 35],⟨areaIndex (1,5,7),true,(182611/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 2, 274, 27, 17, 296, 50],⟨areaIndex (0,3,8),true,(41489/200000)⟩⟩, .regular ⟨.polynomial 31,[273, 293, 13, 289, 281, 286, 50],⟨areaIndex (1,7,9),true,(110111/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 280, 290, 54, 69, 16, 234],⟨areaIndex (0,1,7),true,(63661/500000)⟩⟩, .regular ⟨.polynomial 58,[70, 19, 50, 55, 2, 281, 235],⟨areaIndex (0,7,8),true,(179983/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(179983/1000000)⟩, ⟨areaIndex (0,1,7),true,(63661/500000)⟩, ⟨areaIndex (1,7,9),true,(110111/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(41489/200000)⟩, ⟨areaIndex (1,5,7),true,(182611/1000000)⟩, ⟨areaIndex (1,5,8),true,(198593/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(227001/1000000)⟩, ⟨areaIndex (0,3,5),true,(68031/200000)⟩, ⟨areaIndex (2,3,4),true,(16777/125000)⟩,
   ⟨areaIndex (2,4,8),true,(36681/250000)⟩, ⟨areaIndex (0,3,4),true,(228023/1000000)⟩, ⟨areaIndex (3,5,9),true,(117681/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[33, 56, 299, 21, 13, 282, 217],⟨areaIndex (0,3,7),true,(31541/250000)⟩⟩, .regular ⟨.polynomial 47,[30, 274, 25, 301, 310, 278, 264],⟨areaIndex (1,4,8),true,(3231/31250)⟩⟩,
   .regular ⟨.polynomial 34,[13, 11, 21, 279, 286, 275, 238],⟨areaIndex (4,8,9),true,(22723/200000)⟩⟩, .regular ⟨.polynomial 35,[279, 23, 19, 278, 287, 276, 56],⟨areaIndex (5,8,9),true,(208317/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 303, 31, 47, 60, 70, 269],⟨areaIndex (5,7,9),true,(4297/20000)⟩⟩, .regular ⟨.polynomial 37,[6, 4, 297],⟨areaIndex (0,1,3),true,(173243/500000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 5, 21],⟨areaIndex (0,2,3),true,(68611/200000)⟩⟩, .regular ⟨.polynomial 59,[24, 7, 287],⟨areaIndex (0,2,8),true,(194159/500000)⟩⟩,
   .regular ⟨.polynomial 13,[308, 14, 281],⟨areaIndex (0,4,5),true,(413001/1000000)⟩⟩, .regular ⟨.polynomial 49,[301, 13, 61],⟨areaIndex (1,3,5),true,(55923/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 15, 283],⟨areaIndex (1,4,5),true,(78997/200000)⟩⟩, .regular ⟨.polynomial 54,[26, 293, 63],⟨areaIndex (2,3,5),true,(19127/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(19127/40000)⟩, ⟨areaIndex (1,4,5),true,(78997/200000)⟩, ⟨areaIndex (1,3,5),true,(55923/100000)⟩,
   ⟨areaIndex (0,4,5),true,(413001/1000000)⟩, ⟨areaIndex (0,2,8),true,(194159/500000)⟩, ⟨areaIndex (0,2,3),true,(68611/200000)⟩,
   ⟨areaIndex (0,1,3),true,(173243/500000)⟩, ⟨areaIndex (5,7,9),true,(4297/20000)⟩, ⟨areaIndex (5,8,9),true,(208317/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(22723/200000)⟩, ⟨areaIndex (1,4,8),true,(3231/31250)⟩, ⟨areaIndex (0,3,7),true,(31541/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[294, 55, 7],⟨areaIndex (2,5,9),true,(431043/1000000)⟩⟩, .regular ⟨.polynomial 40,[286, 10, 9],⟨areaIndex (4,5,9),true,(103733/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,2,5),true,(413001/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (3,4,5),false,(20873/40000)⟩⟩,
   .regular ⟨.polynomial 16,[24],⟨areaIndex (2,4,5),false,(108223/125000)⟩⟩, .regular ⟨.polynomial 16,[47],⟨areaIndex (2,3,4),false,(297407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[284, 20, 317, 19, 25, 8, 29],⟨areaIndex (3,5,7),true,(74393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[285, 21, 318, 20, 22, 42, 51],⟨areaIndex (3,7,8),true,(83263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[284, 63, 319, 37, 11, 50, 6],⟨areaIndex (4,5,7),true,(14129/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[285, 64, 320, 38, 321, 30, 18],⟨areaIndex (4,7,8),true,(829/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[286, 65, 321, 39, 28, 42, 18],⟨areaIndex (5,7,8),true,(238379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[285, 296, 29, 323, 17, 48, 13],⟨areaIndex (1,3,8),true,(373509/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(373509/1000000)⟩, ⟨areaIndex (5,7,8),true,(238379/1000000)⟩, ⟨areaIndex (4,7,8),true,(829/8000)⟩,
   ⟨areaIndex (4,5,7),true,(14129/31250)⟩, ⟨areaIndex (3,7,8),true,(83263/500000)⟩, ⟨areaIndex (3,5,7),true,(74393/250000)⟩,
   ⟨areaIndex (2,3,4),false,(297407/1000000)⟩, ⟨areaIndex (2,4,5),false,(108223/125000)⟩, ⟨areaIndex (3,4,5),false,(20873/40000)⟩,
   ⟨areaIndex (0,2,5),true,(413001/1000000)⟩, ⟨areaIndex (4,5,9),true,(103733/250000)⟩, ⟨areaIndex (2,5,9),true,(431043/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[286, 297, 30, 324, 25, 313, 28],⟨areaIndex (1,7,8),true,(53927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[287, 298, 31, 325, 18, 33, 13],⟨areaIndex (2,3,8),true,(100237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[288, 299, 32, 326, 11, 9],⟨areaIndex (2,5,8),false,(304369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[289, 300, 33, 327, 40, 303, 38],⟨areaIndex (3,8,9),true,(119573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[288, 9, 32, 320, 323, 312, 15],⟨areaIndex (2,7,9),true,(499/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[286, 24, 31, 33, 54, 307, 305],⟨areaIndex (3,4,7),true,(171443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 312, 44, 12, 14],⟨areaIndex (3,4,7),false,(348577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 10, 313, 45, 14],⟨areaIndex (4,5,7),false,(322043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 305, 52, 41, 17, 23],⟨areaIndex (0,5,8),true,(7467/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[16, 306, 53, 42, 51, 22],⟨areaIndex (1,5,8),true,(208761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 307, 54, 43, 329, 292, 291],⟨areaIndex (1,8,9),false,(796511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 12, 315, 317, 20, 27],⟨areaIndex (0,2,7),true,(122421/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(122421/1000000)⟩, ⟨areaIndex (1,8,9),false,(796511/1000000)⟩, ⟨areaIndex (1,5,8),true,(208761/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7467/31250)⟩, ⟨areaIndex (4,5,7),false,(322043/500000)⟩, ⟨areaIndex (3,4,7),false,(348577/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(171443/1000000)⟩, ⟨areaIndex (2,7,9),true,(499/4000)⟩, ⟨areaIndex (3,8,9),true,(119573/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(304369/500000)⟩, ⟨areaIndex (2,3,8),true,(100237/500000)⟩, ⟨areaIndex (1,7,8),true,(53927/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 13, 316, 318, 24, 10],⟨areaIndex (2,3,7),true,(324/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 14, 317, 319, 67, 46],⟨areaIndex (2,4,7),true,(64877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 15, 318, 320, 274, 313],⟨areaIndex (3,5,7),false,(486491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 16, 319, 321, 323, 50, 11],⟨areaIndex (3,7,9),true,(118809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 17, 18, 313, 316, 51, 0],⟨areaIndex (3,8,9),true,(11963/100000)⟩⟩, .regular ⟨.polynomial 18,[321, 19],⟨areaIndex (2,4,5),true,(28139/40000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 41, 5],⟨areaIndex (0,2,3),true,(70453/200000)⟩⟩, .regular ⟨.polynomial 60,[7, 43, 323],⟨areaIndex (0,2,8),true,(98851/250000)⟩⟩,
   .regular ⟨.polynomial 19,[344, 11, 317],⟨areaIndex (0,4,5),true,(26559/62500)⟩⟩, .regular ⟨.polynomial 43,[341, 334, 7],⟨areaIndex (1,2,4),true,(157877/500000)⟩⟩,
   .regular ⟨.polynomial 61,[342, 21, 326],⟨areaIndex (1,2,8),true,(146927/500000)⟩⟩, .regular ⟨.polynomial 20,[339, 336, 17],⟨areaIndex (1,3,4),true,(357443/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(357443/1000000)⟩, ⟨areaIndex (1,2,8),true,(146927/500000)⟩, ⟨areaIndex (1,2,4),true,(157877/500000)⟩,
   ⟨areaIndex (0,4,5),true,(26559/62500)⟩, ⟨areaIndex (0,2,8),true,(98851/250000)⟩, ⟨areaIndex (0,2,3),true,(70453/200000)⟩,
   ⟨areaIndex (2,4,5),true,(28139/40000)⟩, ⟨areaIndex (3,8,9),true,(11963/100000)⟩, ⟨areaIndex (3,7,9),true,(118809/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(486491/1000000)⟩, ⟨areaIndex (2,4,7),true,(64877/500000)⟩, ⟨areaIndex (2,3,7),true,(324/3125)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[340, 52, 29],⟨areaIndex (1,3,5),true,(573183/1000000)⟩⟩, .regular ⟨.polynomial 51,[47, 15, 322],⟨areaIndex (1,4,5),true,(405153/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 332, 31],⟨areaIndex (2,3,5),true,(123563/250000)⟩⟩, .regular ⟨.polynomial 22,[333, 331, 28],⟨areaIndex (2,5,8),true,(424379/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[334, 23, 47],⟨areaIndex (2,5,9),true,(2163/5000)⟩⟩, .regular ⟨.polynomial 62,[6, 65, 348, 29, 18],⟨areaIndex (1,2,3),true,(94773/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[365, 12, 39, 8, 319],⟨areaIndex (1,2,5),true,(44427/200000)⟩⟩, .regular ⟨.polynomial 52,[40, 335, 11, 337, 28],⟨areaIndex (0,2,7),true,(7719/62500)⟩⟩,
   .regular ⟨.polynomial 25,[64, 3, 340, 14, 292],⟨areaIndex (2,4,9),true,(171269/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 337, 31, 339, 30],⟨areaIndex (2,3,7),true,(13267/125000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 338, 67, 340, 31],⟨areaIndex (2,4,7),true,(129889/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 335, 69, 343, 41],⟨areaIndex (0,3,9),true,(181457/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(181457/1000000)⟩, ⟨areaIndex (2,4,7),true,(129889/1000000)⟩, ⟨areaIndex (2,3,7),true,(13267/125000)⟩,
   ⟨areaIndex (2,4,9),true,(171269/1000000)⟩, ⟨areaIndex (0,2,7),true,(7719/62500)⟩, ⟨areaIndex (1,2,5),true,(44427/200000)⟩,
   ⟨areaIndex (1,2,3),true,(94773/1000000)⟩, ⟨areaIndex (2,5,9),true,(2163/5000)⟩, ⟨areaIndex (2,5,8),true,(424379/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(123563/250000)⟩, ⟨areaIndex (1,4,5),true,(405153/1000000)⟩, ⟨areaIndex (1,3,5),true,(573183/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[6, 336, 12, 344, 42],⟨areaIndex (1,3,9),true,(141409/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 337, 345, 339, 43],⟨areaIndex (3,5,9),true,(120899/500000)⟩⟩,
   .regular ⟨.polynomial 6,[368, 335, 362, 20, 324],⟨areaIndex (2,4,8),true,(14683/100000)⟩⟩, .regular ⟨.polynomial 28,[21, 339, 6, 341, 315],⟨areaIndex (2,3,4),true,(67857/500000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 342, 19, 13, 47],⟨areaIndex (0,3,5),true,(187839/500000)⟩⟩, .regular ⟨.polynomial 30,[50, 338, 20, 13, 48],⟨areaIndex (0,5,8),true,(252657/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 339, 16, 14, 49],⟨areaIndex (1,5,8),true,(222453/1000000)⟩⟩, .regular ⟨.polynomial 56,[359, 46, 356, 48, 36],⟨areaIndex (1,5,7),true,(200019/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 2, 346, 24, 17, 368, 51],⟨areaIndex (0,3,8),true,(44023/200000)⟩⟩, .regular ⟨.polynomial 63,[7, 365, 16, 361, 353, 1, 305],⟨areaIndex (1,7,9),true,(28197/250000)⟩⟩,
   .regular ⟨.polynomial 57,[64, 352, 362, 55, 69, 15, 306],⟨areaIndex (0,1,7),true,(68417/500000)⟩⟩, .regular ⟨.polynomial 58,[70, 19, 51, 56, 2, 353, 307],⟨areaIndex (0,7,8),true,(4951/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4951/25000)⟩, ⟨areaIndex (0,1,7),true,(68417/500000)⟩, ⟨areaIndex (1,7,9),true,(28197/250000)⟩,
   ⟨areaIndex (0,3,8),true,(44023/200000)⟩, ⟨areaIndex (1,5,7),true,(200019/1000000)⟩, ⟨areaIndex (1,5,8),true,(222453/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(252657/1000000)⟩, ⟨areaIndex (0,3,5),true,(187839/500000)⟩, ⟨areaIndex (2,3,4),true,(67857/500000)⟩,
   ⟨areaIndex (2,4,8),true,(14683/100000)⟩, ⟨areaIndex (3,5,9),true,(120899/500000)⟩, ⟨areaIndex (1,3,9),true,(141409/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[32, 57, 371, 21, 12, 354, 289],⟨areaIndex (0,3,7),true,(134127/1000000)⟩⟩, .regular ⟨.polynomial 64,[23, 0, 28, 365, 382, 43, 34],⟨areaIndex (0,1,4),true,(22571/100000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 15, 21, 44, 358, 53, 310],⟨areaIndex (4,7,9),true,(25593/125000)⟩⟩, .regular ⟨.polynomial 47,[69, 348, 26, 375, 384, 352, 338],⟨areaIndex (1,4,8),true,(26751/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 13, 23, 353, 360, 349, 312],⟨areaIndex (4,8,9),true,(117037/1000000)⟩⟩, .regular ⟨.polynomial 35,[353, 25, 20, 352, 361, 350, 59],⟨areaIndex (5,8,9),true,(107671/500000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 377, 33, 49, 63, 3, 343],⟨areaIndex (5,7,9),true,(115131/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 6, 371],⟨areaIndex (0,1,3),true,(363961/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 7, 22],⟨areaIndex (0,2,3),true,(363767/1000000)⟩⟩, .regular ⟨.polynomial 59,[25, 9, 361],⟨areaIndex (0,2,8),true,(25909/62500)⟩⟩,
   .regular ⟨.polynomial 13,[382, 16, 355],⟨areaIndex (0,4,5),true,(438657/1000000)⟩⟩, .regular ⟨.polynomial 49,[375, 15, 64],⟨areaIndex (1,3,5),true,(590591/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(590591/1000000)⟩, ⟨areaIndex (0,4,5),true,(438657/1000000)⟩, ⟨areaIndex (0,2,8),true,(25909/62500)⟩,
   ⟨areaIndex (0,2,3),true,(363767/1000000)⟩, ⟨areaIndex (0,1,3),true,(363961/1000000)⟩, ⟨areaIndex (5,7,9),true,(115131/500000)⟩,
   ⟨areaIndex (5,8,9),true,(107671/500000)⟩, ⟨areaIndex (4,8,9),true,(117037/1000000)⟩, ⟨areaIndex (1,4,8),true,(26751/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25593/125000)⟩, ⟨areaIndex (0,1,4),true,(22571/100000)⟩, ⟨areaIndex (0,3,7),true,(134127/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[8, 17, 357],⟨areaIndex (1,4,5),true,(422457/1000000)⟩⟩, .regular ⟨.polynomial 54,[27, 367, 66],⟨areaIndex (2,3,5),true,(124177/250000)⟩⟩,
   .regular ⟨.polynomial 39,[368, 57, 7],⟨areaIndex (2,5,9),true,(112003/250000)⟩⟩, .regular ⟨.polynomial 40,[360, 10, 9],⟨areaIndex (4,5,9),true,(425379/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,2,5),true,(438657/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (3,4,5),false,(125823/250000)⟩⟩,
   .regular ⟨.polynomial 16,[26],⟨areaIndex (2,4,5),false,(432143/500000)⟩⟩, .regular ⟨.polynomial 16,[49],⟨areaIndex (2,3,4),false,(11861/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[358, 22, 391, 21, 27, 8, 30],⟨areaIndex (3,5,7),true,(78197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[359, 23, 392, 22, 24, 69, 52],⟨areaIndex (3,7,8),true,(171813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[358, 65, 393, 38, 11, 52, 6],⟨areaIndex (4,5,7),true,(58129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[359, 66, 394, 39, 395, 32, 18],⟨areaIndex (4,7,8),true,(104491/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104491/1000000)⟩, ⟨areaIndex (4,5,7),true,(58129/125000)⟩, ⟨areaIndex (3,7,8),true,(171813/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(78197/250000)⟩, ⟨areaIndex (2,3,4),false,(11861/40000)⟩, ⟨areaIndex (2,4,5),false,(432143/500000)⟩,
   ⟨areaIndex (3,4,5),false,(125823/250000)⟩, ⟨areaIndex (0,2,5),true,(438657/1000000)⟩, ⟨areaIndex (4,5,9),true,(425379/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(112003/250000)⟩, ⟨areaIndex (2,3,5),true,(124177/250000)⟩, ⟨areaIndex (1,4,5),true,(422457/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[360, 67, 395, 40, 30, 44, 18],⟨areaIndex (5,7,8),true,(250061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[359, 370, 31, 397, 17, 49, 13],⟨areaIndex (1,3,8),true,(386169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[360, 371, 32, 398, 27, 387, 30],⟨areaIndex (1,7,8),true,(111081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[361, 372, 33, 399, 18, 35, 13],⟨areaIndex (2,3,8),true,(51579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[362, 373, 34, 400, 11, 9],⟨areaIndex (2,5,8),false,(151131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[363, 374, 35, 401, 41, 377, 39],⟨areaIndex (3,8,9),true,(121437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[362, 9, 34, 394, 397, 386, 15],⟨areaIndex (2,7,9),true,(126343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[360, 24, 33, 35, 55, 381, 379],⟨areaIndex (3,4,7),true,(88717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 386, 45, 12, 14],⟨areaIndex (3,4,7),false,(67577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 378, 53, 42, 16, 22],⟨areaIndex (0,5,8),true,(65647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[15, 379, 54, 43, 51, 21],⟨areaIndex (1,5,8),true,(46267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[16, 380, 55, 44, 402, 365, 364],⟨areaIndex (1,8,9),false,(396913/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(396913/500000)⟩, ⟨areaIndex (1,5,8),true,(46267/200000)⟩, ⟨areaIndex (0,5,8),true,(65647/250000)⟩,
   ⟨areaIndex (3,4,7),false,(67577/200000)⟩, ⟨areaIndex (3,4,7),true,(88717/500000)⟩, ⟨areaIndex (2,7,9),true,(126343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(121437/1000000)⟩, ⟨areaIndex (2,5,8),false,(151131/250000)⟩, ⟨areaIndex (2,3,8),true,(51579/250000)⟩,
   ⟨areaIndex (1,7,8),true,(111081/1000000)⟩, ⟨areaIndex (1,3,8),true,(386169/1000000)⟩, ⟨areaIndex (5,7,8),true,(250061/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 11, 388, 390, 19, 26],⟨areaIndex (0,2,7),true,(16407/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 389, 391, 23, 9],⟨areaIndex (2,3,7),true,(108153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 390, 392, 68, 47],⟨areaIndex (2,4,7),true,(13081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[10, 14, 391, 393, 347, 386],⟨areaIndex (3,5,7),false,(60607/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 15, 392, 394, 396, 50, 10],⟨areaIndex (3,7,9),true,(24053/200000)⟩⟩, .regular ⟨.polynomial 18,[393, 17],⟨areaIndex (2,4,5),true,(704341/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 41, 4],⟨areaIndex (0,2,3),true,(11673/31250)⟩⟩, .regular ⟨.polynomial 60,[6, 43, 395],⟨areaIndex (0,2,8),true,(52787/125000)⟩⟩,
   .regular ⟨.polynomial 19,[416, 10, 389],⟨areaIndex (0,4,5),true,(112147/250000)⟩⟩, .regular ⟨.polynomial 43,[413, 406, 6],⟨areaIndex (1,2,4),true,(31681/100000)⟩⟩,
   .regular ⟨.polynomial 61,[414, 19, 398],⟨areaIndex (1,2,8),true,(297081/1000000)⟩⟩, .regular ⟨.polynomial 20,[411, 408, 15],⟨areaIndex (1,3,4),true,(181717/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(181717/500000)⟩, ⟨areaIndex (1,2,8),true,(297081/1000000)⟩, ⟨areaIndex (1,2,4),true,(31681/100000)⟩,
   ⟨areaIndex (0,4,5),true,(112147/250000)⟩, ⟨areaIndex (0,2,8),true,(52787/125000)⟩, ⟨areaIndex (0,2,3),true,(11673/31250)⟩,
   ⟨areaIndex (2,4,5),true,(704341/1000000)⟩, ⟨areaIndex (3,7,9),true,(24053/200000)⟩, ⟨areaIndex (3,5,7),false,(60607/125000)⟩,
   ⟨areaIndex (2,4,7),true,(13081/100000)⟩, ⟨areaIndex (2,3,7),true,(108153/1000000)⟩, ⟨areaIndex (0,2,7),true,(16407/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[412, 52, 27],⟨areaIndex (1,3,5),true,(605807/1000000)⟩⟩, .regular ⟨.polynomial 51,[45, 14, 394],⟨areaIndex (1,4,5),true,(431339/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 404, 29],⟨areaIndex (2,3,5),true,(513941/1000000)⟩⟩, .regular ⟨.polynomial 22,[405, 403, 26],⟨areaIndex (2,5,8),true,(436061/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[406, 21, 45],⟨areaIndex (2,5,9),true,(89921/200000)⟩⟩, .regular ⟨.polynomial 62,[6, 64, 420, 27, 17],⟨areaIndex (1,2,3),true,(49081/500000)⟩⟩,
   .regular ⟨.polynomial 3,[437, 12, 37, 8, 391],⟨areaIndex (1,2,5),true,(231941/1000000)⟩⟩, .regular ⟨.polynomial 52,[38, 407, 11, 409, 26],⟨areaIndex (0,2,7),true,(132449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[64, 3, 412, 14, 364],⟨areaIndex (2,4,9),true,(4387/25000)⟩⟩, .regular ⟨.polynomial 53,[6, 409, 29, 411, 28],⟨areaIndex (2,3,7),true,(27701/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 410, 67, 412, 29],⟨areaIndex (2,4,7),true,(2046/15625)⟩⟩, .regular ⟨.polynomial 65,[51, 409, 66, 11, 391],⟨areaIndex (0,3,4),true,(120221/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(120221/500000)⟩, ⟨areaIndex (2,4,7),true,(2046/15625)⟩, ⟨areaIndex (2,3,7),true,(27701/250000)⟩,
   ⟨areaIndex (2,4,9),true,(4387/25000)⟩, ⟨areaIndex (0,2,7),true,(132449/1000000)⟩, ⟨areaIndex (1,2,5),true,(231941/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(49081/500000)⟩, ⟨areaIndex (2,5,9),true,(89921/200000)⟩, ⟨areaIndex (2,5,8),true,(436061/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(513941/1000000)⟩, ⟨areaIndex (1,4,5),true,(431339/1000000)⟩, ⟨areaIndex (1,3,5),true,(605807/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[17, 408, 0, 416, 40],⟨areaIndex (0,3,9),true,(192563/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 409, 13, 417, 41],⟨areaIndex (1,3,9),true,(144771/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 410, 418, 412, 42],⟨areaIndex (3,5,9),true,(62173/250000)⟩⟩, .regular ⟨.polynomial 66,[61, 413, 18, 15, 394],⟨areaIndex (0,3,4),true,(64091/250000)⟩⟩,
   .regular ⟨.polynomial 6,[442, 409, 436, 22, 398],⟨areaIndex (2,4,8),true,(73467/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 413, 8, 415, 389],⟨areaIndex (2,3,4),true,(137219/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 416, 21, 15, 47],⟨areaIndex (0,3,5),true,(12761/31250)⟩⟩, .regular ⟨.polynomial 67,[50, 44, 22, 421, 48],⟨areaIndex (0,5,7),true,(28429/100000)⟩⟩,
   .regular ⟨.polynomial 30,[51, 413, 23, 16, 49],⟨areaIndex (0,5,8),true,(34191/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 414, 19, 17, 50],⟨areaIndex (1,5,8),true,(121291/500000)⟩⟩,
   .regular ⟨.polynomial 56,[434, 47, 431, 49, 37],⟨areaIndex (1,5,7),true,(26761/125000)⟩⟩, .regular ⟨.polynomial 68,[22, 442, 8, 72, 9, 3, 400],⟨areaIndex (0,3,7),true,(67823/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(67823/500000)⟩, ⟨areaIndex (1,5,7),true,(26761/125000)⟩, ⟨areaIndex (1,5,8),true,(121291/500000)⟩,
   ⟨areaIndex (0,5,8),true,(34191/125000)⟩, ⟨areaIndex (0,5,7),true,(28429/100000)⟩, ⟨areaIndex (0,3,5),true,(12761/31250)⟩,
   ⟨areaIndex (2,3,4),true,(137219/1000000)⟩, ⟨areaIndex (2,4,8),true,(73467/500000)⟩, ⟨areaIndex (0,3,4),true,(64091/250000)⟩,
   ⟨areaIndex (3,5,9),true,(62173/250000)⟩, ⟨areaIndex (1,3,9),true,(144771/1000000)⟩, ⟨areaIndex (0,3,9),true,(192563/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 10,[6, 3, 422, 28, 21, 444, 53],⟨areaIndex (0,3,8),true,(235049/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 441, 20, 437, 429, 2, 381],⟨areaIndex (1,7,9),true,(58843/500000)⟩⟩,
   .regular ⟨.polynomial 57,[66, 428, 438, 57, 2, 19, 382],⟨areaIndex (0,1,7),true,(36791/250000)⟩⟩, .regular ⟨.polynomial 69,[11, 429, 43, 58, 3, 33, 383],⟨areaIndex (0,4,7),true,(27353/100000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 24, 54, 59, 3, 430, 384],⟨areaIndex (0,7,8),true,(27111/125000)⟩⟩, .regular ⟨.polynomial 32,[36, 60, 448, 26, 16, 431, 366],⟨areaIndex (0,3,7),true,(141979/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 0, 33, 442, 459, 46, 38],⟨areaIndex (0,1,4),true,(15399/62500)⟩⟩, .regular ⟨.polynomial 33,[16, 20, 26, 47, 435, 56, 387],⟨areaIndex (4,7,9),true,(107897/500000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 425, 31, 452, 461, 429, 415],⟨areaIndex (1,4,8),true,(112297/1000000)⟩⟩, .regular ⟨.polynomial 70,[74, 430, 40, 426, 18, 57, 41],⟨areaIndex (4,8,9),true,(120829/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[430, 30, 25, 429, 438, 427, 62],⟨areaIndex (5,8,9),true,(220967/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 454, 38, 52, 66, 3, 420],⟨areaIndex (5,7,9),true,(245967/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(245967/1000000)⟩, ⟨areaIndex (5,8,9),true,(220967/1000000)⟩, ⟨areaIndex (4,8,9),true,(120829/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112297/1000000)⟩, ⟨areaIndex (4,7,9),true,(107897/500000)⟩, ⟨areaIndex (0,1,4),true,(15399/62500)⟩,
   ⟨areaIndex (0,3,7),true,(141979/1000000)⟩, ⟨areaIndex (0,7,8),true,(27111/125000)⟩, ⟨areaIndex (0,4,7),true,(27353/100000)⟩,
   ⟨areaIndex (0,1,7),true,(36791/250000)⟩, ⟨areaIndex (1,7,9),true,(58843/500000)⟩, ⟨areaIndex (0,3,8),true,(235049/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 37,[9, 6, 448],⟨areaIndex (0,1,3),true,(382143/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 7, 27],⟨areaIndex (0,2,3),true,(24077/62500)⟩⟩,
   .regular ⟨.polynomial 71,[30, 10, 27],⟨areaIndex (0,2,4),true,(536923/1000000)⟩⟩, .regular ⟨.polynomial 59,[31, 10, 439],⟨areaIndex (0,2,8),true,(442337/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[460, 19, 433],⟨areaIndex (0,4,5),true,(57441/125000)⟩⟩, .regular ⟨.polynomial 49,[453, 18, 68],⟨areaIndex (1,3,5),true,(154969/250000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 20, 435],⟨areaIndex (1,4,5),true,(447879/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 445, 70],⟨areaIndex (2,3,5),true,(32287/62500)⟩⟩,
   .regular ⟨.polynomial 39,[446, 61, 8],⟨areaIndex (2,5,9),true,(46531/100000)⟩⟩, .regular ⟨.polynomial 40,[438, 11, 10],⟨areaIndex (4,5,9),true,(108699/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,2,5),true,(57441/125000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (3,4,5),false,(30213/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(30213/62500)⟩, ⟨areaIndex (0,2,5),true,(57441/125000)⟩, ⟨areaIndex (4,5,9),true,(108699/250000)⟩,
   ⟨areaIndex (2,5,9),true,(46531/100000)⟩, ⟨areaIndex (2,3,5),true,(32287/62500)⟩, ⟨areaIndex (1,4,5),true,(447879/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(154969/250000)⟩, ⟨areaIndex (0,4,5),true,(57441/125000)⟩, ⟨areaIndex (0,2,8),true,(442337/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(536923/1000000)⟩, ⟨areaIndex (0,2,3),true,(24077/62500)⟩, ⟨areaIndex (0,1,3),true,(382143/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 16,[30],⟨areaIndex (2,4,5),false,(862781/1000000)⟩⟩, .regular ⟨.polynomial 16,[55],⟨areaIndex (2,3,4),false,(295659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[436, 24, 469, 23, 31, 8, 35],⟨areaIndex (3,5,7),true,(164151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[437, 25, 470, 24, 26, 73, 69],⟨areaIndex (3,7,8),true,(17817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[436, 69, 471, 44, 11, 58, 6],⟨areaIndex (4,5,7),true,(475419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[437, 70, 472, 45, 473, 36, 19],⟨areaIndex (4,7,8),true,(52769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[438, 71, 473, 46, 33, 50, 19],⟨areaIndex (5,7,8),true,(259359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[437, 448, 34, 475, 18, 55, 13],⟨areaIndex (1,3,8),true,(396413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[438, 449, 35, 476, 29, 465, 33],⟨areaIndex (1,7,8),true,(22801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[439, 450, 36, 477, 19, 39, 13],⟨areaIndex (2,3,8),true,(212417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[440, 451, 37, 478, 19, 64],⟨areaIndex (2,4,8),true,(148777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[441, 452, 38, 479, 12, 10],⟨areaIndex (2,5,8),false,(300439/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(300439/500000)⟩, ⟨areaIndex (2,4,8),true,(148777/1000000)⟩, ⟨areaIndex (2,3,8),true,(212417/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22801/200000)⟩, ⟨areaIndex (1,3,8),true,(396413/1000000)⟩, ⟨areaIndex (5,7,8),true,(259359/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52769/500000)⟩, ⟨areaIndex (4,5,7),true,(475419/1000000)⟩, ⟨areaIndex (3,7,8),true,(17817/100000)⟩,
   ⟨areaIndex (3,5,7),true,(164151/500000)⟩, ⟨areaIndex (2,3,4),false,(295659/1000000)⟩, ⟨areaIndex (2,4,5),false,(862781/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[442, 453, 39, 480, 47, 456, 45],⟨areaIndex (3,8,9),true,(61797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[441, 10, 38, 473, 476, 465, 16],⟨areaIndex (2,7,9),true,(3999/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[439, 26, 36, 39, 62, 460, 458],⟨areaIndex (3,4,7),true,(11511/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 465, 52, 13, 15],⟨areaIndex (3,4,7),false,(163923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 457, 60, 5, 17, 23],⟨areaIndex (0,5,8),true,(35223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[16, 458, 61, 6, 58, 22],⟨areaIndex (1,5,8),true,(50273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 459, 62, 7, 481, 444, 443],⟨areaIndex (1,8,9),false,(49489/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 12, 467, 469, 20, 27],⟨areaIndex (0,2,7),true,(2181/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 13, 468, 470, 24, 10],⟨areaIndex (2,3,7),true,(112831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 14, 469, 471, 75, 10],⟨areaIndex (2,4,7),true,(3301/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[10, 15, 470, 472, 426, 465],⟨areaIndex (3,5,7),false,(483423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 16, 471, 473, 475, 56, 10],⟨areaIndex (3,7,9),true,(15229/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15229/125000)⟩, ⟨areaIndex (3,5,7),false,(483423/1000000)⟩, ⟨areaIndex (2,4,7),true,(3301/25000)⟩,
   ⟨areaIndex (2,3,7),true,(112831/1000000)⟩, ⟨areaIndex (0,2,7),true,(2181/15625)⟩, ⟨areaIndex (1,8,9),false,(49489/62500)⟩,
   ⟨areaIndex (1,5,8),true,(50273/200000)⟩, ⟨areaIndex (0,5,8),true,(35223/125000)⟩, ⟨areaIndex (3,4,7),false,(163923/500000)⟩,
   ⟨areaIndex (3,4,7),true,(11511/62500)⟩, ⟨areaIndex (2,7,9),true,(3999/31250)⟩, ⟨areaIndex (3,8,9),true,(61797/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[472, 18],⟨areaIndex (2,4,5),true,(176347/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 43, 4],⟨areaIndex (0,2,3),true,(197197/500000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 45, 474],⟨areaIndex (0,2,8),true,(7023/15625)⟩⟩, .regular ⟨.polynomial 72,[7, 494, 13],⟨areaIndex (0,2,9),true,(45069/125000)⟩⟩,
   .regular ⟨.polynomial 19,[496, 11, 469],⟨areaIndex (0,4,5),true,(58473/125000)⟩⟩, .regular ⟨.polynomial 43,[493, 486, 7],⟨areaIndex (1,2,4),true,(7951/25000)⟩⟩,
   .regular ⟨.polynomial 61,[494, 21, 478],⟨areaIndex (1,2,8),true,(60001/200000)⟩⟩, .regular ⟨.polynomial 20,[491, 488, 16],⟨areaIndex (1,3,4),true,(5784/15625)⟩⟩,
   .regular ⟨.polynomial 44,[492, 57, 29],⟨areaIndex (1,3,5),true,(63539/100000)⟩⟩, .regular ⟨.polynomial 51,[48, 15, 474],⟨areaIndex (1,4,5),true,(228331/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 484, 31],⟨areaIndex (2,3,5),true,(534133/1000000)⟩⟩, .regular ⟨.polynomial 22,[485, 483, 28],⟨areaIndex (2,5,8),true,(445359/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(445359/1000000)⟩, ⟨areaIndex (2,3,5),true,(534133/1000000)⟩, ⟨areaIndex (1,4,5),true,(228331/500000)⟩,
   ⟨areaIndex (1,3,5),true,(63539/100000)⟩, ⟨areaIndex (1,3,4),true,(5784/15625)⟩, ⟨areaIndex (1,2,8),true,(60001/200000)⟩,
   ⟨areaIndex (1,2,4),true,(7951/25000)⟩, ⟨areaIndex (0,4,5),true,(58473/125000)⟩, ⟨areaIndex (0,2,9),true,(45069/125000)⟩,
   ⟨areaIndex (0,2,8),true,(7023/15625)⟩, ⟨areaIndex (0,2,3),true,(197197/500000)⟩, ⟨areaIndex (2,4,5),true,(176347/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[486, 22, 48],⟨areaIndex (2,5,9),true,(93387/200000)⟩⟩, .regular ⟨.polynomial 62,[6, 71, 500, 29, 18],⟨areaIndex (1,2,3),true,(101409/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[517, 13, 39, 8, 471],⟨areaIndex (1,2,5),true,(240193/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 487, 12, 489, 27],⟨areaIndex (0,2,7),true,(140689/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 3, 492, 15, 444],⟨areaIndex (2,4,9),true,(44963/250000)⟩⟩, .regular ⟨.polynomial 53,[6, 489, 31, 491, 29],⟨areaIndex (2,3,7),true,(57773/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 490, 31, 492, 30],⟨areaIndex (2,4,7),true,(66101/500000)⟩⟩, .regular ⟨.polynomial 65,[54, 489, 72, 11, 471],⟨areaIndex (0,3,4),true,(260339/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 488, 0, 496, 42],⟨areaIndex (0,3,9),true,(205947/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 489, 13, 497, 43],⟨areaIndex (1,3,9),true,(148337/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 490, 498, 492, 44],⟨areaIndex (3,5,9),true,(63943/250000)⟩⟩, .regular ⟨.polynomial 66,[64, 493, 18, 15, 474],⟨areaIndex (0,3,4),true,(137199/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(137199/500000)⟩, ⟨areaIndex (3,5,9),true,(63943/250000)⟩, ⟨areaIndex (1,3,9),true,(148337/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(205947/1000000)⟩, ⟨areaIndex (0,3,4),true,(260339/1000000)⟩, ⟨areaIndex (2,4,7),true,(66101/500000)⟩,
   ⟨areaIndex (2,3,7),true,(57773/500000)⟩, ⟨areaIndex (2,4,9),true,(44963/250000)⟩, ⟨areaIndex (0,2,7),true,(140689/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(240193/1000000)⟩, ⟨areaIndex (1,2,3),true,(101409/1000000)⟩, ⟨areaIndex (2,5,9),true,(93387/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 28,[23, 492, 7, 494, 468],⟨areaIndex (2,3,4),true,(69399/500000)⟩⟩, .regular ⟨.polynomial 29,[50, 495, 20, 14, 48],⟨areaIndex (0,3,5),true,(109549/250000)⟩⟩,
   .regular ⟨.polynomial 67,[51, 45, 21, 500, 49],⟨areaIndex (0,5,7),true,(303637/1000000)⟩⟩, .regular ⟨.polynomial 30,[52, 492, 22, 15, 50],⟨areaIndex (0,5,8),true,(145499/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 493, 18, 16, 51],⟨areaIndex (1,5,8),true,(52323/200000)⟩⟩, .regular ⟨.polynomial 56,[513, 48, 510, 50, 37],⟨areaIndex (1,5,7),true,(227991/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 521, 7, 75, 8, 3, 479],⟨areaIndex (0,3,7),true,(146213/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 3, 501, 28, 20, 523, 54],⟨areaIndex (0,3,8),true,(49947/200000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 520, 19, 516, 508, 2, 460],⟨areaIndex (1,7,9),true,(30657/250000)⟩⟩, .regular ⟨.polynomial 57,[68, 507, 517, 58, 2, 18, 461],⟨areaIndex (0,1,7),true,(78637/500000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 508, 43, 59, 3, 33, 462],⟨areaIndex (0,4,7),true,(11833/40000)⟩⟩, .regular ⟨.polynomial 58,[4, 23, 55, 60, 3, 509, 463],⟨areaIndex (0,7,8),true,(59021/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(59021/250000)⟩, ⟨areaIndex (0,4,7),true,(11833/40000)⟩, ⟨areaIndex (0,1,7),true,(78637/500000)⟩,
   ⟨areaIndex (1,7,9),true,(30657/250000)⟩, ⟨areaIndex (0,3,8),true,(49947/200000)⟩, ⟨areaIndex (0,3,7),true,(146213/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(227991/1000000)⟩, ⟨areaIndex (1,5,8),true,(52323/200000)⟩, ⟨areaIndex (0,5,8),true,(145499/500000)⟩,
   ⟨areaIndex (0,5,7),true,(303637/1000000)⟩, ⟨areaIndex (0,3,5),true,(109549/250000)⟩, ⟨areaIndex (2,3,4),true,(69399/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 32,[36, 61, 527, 25, 15, 510, 445],⟨areaIndex (0,3,7),true,(149593/1000000)⟩⟩, .regular ⟨.polynomial 64,[27, 0, 32, 521, 538, 46, 38],⟨areaIndex (0,1,4),true,(133367/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 19, 25, 47, 514, 57, 466],⟨areaIndex (4,7,9),true,(227497/1000000)⟩⟩, .regular ⟨.polynomial 47,[74, 504, 30, 531, 540, 508, 494],⟨areaIndex (1,4,8),true,(3667/31250)⟩⟩,
   .regular ⟨.polynomial 73,[65, 78, 27, 532, 36, 505, 493],⟨areaIndex (2,4,8),true,(75261/500000)⟩⟩, .regular ⟨.polynomial 70,[77, 510, 41, 506, 18, 59, 42],⟨areaIndex (4,8,9),true,(25319/200000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 78, 510, 516, 518, 61, 43],⟨areaIndex (2,4,9),true,(44993/250000)⟩⟩, .regular ⟨.polynomial 35,[511, 31, 0, 510, 519, 508, 65],⟨areaIndex (5,8,9),true,(7061/31250)⟩⟩,
   .regular ⟨.polynomial 12,[43, 535, 39, 54, 69, 5, 501],⟨areaIndex (5,7,9),true,(2609/10000)⟩⟩, .regular ⟨.polynomial 37,[11, 8, 529],⟨areaIndex (0,1,3),true,(399867/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 9, 28],⟨areaIndex (0,2,3),true,(101457/250000)⟩⟩, .regular ⟨.polynomial 71,[31, 12, 28],⟨areaIndex (0,2,4),true,(142179/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(142179/250000)⟩, ⟨areaIndex (0,2,3),true,(101457/250000)⟩, ⟨areaIndex (0,1,3),true,(399867/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(2609/10000)⟩, ⟨areaIndex (5,8,9),true,(7061/31250)⟩, ⟨areaIndex (2,4,9),true,(44993/250000)⟩,
   ⟨areaIndex (4,8,9),true,(25319/200000)⟩, ⟨areaIndex (2,4,8),true,(75261/500000)⟩, ⟨areaIndex (1,4,8),true,(3667/31250)⟩,
   ⟨areaIndex (4,7,9),true,(227497/1000000)⟩, ⟨areaIndex (0,1,4),true,(133367/500000)⟩, ⟨areaIndex (0,3,7),true,(149593/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 59,[32, 12, 520],⟨areaIndex (0,2,8),true,(469773/1000000)⟩⟩, .regular ⟨.polynomial 13,[541, 21, 514],⟨areaIndex (0,4,5),true,(238499/500000)⟩⟩,
   .regular ⟨.polynomial 49,[534, 20, 71],⟨areaIndex (1,3,5),true,(649293/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 22, 516],⟨areaIndex (1,4,5),true,(471959/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 526, 73],⟨areaIndex (2,3,5),true,(33553/62500)⟩⟩, .regular ⟨.polynomial 39,[527, 63, 8],⟨areaIndex (2,5,9),true,(120467/250000)⟩⟩,
   .regular ⟨.polynomial 40,[519, 12, 10],⟨areaIndex (4,5,9),true,(445547/1000000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,2,5),true,(238499/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (3,4,5),false,(28947/62500)⟩⟩, .regular ⟨.polynomial 16,[32],⟨areaIndex (2,4,5),false,(430601/500000)⟩⟩,
   .regular ⟨.polynomial 16,[57],⟨areaIndex (2,3,4),false,(73653/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[517, 26, 550, 25, 33, 8, 36],⟨areaIndex (3,5,7),true,(343831/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(343831/1000000)⟩, ⟨areaIndex (2,3,4),false,(73653/250000)⟩, ⟨areaIndex (2,4,5),false,(430601/500000)⟩,
   ⟨areaIndex (3,4,5),false,(28947/62500)⟩, ⟨areaIndex (0,2,5),true,(238499/500000)⟩, ⟨areaIndex (4,5,9),true,(445547/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(120467/250000)⟩, ⟨areaIndex (2,3,5),true,(33553/62500)⟩, ⟨areaIndex (1,4,5),true,(471959/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(649293/1000000)⟩, ⟨areaIndex (0,4,5),true,(238499/500000)⟩, ⟨areaIndex (0,2,8),true,(469773/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[516, 70, 551, 44, 10, 59, 5],⟨areaIndex (4,5,7),true,(243083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[517, 71, 552, 45, 553, 20, 19],⟨areaIndex (4,7,8),true,(53759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[518, 72, 553, 46, 34, 50, 18],⟨areaIndex (5,7,8),true,(267347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[517, 528, 35, 555, 17, 55, 12],⟨areaIndex (1,3,8),true,(407189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[518, 529, 36, 556, 30, 545, 34],⟨areaIndex (1,7,8),true,(116883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[519, 530, 37, 557, 18, 40, 12],⟨areaIndex (2,3,8),true,(109257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[520, 531, 38, 558, 18, 65],⟨areaIndex (2,4,8),true,(152713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[521, 532, 39, 559, 11, 9],⟨areaIndex (2,5,8),false,(597583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[522, 533, 40, 560, 31, 77, 8],⟨areaIndex (3,7,8),true,(46461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[523, 534, 41, 561, 48, 537, 46],⟨areaIndex (3,8,9),true,(126047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[522, 10, 40, 554, 557, 546, 16],⟨areaIndex (2,7,9),true,(129523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[520, 26, 38, 41, 63, 541, 539],⟨areaIndex (3,4,7),true,(191103/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(191103/1000000)⟩, ⟨areaIndex (2,7,9),true,(129523/1000000)⟩, ⟨areaIndex (3,8,9),true,(126047/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(46461/250000)⟩, ⟨areaIndex (2,5,8),false,(597583/1000000)⟩, ⟨areaIndex (2,4,8),true,(152713/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(109257/500000)⟩, ⟨areaIndex (1,7,8),true,(116883/1000000)⟩, ⟨areaIndex (1,3,8),true,(407189/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(267347/1000000)⟩, ⟨areaIndex (4,7,8),true,(53759/500000)⟩, ⟨areaIndex (4,5,7),true,(243083/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 546, 53, 13, 15],⟨areaIndex (3,4,7),false,(317993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 538, 61, 6, 17, 23],⟨areaIndex (0,5,8),true,(298183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[16, 539, 62, 7, 59, 22],⟨areaIndex (1,5,8),true,(54001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 540, 63, 8, 562, 525, 524],⟨areaIndex (1,8,9),false,(790147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 13, 548, 550, 20, 27],⟨areaIndex (0,2,7),true,(147343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 14, 549, 551, 24, 11],⟨areaIndex (2,3,7),true,(58777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 15, 550, 552, 77, 11],⟨areaIndex (2,4,7),true,(133543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 16, 551, 553, 507, 546],⟨areaIndex (3,5,7),false,(482113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 17, 552, 554, 556, 57, 10],⟨areaIndex (3,7,9),true,(61737/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 44, 3],⟨areaIndex (0,2,3),true,(41449/100000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 46, 554],⟨areaIndex (0,2,8),true,(476427/1000000)⟩⟩, .regular ⟨.polynomial 72,[6, 574, 12],⟨areaIndex (0,2,9),true,(184933/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(184933/500000)⟩, ⟨areaIndex (0,2,8),true,(476427/1000000)⟩, ⟨areaIndex (0,2,3),true,(41449/100000)⟩,
   ⟨areaIndex (3,7,9),true,(61737/500000)⟩, ⟨areaIndex (3,5,7),false,(482113/1000000)⟩, ⟨areaIndex (2,4,7),true,(133543/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(58777/500000)⟩, ⟨areaIndex (0,2,7),true,(147343/1000000)⟩, ⟨areaIndex (1,8,9),false,(790147/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(54001/200000)⟩, ⟨areaIndex (0,5,8),true,(298183/1000000)⟩, ⟨areaIndex (3,4,7),false,(317993/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 19,[576, 10, 549],⟨areaIndex (0,4,5),true,(484183/1000000)⟩⟩, .regular ⟨.polynomial 43,[573, 566, 6],⟨areaIndex (1,2,4),true,(319543/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[574, 21, 558],⟨areaIndex (1,2,8),true,(302883/1000000)⟩⟩, .regular ⟨.polynomial 20,[571, 568, 15],⟨areaIndex (1,3,4),true,(377103/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[572, 58, 28],⟨areaIndex (1,3,5),true,(332411/500000)⟩⟩, .regular ⟨.polynomial 51,[49, 14, 554],⟨areaIndex (1,4,5),true,(480349/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 564, 30],⟨areaIndex (2,3,5),true,(110877/200000)⟩⟩, .regular ⟨.polynomial 75,[12, 565, 30],⟨areaIndex (2,4,5),true,(712709/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[566, 564, 29],⟨areaIndex (2,5,8),true,(453347/1000000)⟩⟩, .regular ⟨.polynomial 23,[567, 22, 48],⟨areaIndex (2,5,9),true,(483423/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 72, 581, 30, 18],⟨areaIndex (1,2,3),true,(104787/1000000)⟩⟩, .regular ⟨.polynomial 3,[598, 3, 39, 9, 552],⟨areaIndex (1,2,5),true,(248081/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(248081/1000000)⟩, ⟨areaIndex (1,2,3),true,(104787/1000000)⟩, ⟨areaIndex (2,5,9),true,(483423/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(453347/1000000)⟩, ⟨areaIndex (2,4,5),true,(712709/1000000)⟩, ⟨areaIndex (2,3,5),true,(110877/200000)⟩,
   ⟨areaIndex (1,4,5),true,(480349/1000000)⟩, ⟨areaIndex (1,3,5),true,(332411/500000)⟩, ⟨areaIndex (1,3,4),true,(377103/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(302883/1000000)⟩, ⟨areaIndex (1,2,4),true,(319543/1000000)⟩, ⟨areaIndex (0,4,5),true,(484183/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 52,[40, 568, 13, 570, 28],⟨areaIndex (0,2,7),true,(74189/500000)⟩⟩, .regular ⟨.polynomial 25,[72, 3, 573, 5, 525],⟨areaIndex (2,4,9),true,(184993/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 570, 32, 572, 30],⟨areaIndex (2,3,7),true,(120283/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 571, 32, 573, 31],⟨areaIndex (2,4,7),true,(67341/500000)⟩⟩,
   .regular ⟨.polynomial 65,[54, 570, 74, 12, 552],⟨areaIndex (0,3,4),true,(55911/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 569, 0, 577, 42],⟨areaIndex (0,3,9),true,(13693/62500)⟩⟩,
   .regular ⟨.polynomial 55,[7, 570, 14, 578, 43],⟨areaIndex (1,3,9),true,(152117/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 571, 579, 573, 44],⟨areaIndex (3,5,9),true,(131537/500000)⟩⟩,
   .regular ⟨.polynomial 66,[66, 574, 19, 16, 555],⟨areaIndex (0,3,4),true,(291529/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 573, 7, 575, 549],⟨areaIndex (2,3,4),true,(70667/500000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 576, 21, 15, 48],⟨areaIndex (0,3,5),true,(58277/125000)⟩⟩, .regular ⟨.polynomial 67,[51, 46, 22, 581, 49],⟨areaIndex (0,5,7),true,(321561/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(321561/1000000)⟩, ⟨areaIndex (0,3,5),true,(58277/125000)⟩, ⟨areaIndex (2,3,4),true,(70667/500000)⟩,
   ⟨areaIndex (0,3,4),true,(291529/1000000)⟩, ⟨areaIndex (3,5,9),true,(131537/500000)⟩, ⟨areaIndex (1,3,9),true,(152117/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(13693/62500)⟩, ⟨areaIndex (0,3,4),true,(55911/200000)⟩, ⟨areaIndex (2,4,7),true,(67341/500000)⟩,
   ⟨areaIndex (2,3,7),true,(120283/1000000)⟩, ⟨areaIndex (2,4,9),true,(184993/1000000)⟩, ⟨areaIndex (0,2,7),true,(74189/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 30,[52, 573, 23, 15, 50],⟨areaIndex (0,5,8),true,(30639/100000)⟩⟩, .regular ⟨.polynomial 46,[13, 574, 19, 16, 51],⟨areaIndex (1,5,8),true,(279651/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[594, 49, 591, 50, 37],⟨areaIndex (1,5,7),true,(12137/50000)⟩⟩, .regular ⟨.polynomial 68,[22, 602, 7, 77, 8, 3, 560],⟨areaIndex (0,3,7),true,(156883/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 600, 18, 596, 588, 1, 540],⟨areaIndex (1,7,9),true,(127599/1000000)⟩⟩, .regular ⟨.polynomial 57,[67, 587, 597, 57, 1, 17, 541],⟨areaIndex (0,1,7),true,(41771/250000)⟩⟩,
   .regular ⟨.polynomial 76,[9, 21, 583, 58, 606, 23, 56],⟨areaIndex (0,3,8),true,(264841/1000000)⟩⟩, .regular ⟨.polynomial 58,[3, 22, 46, 59, 0, 589, 543],⟨areaIndex (0,7,8),true,(51151/200000)⟩⟩,
   .regular ⟨.polynomial 64,[26, 4, 31, 600, 617, 44, 36],⟨areaIndex (0,1,4),true,(71643/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 17, 23, 45, 593, 56, 545],⟨areaIndex (4,7,9),true,(239983/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 583, 29, 610, 619, 587, 573],⟨areaIndex (1,4,8),true,(122327/1000000)⟩⟩, .regular ⟨.polynomial 73,[63, 77, 25, 611, 35, 584, 572],⟨areaIndex (2,4,8),true,(39693/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39693/250000)⟩, ⟨areaIndex (1,4,8),true,(122327/1000000)⟩, ⟨areaIndex (4,7,9),true,(239983/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(71643/250000)⟩, ⟨areaIndex (0,7,8),true,(51151/200000)⟩, ⟨areaIndex (0,3,8),true,(264841/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(41771/250000)⟩, ⟨areaIndex (1,7,9),true,(127599/1000000)⟩, ⟨areaIndex (0,3,7),true,(156883/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12137/50000)⟩, ⟨areaIndex (1,5,8),true,(279651/1000000)⟩, ⟨areaIndex (0,5,8),true,(30639/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 70,[75, 589, 39, 585, 16, 58, 40],⟨areaIndex (4,8,9),true,(26563/200000)⟩⟩, .regular ⟨.polynomial 74,[15, 76, 589, 595, 597, 60, 41],⟨areaIndex (2,4,9),true,(37641/200000)⟩⟩,
   .regular ⟨.polynomial 35,[590, 29, 0, 589, 598, 587, 63],⟨areaIndex (5,8,9),true,(371/1600)⟩⟩, .regular ⟨.polynomial 12,[31, 614, 38, 52, 67, 5, 580],⟨areaIndex (5,7,9),true,(276171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 12, 608],⟨areaIndex (0,1,3),true,(416967/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 13, 26],⟨areaIndex (0,2,3),true,(53193/125000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 10, 598],⟨areaIndex (0,2,8),true,(497133/1000000)⟩⟩, .regular ⟨.polynomial 13,[619, 18, 592],⟨areaIndex (0,4,5),true,(49239/100000)⟩⟩,
   .regular ⟨.polynomial 49,[612, 17, 68],⟨areaIndex (1,3,5),true,(679571/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 19, 594],⟨areaIndex (1,4,5),true,(247489/500000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 604, 70],⟨areaIndex (2,3,5),true,(278557/500000)⟩⟩, .regular ⟨.polynomial 77,[31, 605, 70],⟨areaIndex (2,4,5),true,(89231/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(89231/125000)⟩, ⟨areaIndex (2,3,5),true,(278557/500000)⟩, ⟨areaIndex (1,4,5),true,(247489/500000)⟩,
   ⟨areaIndex (1,3,5),true,(679571/1000000)⟩, ⟨areaIndex (0,4,5),true,(49239/100000)⟩, ⟨areaIndex (0,2,8),true,(497133/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(53193/125000)⟩, ⟨areaIndex (0,1,3),true,(416967/1000000)⟩, ⟨areaIndex (5,7,9),true,(276171/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(371/1600)⟩, ⟨areaIndex (2,4,9),true,(37641/200000)⟩, ⟨areaIndex (4,8,9),true,(26563/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 39,[606, 61, 8],⟨areaIndex (2,5,9),true,(249347/500000)⟩⟩, .regular ⟨.polynomial 40,[598, 12, 10],⟨areaIndex (4,5,9),true,(45769/100000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,2,5),true,(49239/100000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (3,4,5),false,(221443/500000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,4,5),false,(429333/500000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,3,4),false,(35769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[596, 25, 629, 24, 31, 9, 34],⟨areaIndex (3,5,7),true,(179813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[595, 68, 630, 42, 11, 7, 5],⟨areaIndex (4,5,7),true,(124623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[596, 69, 631, 43, 632, 20, 19],⟨areaIndex (4,7,8),true,(55163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[597, 70, 632, 44, 32, 48, 18],⟨areaIndex (5,7,8),true,(13773/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[596, 607, 33, 634, 17, 54, 13],⟨areaIndex (1,3,8),true,(209067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[597, 608, 34, 635, 29, 624, 32],⟨areaIndex (1,7,8),true,(119827/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(119827/1000000)⟩, ⟨areaIndex (1,3,8),true,(209067/500000)⟩, ⟨areaIndex (5,7,8),true,(13773/50000)⟩,
   ⟨areaIndex (4,7,8),true,(55163/500000)⟩, ⟨areaIndex (4,5,7),true,(124623/250000)⟩, ⟨areaIndex (3,5,7),true,(179813/500000)⟩,
   ⟨areaIndex (2,3,4),false,(35769/125000)⟩, ⟨areaIndex (2,4,5),false,(429333/500000)⟩, ⟨areaIndex (3,4,5),false,(221443/500000)⟩,
   ⟨areaIndex (0,2,5),true,(49239/100000)⟩, ⟨areaIndex (4,5,9),true,(45769/100000)⟩, ⟨areaIndex (2,5,9),true,(249347/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[598, 609, 35, 636, 18, 38, 13],⟨areaIndex (2,3,8),true,(112617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[599, 610, 36, 637, 10, 8],⟨areaIndex (2,5,8),false,(59381/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[600, 611, 37, 638, 34, 74, 7],⟨areaIndex (3,7,8),true,(24337/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[601, 612, 38, 639, 45, 615, 43],⟨areaIndex (3,8,9),true,(128497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[600, 9, 37, 632, 635, 624, 15],⟨areaIndex (2,7,9),true,(4097/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[598, 25, 36, 38, 61, 619, 617],⟨areaIndex (3,4,7),true,(39679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[13, 10, 624, 50, 13],⟨areaIndex (2,4,7),false,(133587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 625, 51, 13, 15],⟨areaIndex (3,4,7),false,(37991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 617, 59, 32, 17, 24],⟨areaIndex (0,5,8),true,(62659/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[16, 618, 60, 33, 57, 23],⟨areaIndex (1,5,8),true,(1441/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 619, 61, 34, 641, 604, 603],⟨areaIndex (1,8,9),false,(197113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 13, 627, 629, 20, 28],⟨areaIndex (0,2,7),true,(77487/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(77487/500000)⟩, ⟨areaIndex (1,8,9),false,(197113/250000)⟩, ⟨areaIndex (1,5,8),true,(1441/5000)⟩,
   ⟨areaIndex (0,5,8),true,(62659/200000)⟩, ⟨areaIndex (3,4,7),false,(37991/125000)⟩, ⟨areaIndex (2,4,7),false,(133587/500000)⟩,
   ⟨areaIndex (3,4,7),true,(39679/200000)⟩, ⟨areaIndex (2,7,9),true,(4097/31250)⟩, ⟨areaIndex (3,8,9),true,(128497/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24337/125000)⟩, ⟨areaIndex (2,5,8),false,(59381/100000)⟩, ⟨areaIndex (2,3,8),true,(112617/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 14, 628, 630, 25, 11],⟨areaIndex (2,3,7),true,(3829/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 15, 629, 631, 25, 37],⟨areaIndex (2,4,7),true,(68333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[12, 16, 630, 632, 586, 625],⟨areaIndex (3,5,7),false,(96119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 17, 631, 633, 635, 55, 11],⟨areaIndex (3,7,9),true,(25039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[14, 18, 632, 634, 14],⟨areaIndex (5,7,8),false,(40781/100000)⟩⟩, .regular ⟨.polynomial 42,[5, 49, 4],⟨areaIndex (0,2,3),true,(86877/200000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 46, 634],⟨areaIndex (0,2,8),true,(503729/1000000)⟩⟩, .regular ⟨.polynomial 72,[7, 654, 14],⟨areaIndex (0,2,9),true,(189539/500000)⟩⟩,
   .regular ⟨.polynomial 19,[656, 11, 629],⟨areaIndex (0,4,5),true,(99859/200000)⟩⟩, .regular ⟨.polynomial 43,[653, 646, 7],⟨areaIndex (1,2,4),true,(161333/500000)⟩⟩,
   .regular ⟨.polynomial 61,[654, 22, 638],⟨areaIndex (1,2,8),true,(305827/1000000)⟩⟩, .regular ⟨.polynomial 20,[651, 648, 17],⟨areaIndex (1,3,4),true,(76879/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(76879/200000)⟩, ⟨areaIndex (1,2,8),true,(305827/1000000)⟩, ⟨areaIndex (1,2,4),true,(161333/500000)⟩,
   ⟨areaIndex (0,4,5),true,(99859/200000)⟩, ⟨areaIndex (0,2,9),true,(189539/500000)⟩, ⟨areaIndex (0,2,8),true,(503729/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(86877/200000)⟩, ⟨areaIndex (5,7,8),false,(40781/100000)⟩, ⟨areaIndex (3,7,9),true,(25039/200000)⟩,
   ⟨areaIndex (3,5,7),false,(96119/200000)⟩, ⟨areaIndex (2,4,7),true,(68333/500000)⟩, ⟨areaIndex (2,3,7),true,(3829/31250)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 44,[652, 57, 29],⟨areaIndex (1,3,5),true,(347683/500000)⟩⟩, .regular ⟨.polynomial 51,[50, 15, 634],⟨areaIndex (1,4,5),true,(503527/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 644, 31],⟨areaIndex (2,3,5),true,(287577/500000)⟩⟩, .regular ⟨.polynomial 75,[13, 645, 31],⟨areaIndex (2,4,5),true,(364079/500000)⟩⟩,
   .regular ⟨.polynomial 22,[646, 644, 30],⟨areaIndex (2,5,8),true,(23073/50000)⟩⟩, .regular ⟨.polynomial 23,[647, 24, 49],⟨areaIndex (2,5,9),true,(20011/40000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 71, 661, 31, 19],⟨areaIndex (1,2,3),true,(108323/1000000)⟩⟩, .regular ⟨.polynomial 3,[678, 3, 40, 9, 632],⟨areaIndex (1,2,5),true,(51407/200000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 648, 13, 650, 30],⟨areaIndex (0,2,7),true,(156007/1000000)⟩⟩, .regular ⟨.polynomial 25,[71, 3, 653, 5, 605],⟨areaIndex (2,4,9),true,(191989/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 650, 58, 652, 32],⟨areaIndex (2,4,7),true,(138907/1000000)⟩⟩, .regular ⟨.polynomial 65,[54, 649, 72, 11, 631],⟨areaIndex (0,3,4),true,(149239/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(149239/500000)⟩, ⟨areaIndex (2,4,7),true,(138907/1000000)⟩, ⟨areaIndex (2,4,9),true,(191989/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(156007/1000000)⟩, ⟨areaIndex (1,2,5),true,(51407/200000)⟩, ⟨areaIndex (1,2,3),true,(108323/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(20011/40000)⟩, ⟨areaIndex (2,5,8),true,(23073/50000)⟩, ⟨areaIndex (2,4,5),true,(364079/500000)⟩,
   ⟨areaIndex (2,3,5),true,(287577/500000)⟩, ⟨areaIndex (1,4,5),true,(503527/1000000)⟩, ⟨areaIndex (1,3,5),true,(347683/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 27,[18, 648, 0, 656, 42],⟨areaIndex (0,3,9),true,(119091/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 649, 13, 657, 43],⟨areaIndex (1,3,9),true,(80067/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 650, 658, 652, 44],⟨areaIndex (3,5,9),true,(277601/1000000)⟩⟩, .regular ⟨.polynomial 66,[66, 653, 18, 15, 634],⟨areaIndex (0,3,4),true,(308401/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 652, 6, 654, 628],⟨areaIndex (2,3,4),true,(36349/250000)⟩⟩, .regular ⟨.polynomial 67,[50, 45, 20, 659, 48],⟨areaIndex (0,5,7),true,(33993/100000)⟩⟩,
   .regular ⟨.polynomial 30,[51, 651, 21, 13, 49],⟨areaIndex (0,5,8),true,(160829/500000)⟩⟩, .regular ⟨.polynomial 56,[671, 47, 668, 48, 35],⟨areaIndex (1,5,7),true,(131289/500000)⟩⟩,
   .regular ⟨.polynomial 78,[662, 41, 660, 49, 27],⟨areaIndex (2,3,7),true,(126411/1000000)⟩⟩, .regular ⟨.polynomial 68,[20, 680, 6, 75, 7, 3, 638],⟨areaIndex (0,3,7),true,(17067/100000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 678, 16, 674, 666, 2, 618],⟨areaIndex (1,7,9),true,(26841/200000)⟩⟩, .regular ⟨.polynomial 57,[66, 665, 675, 56, 1, 15, 619],⟨areaIndex (0,1,7),true,(178139/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(178139/1000000)⟩, ⟨areaIndex (1,7,9),true,(26841/200000)⟩, ⟨areaIndex (0,3,7),true,(17067/100000)⟩,
   ⟨areaIndex (2,3,7),true,(126411/1000000)⟩, ⟨areaIndex (1,5,7),true,(131289/500000)⟩, ⟨areaIndex (0,5,8),true,(160829/500000)⟩,
   ⟨areaIndex (0,5,7),true,(33993/100000)⟩, ⟨areaIndex (2,3,4),true,(36349/250000)⟩, ⟨areaIndex (0,3,4),true,(308401/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(277601/1000000)⟩, ⟨areaIndex (1,3,9),true,(80067/500000)⟩, ⟨areaIndex (0,3,9),true,(119091/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 76,[8, 19, 661, 57, 684, 21, 55],⟨areaIndex (0,3,8),true,(140681/500000)⟩⟩, .regular ⟨.polynomial 58,[3, 20, 46, 58, 0, 667, 621],⟨areaIndex (0,7,8),true,(34811/125000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 4, 29, 678, 695, 44, 35],⟨areaIndex (0,1,4),true,(313823/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 16, 21, 45, 671, 55, 623],⟨areaIndex (4,7,9),true,(3193/12500)⟩⟩,
   .regular ⟨.polynomial 73,[61, 75, 22, 688, 32, 661, 649],⟨areaIndex (2,4,8),true,(8361/50000)⟩⟩, .regular ⟨.polynomial 70,[73, 666, 37, 662, 14, 56, 38],⟨areaIndex (4,8,9),true,(70697/500000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 74, 666, 672, 674, 58, 39],⟨areaIndex (2,4,9),true,(19801/100000)⟩⟩, .regular ⟨.polynomial 35,[667, 26, 0, 666, 675, 664, 61],⟨areaIndex (5,8,9),true,(122277/500000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 691, 35, 51, 65, 4, 657],⟨areaIndex (5,7,9),true,(293739/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 11, 685],⟨areaIndex (0,1,3),true,(441809/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 693, 11],⟨areaIndex (0,1,9),true,(12667/31250)⟩⟩, .regular ⟨.polynomial 59,[26, 9, 675],⟨areaIndex (0,2,8),true,(105499/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(105499/200000)⟩, ⟨areaIndex (0,1,9),true,(12667/31250)⟩, ⟨areaIndex (0,1,3),true,(441809/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(293739/1000000)⟩, ⟨areaIndex (5,8,9),true,(122277/500000)⟩, ⟨areaIndex (2,4,9),true,(19801/100000)⟩,
   ⟨areaIndex (4,8,9),true,(70697/500000)⟩, ⟨areaIndex (2,4,8),true,(8361/50000)⟩, ⟨areaIndex (4,7,9),true,(3193/12500)⟩,
   ⟨areaIndex (0,1,4),true,(313823/1000000)⟩, ⟨areaIndex (0,7,8),true,(34811/125000)⟩, ⟨areaIndex (0,3,8),true,(140681/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 38,[27, 695, 55],⟨areaIndex (0,2,9),true,(380111/1000000)⟩⟩, .regular ⟨.polynomial 13,[697, 18, 670],⟨areaIndex (0,4,5),true,(253829/500000)⟩⟩,
   .regular ⟨.polynomial 80,[694, 687, 27],⟨areaIndex (1,2,4),true,(324907/1000000)⟩⟩, .regular ⟨.polynomial 81,[688, 16, 11],⟨areaIndex (1,4,9),true,(96529/200000)⟩⟩,
   .regular ⟨.polynomial 82,[20, 17, 7],⟨areaIndex (1,5,9),true,(345261/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 683, 70],⟨areaIndex (2,3,5),true,(579037/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[31, 684, 70],⟨areaIndex (2,4,5),true,(730399/1000000)⟩⟩, .regular ⟨.polynomial 39,[685, 62, 10],⟨areaIndex (2,5,9),true,(517843/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[677, 14, 12],⟨areaIndex (4,5,9),true,(119737/250000)⟩⟩, .support 83 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [63, 62] ⟨areaIndex (2,3,4),true,(7329/50000)⟩,
   .regular ⟨.polynomial 14,[8],⟨areaIndex (0,2,5),true,(253829/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (3,4,5),false,(420963/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(420963/1000000)⟩, ⟨areaIndex (0,2,5),true,(253829/500000)⟩, ⟨areaIndex (2,3,4),true,(7329/50000)⟩,
   ⟨areaIndex (4,5,9),true,(119737/250000)⟩, ⟨areaIndex (2,5,9),true,(517843/1000000)⟩, ⟨areaIndex (2,4,5),true,(730399/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(579037/1000000)⟩, ⟨areaIndex (1,5,9),true,(345261/500000)⟩, ⟨areaIndex (1,4,9),true,(96529/200000)⟩,
   ⟨areaIndex (1,2,4),true,(324907/1000000)⟩, ⟨areaIndex (0,4,5),true,(253829/500000)⟩, ⟨areaIndex (0,2,9),true,(380111/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (2,4,5),false,(42671/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[673, 68, 708, 40, 11, 6, 4],⟨areaIndex (4,5,7),true,(518067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[674, 69, 709, 41, 31, 45, 18],⟨areaIndex (5,7,8),true,(144093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[673, 684, 32, 711, 4, 2],⟨areaIndex (2,5,8),false,(73499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[3, 2, 694, 41, 5, 14],⟨areaIndex (0,5,7),true,(181747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 686, 48, 24, 6, 15],⟨areaIndex (0,5,8),true,(329821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[5, 687, 49, 25, 5],⟨areaIndex (2,4,8),false,(3737/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 4, 695, 697, 8, 19],⟨areaIndex (0,2,7),true,(6549/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 5, 696, 698, 13, 27],⟨areaIndex (2,4,7),true,(35493/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[9, 690, 692, 694, 23, 30, 726],⟨areaIndex (0,1,8),true,(54711/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(54711/250000)⟩, ⟨areaIndex (2,4,7),true,(35493/250000)⟩, ⟨areaIndex (0,2,7),true,(6549/40000)⟩,
   ⟨areaIndex (2,4,8),false,(3737/12500)⟩, ⟨areaIndex (0,5,8),true,(329821/1000000)⟩, ⟨areaIndex (0,5,7),true,(181747/500000)⟩,
   ⟨areaIndex (2,5,8),false,(73499/125000)⟩, ⟨areaIndex (5,7,8),true,(144093/500000)⟩, ⟨areaIndex (4,5,7),true,(518067/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(42671/50000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(441809/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(54711/250000)⟩, ⟨areaIndex (0,1,9),true,(12667/31250)⟩, ⟨areaIndex (0,2,5),true,(253829/500000)⟩,
   ⟨areaIndex (0,2,7),true,(6549/40000)⟩, ⟨areaIndex (0,2,8),true,(105499/200000)⟩, ⟨areaIndex (0,2,9),true,(380111/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(119091/500000)⟩, ⟨areaIndex (0,4,5),true,(253829/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(181747/500000)⟩, ⟨areaIndex (0,5,8),true,(329821/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(324907/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(96529/200000)⟩,
   ⟨areaIndex (1,5,9),true,(345261/500000)⟩, ⟨areaIndex (1,7,9),true,(26841/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(730399/1000000)⟩, ⟨areaIndex (2,4,7),true,(35493/250000)⟩,
   ⟨areaIndex (2,4,8),false,(3737/12500)⟩, ⟨areaIndex (2,4,9),true,(19801/100000)⟩, ⟨areaIndex (2,5,8),true,(23073/50000)⟩,
   ⟨areaIndex (2,5,9),true,(517843/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(277601/1000000)⟩, ⟨areaIndex (4,5,7),true,(518067/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(119737/250000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmpmStage0
