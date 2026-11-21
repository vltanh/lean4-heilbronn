module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmppStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(208539047813/250000000000)⟩, ⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩, ⟨areaIndex (2,5,9),false,(53132494333/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(376608059061/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(951496129/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(478453/1000000)⟩, ⟨areaIndex (1,5,9),false,(12120322421/12500000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(669637573/1000000000)⟩, ⟨areaIndex (0,1,4),false,(190535146117/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(213440260801/500000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(22761694461/50000000000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(521547/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53132494333/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (951496129/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (22761694461/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 2 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 7 2 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 1 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 4 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 1 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(2,5,9),(2,3,9)]), ((110889/40000),[(2,5,9)]), ((110889/40000),[(2,3,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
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
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 7 2 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 3 1 4 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 3 4 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 9 1 4 5 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 7 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 8 2 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 9 0 2 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,1,3) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,3,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 4 2 3 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 8 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 9 1 4 7 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 4 0 5 7 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 2 5 0 1 3 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 5 7 2 3 4 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,2,4,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,7,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,4,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (2,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,2,4) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (0,2,8) 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,4,5) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 0 4 3 5 7 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 0 7 2 3 4 5

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 7 2 3 4 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 9 3 4 5 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 1 7 3 4 5 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 2 5 0 4 7 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 2 9 1 4 5 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 3 5 0 4 7 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 3 9 2 4 5 7

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 8 3 5 7 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (1,4,5,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (4,5,7,9)

def clause108 : Clause := [(relation108.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 24],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 36, 18],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 28, 19],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 40, 60, 48, 16],⟨areaIndex (1,2,5),true,(96033/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 29, 33, 32, 9],⟨areaIndex (2,4,9),true,(25639/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 26, 34, 27, 11],⟨areaIndex (3,5,9),true,(68603/500000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 28, 56, 37, 9],⟨areaIndex (0,3,4),true,(25317/125000)⟩⟩, .regular ⟨.polynomial 7,[52, 24, 42, 35, 15],⟨areaIndex (2,4,8),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 25, 43, 30, 16],⟨areaIndex (3,4,8),true,(1622/15625)⟩⟩, .regular ⟨.polynomial 9,[66, 31, 59, 49, 17],⟨areaIndex (0,3,5),true,(2711/15625)⟩⟩,
   .regular ⟨.polynomial 10,[6, 27, 47, 36, 13],⟨areaIndex (1,5,8),true,(114883/500000)⟩⟩, .regular ⟨.polynomial 11,[64, 28, 60, 37, 8],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,8),true,(114883/500000)⟩, ⟨areaIndex (0,3,5),true,(2711/15625)⟩,
   ⟨areaIndex (3,4,8),true,(1622/15625)⟩, ⟨areaIndex (2,4,8),true,(114723/500000)⟩, ⟨areaIndex (0,3,4),true,(25317/125000)⟩,
   ⟨areaIndex (3,5,9),true,(68603/500000)⟩, ⟨areaIndex (2,4,9),true,(25639/250000)⟩, ⟨areaIndex (1,2,5),true,(96033/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 26, 44, 29, 10],⟨areaIndex (4,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 60, 29, 67, 8, 61, 15],⟨areaIndex (0,4,7),true,(117661/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 2, 36, 67, 44, 63, 17],⟨areaIndex (0,3,8),true,(14701/100000)⟩⟩, .regular ⟨.polynomial 15,[43, 49, 32, 59, 41, 51, 12],⟨areaIndex (1,5,7),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 62, 0, 47, 52, 46, 24],⟨areaIndex (2,3,7),true,(100599/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 41, 34, 61, 52, 44, 15],⟨areaIndex (2,4,7),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 65, 68, 51, 75, 33, 31],⟨areaIndex (5,7,9),true,(65039/500000)⟩⟩, .regular ⟨.polynomial 19,[73, 70, 2],⟨areaIndex (0,2,3),true,(286599/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 8, 37],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 10, 38],⟨areaIndex (1,4,8),false,(558811/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 55, 3],⟨areaIndex (1,5,9),true,(417627/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 15, 40],⟨areaIndex (2,5,8),false,(559131/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(559131/1000000)⟩, ⟨areaIndex (1,5,9),true,(417627/1000000)⟩, ⟨areaIndex (1,4,8),false,(558811/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,2,3),true,(286599/1000000)⟩, ⟨areaIndex (5,7,9),true,(65039/500000)⟩,
   ⟨areaIndex (2,4,7),true,(194549/1000000)⟩, ⟨areaIndex (2,3,7),true,(100599/1000000)⟩, ⟨areaIndex (1,5,7),true,(194549/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(14701/100000)⟩, ⟨areaIndex (0,4,7),true,(117661/1000000)⟩, ⟨areaIndex (4,8,9),true,(101837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 47, 5],⟨areaIndex (2,5,9),true,(158039/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 45, 42],⟨areaIndex (3,4,5),true,(18113/62500)⟩⟩,
   .regular ⟨.polynomial 26,[43, 13, 40],⟨areaIndex (4,5,9),true,(287837/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [70, 3] ⟨areaIndex (1,2,5),true,(126509/1000000)⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [71, 6] ⟨areaIndex (1,2,4),true,(126597/1000000)⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(44387/62500)⟩⟩, .regular ⟨.polynomial 31,[59],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[45, 68, 18, 88, 84, 74, 27],⟨areaIndex (2,7,9),true,(58431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[45, 66, 80, 89, 23, 73, 27],⟨areaIndex (3,5,7),true,(37283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[46, 67, 81, 90, 19, 73, 53],⟨areaIndex (3,7,8),true,(31583/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[47, 68, 82, 91, 14, 72, 8],⟨areaIndex (4,5,7),true,(68849/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(68849/200000)⟩, ⟨areaIndex (3,7,8),true,(31583/250000)⟩, ⟨areaIndex (3,5,7),true,(37283/200000)⟩,
   ⟨areaIndex (2,7,9),true,(58431/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(44387/62500)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (1,2,4),true,(126597/1000000)⟩, ⟨areaIndex (1,2,5),true,(126509/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(287837/1000000)⟩, ⟨areaIndex (3,4,5),true,(18113/62500)⟩, ⟨areaIndex (2,5,9),true,(158039/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, false⟩,[48, 69, 83, 92, 85, 71, 23],⟨areaIndex (4,7,8),true,(120059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[46, 4, 84, 91, 25, 63, 51],⟨areaIndex (5,7,8),true,(119413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[46, 2, 22, 74, 84, 69, 68],⟨areaIndex (2,3,7),true,(16729/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[47, 3, 23, 75, 81, 34, 14],⟨areaIndex (2,7,9),true,(118641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[48, 57, 29, 75, 99, 51, 50],⟨areaIndex (0,2,8),false,(29813/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[49, 58, 30, 76, 12, 69],⟨areaIndex (2,4,8),true,(232991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[50, 59, 31, 77, 14, 45],⟨areaIndex (2,5,8),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[51, 60, 32, 78, 84, 17],⟨areaIndex (3,4,8),true,(26807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[52, 61, 33, 79, 82, 65, 38],⟨areaIndex (3,8,9),true,(10699/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 11, 72, 6, 104, 103, 102],⟨areaIndex (0,1,7),true,(29339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[49, 10, 73, 28, 101, 16],⟨areaIndex (0,2,7),true,(5927/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[50, 64, 73, 5, 17, 26],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,2,7),true,(5927/50000)⟩, ⟨areaIndex (0,1,7),true,(29339/250000)⟩,
   ⟨areaIndex (3,8,9),true,(10699/100000)⟩, ⟨areaIndex (3,4,8),true,(26807/250000)⟩, ⟨areaIndex (2,5,8),false,(62029/125000)⟩,
   ⟨areaIndex (2,4,8),true,(232991/1000000)⟩, ⟨areaIndex (0,2,8),false,(29813/40000)⟩, ⟨areaIndex (2,7,9),true,(118641/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16729/125000)⟩, ⟨areaIndex (5,7,8),true,(119413/1000000)⟩, ⟨areaIndex (4,7,8),true,(120059/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[51, 65, 74, 6, 19, 56],⟨areaIndex (1,4,8),false,(248111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 11, 73, 76, 80, 23, 5],⟨areaIndex (3,4,7),true,(144139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 12, 74, 77, 79, 44, 5],⟨areaIndex (3,7,9),true,(51953/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[52, 68, 71, 7, 31, 106, 21],⟨areaIndex (0,2,8),true,(64991/200000)⟩⟩,
   .support 32 ⟨areaIndex (2,5,9), areaIndex (2,3,9), areaIndex (2,3,5), (110889/40000)⟩ [21, 56] ⟨areaIndex (2,5,9),false,(10273/12500)⟩, .regular ⟨.polynomial 33,[87, 15],⟨areaIndex (1,4,5),true,(719263/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[78, 17],⟨areaIndex (2,4,5),true,(719909/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 106, 16],⟨areaIndex (0,2,3),true,(86343/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 103, 16],⟨areaIndex (0,2,9),true,(330181/1000000)⟩⟩, .regular ⟨.polynomial 36,[106, 9, 74],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 37,[94, 92, 21],⟨areaIndex (1,4,8),true,(306059/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 83, 21],⟨areaIndex (2,5,8),true,(305413/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(305413/1000000)⟩, ⟨areaIndex (1,4,8),true,(306059/1000000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩,
   ⟨areaIndex (0,2,9),true,(330181/1000000)⟩, ⟨areaIndex (0,2,3),true,(86343/250000)⟩, ⟨areaIndex (2,4,5),true,(719909/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(719263/1000000)⟩, ⟨areaIndex (2,5,9),false,(10273/12500)⟩, ⟨areaIndex (0,2,8),true,(64991/200000)⟩,
   ⟨areaIndex (3,7,9),true,(51953/500000)⟩, ⟨areaIndex (3,4,7),true,(144139/1000000)⟩, ⟨areaIndex (1,4,8),false,(248111/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[87, 20, 41],⟨areaIndex (2,5,9),true,(341719/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 81, 78],⟨areaIndex (3,4,5),true,(73307/250000)⟩⟩,
   .regular ⟨.polynomial 41,[121, 2, 32, 105, 21],⟨areaIndex (1,2,5),true,(29171/200000)⟩⟩, .regular ⟨.polynomial 4,[94, 2, 92, 8, 32],⟨areaIndex (2,4,9),true,(151253/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 85, 57, 93, 32],⟨areaIndex (0,3,9),true,(166521/1000000)⟩⟩, .regular ⟨.polynomial 5,[95, 86, 94, 3, 33],⟨areaIndex (3,5,9),true,(27357/125000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 4, 8, 97, 69],⟨areaIndex (0,3,4),true,(26847/125000)⟩⟩, .regular ⟨.polynomial 7,[38, 84, 8, 12, 75],⟨areaIndex (2,4,8),true,(263287/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[109, 85, 9, 6, 76],⟨areaIndex (3,4,8),true,(117311/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 90, 5, 7, 69],⟨areaIndex (2,3,4),true,(16679/125000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 91, 6, 8, 38],⟨areaIndex (4,5,9),true,(72747/200000)⟩⟩, .regular ⟨.polynomial 44,[41, 9, 13, 101, 74],⟨areaIndex (0,3,5),true,(122309/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(122309/500000)⟩, ⟨areaIndex (4,5,9),true,(72747/200000)⟩, ⟨areaIndex (2,3,4),true,(16679/125000)⟩,
   ⟨areaIndex (3,4,8),true,(117311/1000000)⟩, ⟨areaIndex (2,4,8),true,(263287/1000000)⟩, ⟨areaIndex (0,3,4),true,(26847/125000)⟩,
   ⟨areaIndex (3,5,9),true,(27357/125000)⟩, ⟨areaIndex (0,3,9),true,(166521/1000000)⟩, ⟨areaIndex (2,4,9),true,(151253/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(29171/200000)⟩, ⟨areaIndex (3,4,5),true,(73307/250000)⟩, ⟨areaIndex (2,5,9),true,(341719/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[42, 36, 14, 99, 75],⟨areaIndex (0,5,7),true,(144831/1000000)⟩⟩, .regular ⟨.polynomial 46,[43, 90, 15, 13, 76],⟨areaIndex (0,5,8),true,(1711/12500)⟩⟩,
   .regular ⟨.polynomial 10,[11, 91, 20, 14, 77],⟨areaIndex (1,5,8),true,(264567/1000000)⟩⟩, .regular ⟨.polynomial 47,[111, 99, 109, 57, 74],⟨areaIndex (1,2,7),true,(94921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[106, 123, 10, 29, 105, 3, 23],⟨areaIndex (0,3,7),true,(48131/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 3, 15, 25, 107, 126, 80],⟨areaIndex (0,3,8),true,(43459/250000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 62, 16, 2, 108, 114, 81],⟨areaIndex (1,3,7),true,(106051/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 113, 96, 3, 19, 115, 76],⟨areaIndex (1,5,7),true,(204449/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 4, 19, 116, 16, 0, 83],⟨areaIndex (1,7,9),true,(11029/100000)⟩⟩, .regular ⟨.polynomial 51,[27, 110, 10, 127, 58, 11, 50],⟨areaIndex (1,4,9),true,(220283/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 109, 32, 52, 5, 27, 51],⟨areaIndex (0,4,7),true,(92061/500000)⟩⟩, .regular ⟨.polynomial 53,[32, 53, 130, 113, 18, 110, 30],⟨areaIndex (0,3,7),true,(103541/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(103541/1000000)⟩, ⟨areaIndex (0,4,7),true,(92061/500000)⟩, ⟨areaIndex (1,4,9),true,(220283/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(11029/100000)⟩, ⟨areaIndex (1,5,7),true,(204449/1000000)⟩, ⟨areaIndex (1,3,7),true,(106051/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(43459/250000)⟩, ⟨areaIndex (0,3,7),true,(48131/500000)⟩, ⟨areaIndex (1,2,7),true,(94921/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(264567/1000000)⟩, ⟨areaIndex (0,5,8),true,(1711/12500)⟩, ⟨areaIndex (0,5,7),true,(144831/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[30, 108, 101, 8, 25, 111, 82],⟨areaIndex (2,4,7),true,(204449/1000000)⟩⟩, .regular ⟨.polynomial 54,[102, 123, 10, 106, 26, 19, 93],⟨areaIndex (3,8,9),true,(113701/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 1, 25, 36, 115, 50, 55],⟨areaIndex (4,7,9),true,(177437/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 19, 26, 18, 116, 104, 56],⟨areaIndex (4,8,9),true,(149759/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[109, 28, 24, 108, 117, 105, 56],⟨areaIndex (5,8,9),true,(33411/200000)⟩⟩, .regular ⟨.polynomial 58,[34, 136, 31, 49, 59, 2, 100],⟨areaIndex (5,7,9),true,(35051/200000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 7, 126],⟨areaIndex (0,1,4),true,(197239/500000)⟩⟩, .regular ⟨.polynomial 20,[140, 17, 108],⟨areaIndex (0,4,5),true,(1009/3125)⟩⟩,
   .regular ⟨.polynomial 60,[16, 126, 116],⟨areaIndex (1,2,8),true,(280921/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 13, 59],⟨areaIndex (1,3,5),true,(99383/200000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 128, 59],⟨areaIndex (1,3,8),true,(325383/1000000)⟩⟩, .regular ⟨.polynomial 21,[103, 36, 112],⟨areaIndex (1,5,8),false,(241259/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(241259/500000)⟩, ⟨areaIndex (1,3,8),true,(325383/1000000)⟩, ⟨areaIndex (1,3,5),true,(99383/200000)⟩,
   ⟨areaIndex (1,2,8),true,(280921/1000000)⟩, ⟨areaIndex (0,4,5),true,(1009/3125)⟩, ⟨areaIndex (0,1,4),true,(197239/500000)⟩,
   ⟨areaIndex (5,7,9),true,(35051/200000)⟩, ⟨areaIndex (5,8,9),true,(33411/200000)⟩, ⟨areaIndex (4,8,9),true,(149759/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(177437/1000000)⟩, ⟨areaIndex (3,8,9),true,(113701/1000000)⟩, ⟨areaIndex (2,4,7),true,(204449/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[123, 56, 6],⟨areaIndex (2,5,9),true,(24181/62500)⟩⟩, .regular ⟨.polynomial 25,[28, 117, 114],⟨areaIndex (3,4,5),true,(303311/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[115, 10, 9],⟨areaIndex (4,5,9),true,(204907/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 50] ⟨areaIndex (1,2,4),true,(28931/200000)⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (0,2,5),true,(1009/3125)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(696689/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,5),false,(108321/125000)⟩⟩, .regular ⟨.polynomial 31,[48],⟨areaIndex (2,3,4),false,(280091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[117, 140, 21, 58, 47, 146, 40],⟨areaIndex (2,7,9),true,(130911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[117, 24, 152, 59, 33, 11, 39],⟨areaIndex (3,5,7),true,(65429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[118, 25, 153, 60, 28, 11, 20],⟨areaIndex (3,7,8),true,(153003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[119, 26, 154, 61, 15, 53, 8],⟨areaIndex (4,5,7),true,(78633/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(78633/200000)⟩, ⟨areaIndex (3,7,8),true,(153003/1000000)⟩, ⟨areaIndex (3,5,7),true,(65429/250000)⟩,
   ⟨areaIndex (2,7,9),true,(130911/1000000)⟩, ⟨areaIndex (2,3,4),false,(280091/1000000)⟩, ⟨areaIndex (2,4,5),false,(108321/125000)⟩,
   ⟨areaIndex (2,3,5),false,(696689/1000000)⟩, ⟨areaIndex (0,2,5),true,(1009/3125)⟩, ⟨areaIndex (1,2,4),true,(28931/200000)⟩,
   ⟨areaIndex (4,5,9),true,(204907/500000)⟩, ⟨areaIndex (3,4,5),true,(303311/1000000)⟩, ⟨areaIndex (2,5,9),true,(24181/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, false⟩,[120, 27, 155, 62, 157, 49, 20],⟨areaIndex (4,7,8),true,(132537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[118, 4, 156, 62, 35, 49, 20],⟨areaIndex (5,7,8),true,(82309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[118, 2, 30, 146, 156, 40, 140],⟨areaIndex (2,3,7),true,(68799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[119, 3, 31, 147, 153, 47, 14],⟨areaIndex (2,7,9),true,(137513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[120, 129, 37, 53, 171, 123, 122],⟨areaIndex (0,2,8),false,(371041/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[121, 130, 38, 54, 159, 43, 143],⟨areaIndex (2,3,8),true,(221047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[122, 131, 39, 55, 14, 59],⟨areaIndex (2,4,8),true,(33149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[123, 132, 40, 56, 52, 12],⟨areaIndex (2,5,8),false,(458917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[124, 133, 41, 57, 157, 18],⟨areaIndex (3,4,8),true,(120811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[125, 134, 42, 58, 155, 138, 51],⟨areaIndex (3,8,9),true,(136693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[126, 135, 43, 59, 36, 19],⟨areaIndex (4,8,9),true,(82757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 11, 146, 34, 178, 28, 176],⟨areaIndex (0,1,7),true,(62677/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(62677/500000)⟩, ⟨areaIndex (4,8,9),true,(82757/500000)⟩, ⟨areaIndex (3,8,9),true,(136693/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(120811/1000000)⟩, ⟨areaIndex (2,5,8),false,(458917/1000000)⟩, ⟨areaIndex (2,4,8),true,(33149/125000)⟩,
   ⟨areaIndex (2,3,8),true,(221047/1000000)⟩, ⟨areaIndex (0,2,8),false,(371041/500000)⟩, ⟨areaIndex (2,7,9),true,(137513/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(68799/500000)⟩, ⟨areaIndex (5,7,8),true,(82309/500000)⟩, ⟨areaIndex (4,7,8),true,(132537/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[17, 12, 147, 35, 175, 19],⟨areaIndex (0,2,7),true,(132149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[18, 138, 61, 6, 20, 29],⟨areaIndex (0,5,8),true,(148447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[19, 139, 62, 7, 22, 130],⟨areaIndex (1,4,8),false,(23037/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[20, 140, 63, 8, 60, 69],⟨areaIndex (1,5,8),true,(5383/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[21, 141, 64, 9, 21],⟨areaIndex (2,4,8),false,(93631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 15, 149, 152, 55, 27, 8],⟨areaIndex (3,4,7),true,(81161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[10, 16, 150, 153, 24, 146],⟨areaIndex (3,5,7),false,(395473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 17, 151, 154, 156, 61, 9],⟨areaIndex (3,7,9),true,(127359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[12, 18, 152, 155, 3, 145],⟨areaIndex (4,7,8),false,(51913/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[129, 40, 10, 146, 184, 28, 72],⟨areaIndex (0,2,8),true,(9087/25000)⟩⟩,
   .support 32 ⟨areaIndex (2,5,9), areaIndex (2,3,9), areaIndex (2,3,5), (110889/40000)⟩ [28, 134] ⟨areaIndex (2,5,9),false,(403107/500000)⟩, .regular ⟨.polynomial 33,[165, 21],⟨areaIndex (1,4,5),true,(191117/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(191117/250000)⟩, ⟨areaIndex (2,5,9),false,(403107/500000)⟩, ⟨areaIndex (0,2,8),true,(9087/25000)⟩,
   ⟨areaIndex (4,7,8),false,(51913/200000)⟩, ⟨areaIndex (3,7,9),true,(127359/1000000)⟩, ⟨areaIndex (3,5,7),false,(395473/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(81161/500000)⟩, ⟨areaIndex (2,4,8),false,(93631/200000)⟩, ⟨areaIndex (1,5,8),true,(5383/20000)⟩,
   ⟨areaIndex (1,4,8),false,(23037/50000)⟩, ⟨areaIndex (0,5,8),true,(148447/1000000)⟩, ⟨areaIndex (0,2,7),true,(132149/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[156, 23],⟨areaIndex (2,4,5),true,(732387/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 49, 54],⟨areaIndex (0,1,3),true,(167473/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 50, 23],⟨areaIndex (0,2,3),true,(46661/125000)⟩⟩, .regular ⟨.polynomial 36,[184, 13, 152],⟨areaIndex (0,4,5),true,(334447/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[57, 56, 30],⟨areaIndex (1,3,5),true,(71527/125000)⟩⟩, .regular ⟨.polynomial 65,[58, 171, 30],⟨areaIndex (1,3,8),true,(176027/500000)⟩⟩,
   .regular ⟨.polynomial 37,[174, 172, 29],⟨areaIndex (1,4,8),true,(318537/1000000)⟩⟩, .regular ⟨.polynomial 66,[28, 166, 33],⟨areaIndex (2,3,5),true,(246157/500000)⟩⟩,
   .regular ⟨.polynomial 38,[167, 164, 30],⟨areaIndex (2,5,8),true,(175309/500000)⟩⟩, .regular ⟨.polynomial 39,[168, 29, 51],⟨areaIndex (2,5,9),true,(50721/125000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 162, 159],⟨areaIndex (3,4,5),true,(306811/1000000)⟩⟩, .regular ⟨.polynomial 67,[11, 177, 179, 19, 20],⟨areaIndex (1,5,7),true,(104317/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104317/500000)⟩, ⟨areaIndex (3,4,5),true,(306811/1000000)⟩, ⟨areaIndex (2,5,9),true,(50721/125000)⟩,
   ⟨areaIndex (2,5,8),true,(175309/500000)⟩, ⟨areaIndex (2,3,5),true,(246157/500000)⟩, ⟨areaIndex (1,4,8),true,(318537/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(176027/500000)⟩, ⟨areaIndex (1,3,5),true,(71527/125000)⟩, ⟨areaIndex (0,4,5),true,(334447/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(46661/125000)⟩, ⟨areaIndex (0,1,3),true,(167473/500000)⟩, ⟨areaIndex (2,4,5),true,(732387/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[203, 3, 43, 51, 31],⟨areaIndex (1,2,5),true,(166169/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 169, 15, 172, 29],⟨areaIndex (0,2,7),true,(139091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 4, 175, 13, 44],⟨areaIndex (2,4,9),true,(175479/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 171, 33, 174, 31],⟨areaIndex (2,3,7),true,(144563/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 169, 81, 177, 44],⟨areaIndex (0,3,9),true,(195257/1000000)⟩⟩, .regular ⟨.polynomial 70,[195, 83, 12, 178, 47],⟨areaIndex (1,3,9),true,(105599/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 171, 179, 7, 46],⟨areaIndex (3,5,9),true,(265337/1000000)⟩⟩, .regular ⟨.polynomial 6,[206, 8, 15, 81, 48],⟨areaIndex (0,3,4),true,(29519/125000)⟩⟩,
   .regular ⟨.polynomial 71,[52, 9, 20, 82, 49],⟨areaIndex (1,3,4),true,(84463/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 174, 6, 10, 153],⟨areaIndex (2,3,4),true,(36549/250000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 175, 7, 11, 50],⟨areaIndex (4,5,9),true,(435397/1000000)⟩⟩, .regular ⟨.polynomial 44,[54, 12, 19, 15, 52],⟨areaIndex (0,3,5),true,(152161/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(152161/500000)⟩, ⟨areaIndex (4,5,9),true,(435397/1000000)⟩, ⟨areaIndex (2,3,4),true,(36549/250000)⟩,
   ⟨areaIndex (1,3,4),true,(84463/500000)⟩, ⟨areaIndex (0,3,4),true,(29519/125000)⟩, ⟨areaIndex (3,5,9),true,(265337/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(105599/1000000)⟩, ⟨areaIndex (0,3,9),true,(195257/1000000)⟩, ⟨areaIndex (2,3,7),true,(144563/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(175479/1000000)⟩, ⟨areaIndex (0,2,7),true,(139091/1000000)⟩, ⟨areaIndex (1,2,5),true,(166169/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[55, 48, 20, 183, 53],⟨areaIndex (0,5,7),true,(11399/62500)⟩⟩, .regular ⟨.polynomial 46,[56, 174, 21, 16, 54],⟨areaIndex (0,5,8),true,(16997/100000)⟩⟩,
   .regular ⟨.polynomial 72,[57, 3, 22, 16, 55],⟨areaIndex (0,5,9),true,(318831/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 176, 27, 18, 56],⟨areaIndex (1,5,8),true,(327141/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[27, 9, 18, 17, 58],⟨areaIndex (4,5,9),true,(228813/500000)⟩⟩, .regular ⟨.polynomial 47,[197, 185, 195, 76, 32],⟨areaIndex (1,2,7),true,(106573/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[69, 179, 23, 21, 66],⟨areaIndex (2,4,8),true,(142803/500000)⟩⟩, .regular ⟨.polynomial 75,[25, 180, 24, 183, 67],⟨areaIndex (3,4,8),true,(4039/31250)⟩⟩,
   .regular ⟨.polynomial 76,[13, 219, 22, 12, 193, 28, 62],⟨areaIndex (0,4,9),true,(190409/500000)⟩⟩, .regular ⟨.polynomial 48,[25, 212, 14, 19, 194, 8, 34],⟨areaIndex (0,3,7),true,(61803/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 8, 23, 36, 26, 215, 63],⟨areaIndex (0,3,8),true,(210201/1000000)⟩⟩, .regular ⟨.polynomial 77,[16, 37, 25, 0, 196, 9, 65],⟨areaIndex (0,8,9),true,(283547/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(283547/1000000)⟩, ⟨areaIndex (0,3,8),true,(210201/1000000)⟩, ⟨areaIndex (0,3,7),true,(61803/500000)⟩,
   ⟨areaIndex (0,4,9),true,(190409/500000)⟩, ⟨areaIndex (3,4,8),true,(4039/31250)⟩, ⟨areaIndex (2,4,8),true,(142803/500000)⟩,
   ⟨areaIndex (1,2,7),true,(106573/1000000)⟩, ⟨areaIndex (4,5,9),true,(228813/500000)⟩, ⟨areaIndex (1,5,8),true,(327141/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(318831/1000000)⟩, ⟨areaIndex (0,5,8),true,(16997/100000)⟩, ⟨areaIndex (0,5,7),true,(11399/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[204, 0, 202, 3, 29, 215, 180],⟨areaIndex (4,7,8),true,(68253/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 25, 26, 7, 29, 205, 66],⟨areaIndex (1,3,7),true,(25153/200000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 204, 187, 8, 29, 206, 45],⟨areaIndex (1,5,7),true,(29539/125000)⟩⟩, .regular ⟨.polynomial 50,[10, 9, 29, 207, 24, 0, 68],⟨areaIndex (1,7,9),true,(923/6250)⟩⟩,
   .regular ⟨.polynomial 79,[15, 25, 219, 39, 13, 87, 183],⟨areaIndex (5,7,9),true,(93753/500000)⟩⟩, .regular ⟨.polynomial 80,[39, 200, 3, 72, 7, 28, 71],⟨areaIndex (0,1,7),true,(66239/500000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 201, 48, 73, 8, 41, 72],⟨areaIndex (0,4,7),true,(236691/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 74, 222, 35, 26, 202, 44],⟨areaIndex (0,3,7),true,(130319/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 200, 193, 14, 37, 203, 80],⟨areaIndex (2,4,7),true,(229277/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 0, 35, 51, 206, 69, 75],⟨areaIndex (4,7,9),true,(29293/125000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 15, 36, 14, 207, 195, 76],⟨areaIndex (4,8,9),true,(39293/200000)⟩⟩, .regular ⟨.polynomial 81,[25, 6, 200, 206, 208, 71, 52],⟨areaIndex (2,4,9),true,(183643/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(183643/1000000)⟩, ⟨areaIndex (4,8,9),true,(39293/200000)⟩, ⟨areaIndex (4,7,9),true,(29293/125000)⟩,
   ⟨areaIndex (2,4,7),true,(229277/1000000)⟩, ⟨areaIndex (0,3,7),true,(130319/1000000)⟩, ⟨areaIndex (0,4,7),true,(236691/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66239/500000)⟩, ⟨areaIndex (5,7,9),true,(93753/500000)⟩, ⟨areaIndex (1,7,9),true,(923/6250)⟩,
   ⟨areaIndex (1,5,7),true,(29539/125000)⟩, ⟨areaIndex (1,3,7),true,(25153/200000)⟩, ⟨areaIndex (4,7,8),true,(68253/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[201, 39, 0, 200, 209, 197, 76],⟨areaIndex (5,8,9),true,(13017/62500)⟩⟩, .regular ⟨.polynomial 58,[48, 228, 45, 69, 80, 3, 192],⟨areaIndex (5,7,9),true,(215259/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[36, 7, 5],⟨areaIndex (0,2,4),true,(605059/1000000)⟩⟩, .regular ⟨.polynomial 83,[37, 230, 71],⟨areaIndex (0,2,9),true,(92401/250000)⟩⟩,
   .regular ⟨.polynomial 20,[233, 26, 201],⟨areaIndex (0,4,5),true,(35597/100000)⟩⟩, .regular ⟨.polynomial 60,[23, 219, 209],⟨areaIndex (1,2,8),true,(292573/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 15, 80],⟨areaIndex (1,3,5),true,(623793/1000000)⟩⟩, .regular ⟨.polynomial 84,[223, 221, 18],⟨areaIndex (1,4,8),true,(161253/500000)⟩⟩,
   .regular ⟨.polynomial 85,[40, 215, 82],⟨areaIndex (2,3,5),true,(499279/1000000)⟩⟩, .regular ⟨.polynomial 24,[216, 77, 7],⟨areaIndex (2,5,9),true,(111443/250000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 210, 207],⟨areaIndex (3,4,5),true,(19703/62500)⟩⟩, .regular ⟨.polynomial 26,[208, 12, 10],⟨areaIndex (4,5,9),true,(497737/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(497737/1000000)⟩, ⟨areaIndex (3,4,5),true,(19703/62500)⟩, ⟨areaIndex (2,5,9),true,(111443/250000)⟩,
   ⟨areaIndex (2,3,5),true,(499279/1000000)⟩, ⟨areaIndex (1,4,8),true,(161253/500000)⟩, ⟨areaIndex (1,3,5),true,(623793/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(292573/1000000)⟩, ⟨areaIndex (0,4,5),true,(35597/100000)⟩, ⟨areaIndex (0,2,9),true,(92401/250000)⟩,
   ⟨areaIndex (0,2,4),true,(605059/1000000)⟩, ⟨areaIndex (5,7,9),true,(215259/1000000)⟩, ⟨areaIndex (5,8,9),true,(13017/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 28 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 69] ⟨areaIndex (1,2,4),true,(160803/1000000)⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (0,2,5),true,(35597/100000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(42797/62500)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (3,4,5),false,(500721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[42],⟨areaIndex (2,4,5),false,(213451/250000)⟩⟩, .regular ⟨.polynomial 31,[64],⟨areaIndex (2,3,4),false,(267613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[211, 234, 23, 24, 14, 240, 18],⟨areaIndex (2,7,9),true,(35627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[211, 27, 246, 25, 43, 12, 48],⟨areaIndex (3,5,7),true,(323717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[212, 28, 247, 26, 15, 68, 8],⟨areaIndex (4,5,7),true,(440749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, false⟩,[213, 29, 248, 27, 250, 13, 22],⟨areaIndex (4,7,8),true,(145343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[211, 3, 249, 56, 44, 61, 21],⟨areaIndex (5,7,8),true,(100927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[211, 2, 32, 239, 211],⟨areaIndex (1,5,7),false,(86957/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(86957/250000)⟩, ⟨areaIndex (5,7,8),true,(100927/500000)⟩, ⟨areaIndex (4,7,8),true,(145343/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(440749/1000000)⟩, ⟨areaIndex (3,5,7),true,(323717/1000000)⟩, ⟨areaIndex (2,7,9),true,(35627/250000)⟩,
   ⟨areaIndex (2,3,4),false,(267613/1000000)⟩, ⟨areaIndex (2,4,5),false,(213451/250000)⟩, ⟨areaIndex (3,4,5),false,(500721/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(42797/62500)⟩, ⟨areaIndex (0,2,5),true,(35597/100000)⟩, ⟨areaIndex (1,2,4),true,(160803/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[212, 3, 33, 240, 246, 24, 14],⟨areaIndex (2,7,9),true,(9657/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[213, 222, 45, 17, 213],⟨areaIndex (1,5,8),false,(466071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[214, 223, 46, 18, 252, 52, 17],⟨areaIndex (2,3,8),true,(32671/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[215, 224, 47, 19, 62, 10],⟨areaIndex (2,5,8),false,(433859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[216, 225, 48, 20, 55, 17],⟨areaIndex (3,4,8),true,(133147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[217, 226, 49, 21, 59, 230, 58],⟨areaIndex (3,8,9),true,(78687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 9, 237, 33, 27, 16],⟨areaIndex (0,2,7),true,(20187/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[14, 10, 238, 34, 17, 26],⟨areaIndex (0,5,7),true,(222531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 229, 71, 49, 18, 27],⟨areaIndex (0,5,8),true,(92477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[16, 230, 72, 50, 20, 221],⟨areaIndex (1,4,8),false,(203007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[17, 231, 73, 51, 69, 82],⟨areaIndex (1,5,8),true,(332031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[18, 232, 74, 52, 18],⟨areaIndex (2,4,8),false,(205093/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(205093/500000)⟩, ⟨areaIndex (1,5,8),true,(332031/1000000)⟩, ⟨areaIndex (1,4,8),false,(203007/500000)⟩,
   ⟨areaIndex (0,5,8),true,(92477/500000)⟩, ⟨areaIndex (0,5,7),true,(222531/1000000)⟩, ⟨areaIndex (0,2,7),true,(20187/125000)⟩,
   ⟨areaIndex (3,8,9),true,(78687/500000)⟩, ⟨areaIndex (3,4,8),true,(133147/1000000)⟩, ⟨areaIndex (2,5,8),false,(433859/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32671/125000)⟩, ⟨areaIndex (1,5,8),false,(466071/1000000)⟩, ⟨areaIndex (2,7,9),true,(9657/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[8, 13, 240, 243, 227, 31, 265],⟨areaIndex (0,4,7),false,(407397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 14, 241, 244, 28, 10],⟨areaIndex (2,3,7),true,(20381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[10, 15, 242, 245, 64, 27, 9],⟨areaIndex (3,4,7),true,(44563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 16, 243, 246, 24, 239],⟨areaIndex (3,5,7),false,(371257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 17, 244, 247, 249, 69, 10],⟨areaIndex (3,7,9),true,(7187/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[13, 18, 245, 248, 5, 238],⟨areaIndex (4,7,8),false,(134/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[14, 19, 246, 249, 14],⟨areaIndex (5,7,8),false,(247859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[27, 240, 243, 14, 47, 48, 11],⟨areaIndex (0,7,8),true,(34919/200000)⟩⟩,
   .support 32 ⟨areaIndex (2,5,9), areaIndex (2,3,9), areaIndex (2,3,5), (110889/40000)⟩ [29, 228] ⟨areaIndex (2,5,9),false,(1981/2500)⟩, .regular ⟨.polynomial 33,[259, 22],⟨areaIndex (1,4,5),true,(100213/125000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 50, 8],⟨areaIndex (0,2,3),true,(454863/1000000)⟩⟩, .regular ⟨.polynomial 86,[16, 52, 50],⟨areaIndex (0,2,4),true,(78433/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(78433/125000)⟩, ⟨areaIndex (0,2,3),true,(454863/1000000)⟩, ⟨areaIndex (1,4,5),true,(100213/125000)⟩,
   ⟨areaIndex (2,5,9),false,(1981/2500)⟩, ⟨areaIndex (0,7,8),true,(34919/200000)⟩, ⟨areaIndex (5,7,8),false,(247859/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(134/625)⟩, ⟨areaIndex (3,7,9),true,(7187/50000)⟩, ⟨areaIndex (3,5,7),false,(371257/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(44563/250000)⟩, ⟨areaIndex (2,3,7),true,(20381/125000)⟩, ⟨areaIndex (0,4,7),false,(407397/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 87,[17, 4, 252],⟨areaIndex (0,2,8),true,(429091/1000000)⟩⟩, .regular ⟨.polynomial 36,[278, 16, 246],⟨areaIndex (0,4,5),true,(185477/500000)⟩⟩,
   .regular ⟨.polynomial 64,[60, 59, 30],⟨areaIndex (1,3,5),true,(342897/500000)⟩⟩, .regular ⟨.polynomial 37,[267, 265, 29],⟨areaIndex (1,4,8),true,(331343/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 259, 32],⟨areaIndex (2,3,5),true,(115953/200000)⟩⟩, .regular ⟨.polynomial 88,[56, 260, 32],⟨areaIndex (2,4,5),true,(381513/500000)⟩⟩,
   .regular ⟨.polynomial 38,[261, 258, 31],⟨areaIndex (2,5,8),true,(193927/500000)⟩⟩, .regular ⟨.polynomial 39,[262, 30, 53],⟨areaIndex (2,5,9),true,(462771/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 256, 253],⟨areaIndex (3,4,5),true,(319147/1000000)⟩⟩, .regular ⟨.polynomial 67,[11, 271, 273, 22, 23],⟨areaIndex (1,5,7),true,(32461/125000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 262, 9, 265, 30],⟨areaIndex (0,2,7),true,(84141/500000)⟩⟩, .regular ⟨.polynomial 4,[85, 3, 268, 5, 44],⟨areaIndex (2,4,9),true,(202433/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(202433/1000000)⟩, ⟨areaIndex (0,2,7),true,(84141/500000)⟩, ⟨areaIndex (1,5,7),true,(32461/125000)⟩,
   ⟨areaIndex (3,4,5),true,(319147/1000000)⟩, ⟨areaIndex (2,5,9),true,(462771/1000000)⟩, ⟨areaIndex (2,5,8),true,(193927/500000)⟩,
   ⟨areaIndex (2,4,5),true,(381513/500000)⟩, ⟨areaIndex (2,3,5),true,(115953/200000)⟩, ⟨areaIndex (1,4,8),true,(331343/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(342897/500000)⟩, ⟨areaIndex (0,4,5),true,(185477/500000)⟩, ⟨areaIndex (0,2,8),true,(429091/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 89,[13, 3, 84, 86, 45],⟨areaIndex (0,3,4),true,(138487/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 262, 0, 270, 43],⟨areaIndex (0,3,9),true,(10173/40000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 263, 271, 5, 44],⟨areaIndex (3,5,9),true,(156193/500000)⟩⟩, .regular ⟨.polynomial 6,[15, 6, 13, 89, 46],⟨areaIndex (0,3,4),true,(14903/50000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 265, 4, 7, 244],⟨areaIndex (2,3,4),true,(4063/25000)⟩⟩, .regular ⟨.polynomial 44,[51, 8, 15, 12, 48],⟨areaIndex (0,3,5),true,(384951/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[52, 3, 0, 10, 51],⟨areaIndex (0,5,9),true,(422553/1000000)⟩⟩, .regular ⟨.polynomial 45,[53, 46, 17, 274, 50],⟨areaIndex (0,5,7),true,(56041/250000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 265, 18, 13, 51],⟨areaIndex (0,5,8),true,(41457/200000)⟩⟩, .regular ⟨.polynomial 91,[256, 29, 11, 6, 18],⟨areaIndex (5,7,9),false,(20331/50000)⟩⟩,
   .regular ⟨.polynomial 73,[16, 7, 14, 13, 55],⟨areaIndex (4,5,9),true,(563781/1000000)⟩⟩, .regular ⟨.polynomial 92,[75, 50, 3, 32, 31],⟨areaIndex (0,4,7),true,(13117/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13117/50000)⟩, ⟨areaIndex (4,5,9),true,(563781/1000000)⟩, ⟨areaIndex (5,7,9),false,(20331/50000)⟩,
   ⟨areaIndex (0,5,8),true,(41457/200000)⟩, ⟨areaIndex (0,5,7),true,(56041/250000)⟩, ⟨areaIndex (0,5,9),true,(422553/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(384951/1000000)⟩, ⟨areaIndex (2,3,4),true,(4063/25000)⟩, ⟨areaIndex (0,3,4),true,(14903/50000)⟩,
   ⟨areaIndex (3,5,9),true,(156193/500000)⟩, ⟨areaIndex (0,3,9),true,(10173/40000)⟩, ⟨areaIndex (0,3,4),true,(138487/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 92,[35, 32, 4, 33, 51],⟨areaIndex (0,3,7),false,(50501/200000)⟩⟩, .regular ⟨.polynomial 93,[5, 32, 300, 53, 3],⟨areaIndex (0,3,7),true,(479/3125)⟩⟩,
   .regular ⟨.polynomial 93,[6, 33, 301, 54, 1],⟨areaIndex (5,7,9),true,(123417/500000)⟩⟩, .regular ⟨.polynomial 47,[291, 279, 289, 78, 33],⟨areaIndex (1,2,7),true,(139793/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[292, 53, 290, 55, 34],⟨areaIndex (1,5,7),true,(278741/1000000)⟩⟩, .regular ⟨.polynomial 94,[293, 54, 291, 56, 53],⟨areaIndex (4,7,8),true,(34363/200000)⟩⟩,
   .regular ⟨.polynomial 95,[285, 0, 282, 57, 35],⟨areaIndex (2,4,7),true,(114921/500000)⟩⟩, .regular ⟨.polynomial 96,[40, 4, 38, 58, 39],⟨areaIndex (4,7,9),true,(289157/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[5, 16, 39, 30, 17, 8, 40],⟨areaIndex (0,4,9),true,(562531/1000000)⟩⟩, .regular ⟨.polynomial 98,[66, 44, 16, 13, 24, 22, 27],⟨areaIndex (0,3,7),false,(247473/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[17, 14, 25, 23, 28, 8, 67],⟨areaIndex (0,4,7),true,(302437/1000000)⟩⟩, .regular ⟨.polynomial 99,[18, 310, 284, 24, 292, 0, 1],⟨areaIndex (2,4,9),true,(23797/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23797/100000)⟩, ⟨areaIndex (0,4,7),true,(302437/1000000)⟩, ⟨areaIndex (0,3,7),false,(247473/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(562531/1000000)⟩, ⟨areaIndex (4,7,9),true,(289157/1000000)⟩, ⟨areaIndex (2,4,7),true,(114921/500000)⟩,
   ⟨areaIndex (4,7,8),true,(34363/200000)⟩, ⟨areaIndex (1,5,7),true,(278741/1000000)⟩, ⟨areaIndex (1,2,7),true,(139793/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(123417/500000)⟩, ⟨areaIndex (0,3,7),true,(479/3125)⟩, ⟨areaIndex (0,3,7),false,(50501/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[31, 311, 21, 25, 293, 16, 39],⟨areaIndex (0,3,7),true,(80347/500000)⟩⟩, .regular ⟨.polynomial 13,[31, 312, 14, 26, 1, 17, 48],⟨areaIndex (2,5,9),true,(269/500)⟩⟩,
   .regular ⟨.polynomial 14,[21, 17, 29, 37, 33, 315, 69],⟨areaIndex (0,3,8),true,(131499/500000)⟩⟩, .regular ⟨.polynomial 77,[24, 38, 1, 0, 296, 18, 72],⟨areaIndex (0,8,9),true,(430539/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[304, 0, 302, 7, 36, 315, 280],⟨areaIndex (4,7,8),true,(36787/200000)⟩⟩, .regular ⟨.polynomial 78,[47, 281, 305, 1, 37, 316, 303],⟨areaIndex (0,4,9),false,(156377/200000)⟩⟩,
   .regular ⟨.polynomial 100,[33, 317, 69, 28, 51, 23, 50],⟨areaIndex (0,4,9),true,(146189/250000)⟩⟩, .regular ⟨.polynomial 49,[26, 14, 34, 15, 38, 307, 74],⟨areaIndex (1,3,7),true,(84231/500000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 306, 289, 16, 37, 308, 56],⟨areaIndex (1,5,7),true,(292629/1000000)⟩⟩, .regular ⟨.polynomial 101,[36, 307, 290, 1, 293, 309, 69],⟨areaIndex (3,4,8),true,(155239/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[26, 10, 321, 40, 27, 15, 285],⟨areaIndex (5,7,9),true,(25117/100000)⟩⟩, .regular ⟨.polynomial 52,[31, 302, 56, 81, 10, 41, 80],⟨areaIndex (0,4,7),true,(19513/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(19513/62500)⟩, ⟨areaIndex (5,7,9),true,(25117/100000)⟩, ⟨areaIndex (3,4,8),true,(155239/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(292629/1000000)⟩, ⟨areaIndex (1,3,7),true,(84231/500000)⟩, ⟨areaIndex (0,4,9),true,(146189/250000)⟩,
   ⟨areaIndex (0,4,9),false,(156377/200000)⟩, ⟨areaIndex (4,7,8),true,(36787/200000)⟩, ⟨areaIndex (0,8,9),true,(430539/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(131499/500000)⟩, ⟨areaIndex (2,5,9),true,(269/500)⟩, ⟨areaIndex (0,3,7),true,(80347/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 102,[16, 82, 323, 42, 5, 303, 59],⟨areaIndex (2,5,9),true,(22413/40000)⟩⟩, .regular ⟨.polynomial 17,[51, 301, 294, 21, 45, 304, 71],⟨areaIndex (2,4,7),true,(253983/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[77, 320, 5, 14, 314, 1, 286],⟨areaIndex (2,7,9),true,(184597/1000000)⟩⟩, .regular ⟨.polynomial 104,[9, 59, 3, 36, 326, 42, 33],⟨areaIndex (4,7,9),false,(423613/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[79, 309, 307, 301, 2, 37, 83],⟨areaIndex (3,7,9),true,(18883/125000)⟩⟩, .regular ⟨.polynomial 55,[38, 3, 4, 62, 310, 80, 86],⟨areaIndex (4,7,9),true,(32159/100000)⟩⟩,
   .regular ⟨.polynomial 106,[7, 8, 1, 299, 39, 13, 62],⟨areaIndex (4,8,9),true,(148817/500000)⟩⟩, .regular ⟨.polynomial 81,[38, 8, 304, 310, 312, 82, 63],⟨areaIndex (2,4,9),true,(48731/200000)⟩⟩,
   .regular ⟨.polynomial 57,[305, 49, 0, 304, 313, 301, 86],⟨areaIndex (5,8,9),true,(251779/1000000)⟩⟩, .regular ⟨.polynomial 58,[51, 332, 55, 6, 91, 3, 296],⟨areaIndex (5,7,9),true,(288023/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[294, 322, 13],⟨areaIndex (4,5,7),false,(123987/250000)⟩⟩, .regular ⟨.polynomial 108,[0, 7, 1],⟨areaIndex (4,5,9),false,(315769/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(315769/500000)⟩, ⟨areaIndex (4,5,7),false,(123987/250000)⟩, ⟨areaIndex (5,7,9),true,(288023/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(251779/1000000)⟩, ⟨areaIndex (2,4,9),true,(48731/200000)⟩, ⟨areaIndex (4,8,9),true,(148817/500000)⟩,
   ⟨areaIndex (4,7,9),true,(32159/100000)⟩, ⟨areaIndex (3,7,9),true,(18883/125000)⟩, ⟨areaIndex (4,7,9),false,(423613/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(184597/1000000)⟩, ⟨areaIndex (2,4,7),true,(253983/1000000)⟩, ⟨areaIndex (2,5,9),true,(22413/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[0, 5, 3],⟨areaIndex (4,5,8),false,(657/8000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(657/8000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 306) (u := 0)
    (index := areaIndex (4,5,8)) (low := (93/1000))
    (high := (657/8000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmppStage0
