module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287101/1000000)), ((21139/200000),(245073/500000)), ((248563/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((220743/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264763/1000000),(702849/1000000)), ((291259/1000000),(659371/1000000)), ((270577/1000000),(907/1000)), ((67361/125000),(907/1000)), ((333059/500000),(1)), ((119863/1000000),(58791/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(373691623637/500000000000)⟩, ⟨areaIndex (4,5,7),false,(120192502353/250000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(286750450499/500000000000)⟩, ⟨areaIndex (2,3,4),false,(857901917/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(833589700723/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(14911419027/50000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(384745768469/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(66765750713/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (373691623637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (120192502353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286750450499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (857901917/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (833589700723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (14911419027/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (384745768469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (66765750713/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 2 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 8 0 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 1 2 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 1 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (5,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 0 3 4 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 7 2 3 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (2,5,8) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,4,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 7 1 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 20],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 51, 28],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 45, 29],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 30, 21],⟨areaIndex (3,8,9),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 4,[52, 48, 50, 49, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 33, 58, 50, 17],⟨areaIndex (1,3,7),true,(125719/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 33, 58, 45, 18],⟨areaIndex (2,3,8),true,(60481/500000)⟩⟩, .regular ⟨.polynomial 7,[66, 33, 62, 45, 11],⟨areaIndex (0,3,9),true,(40521/250000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 34, 0, 35, 20],⟨areaIndex (3,8,9),true,(5473/50000)⟩⟩, .regular ⟨.polynomial 9,[4, 35, 54, 47, 13],⟨areaIndex (1,3,9),true,(54069/500000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 39, 61, 55, 22],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 11,[66, 29, 60, 38, 13],⟨areaIndex (0,4,8),true,(33241/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(33241/250000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,9),true,(54069/500000)⟩,
   ⟨areaIndex (3,8,9),true,(5473/50000)⟩, ⟨areaIndex (0,3,9),true,(40521/250000)⟩, ⟨areaIndex (2,3,8),true,(60481/500000)⟩,
   ⟨areaIndex (1,3,7),true,(125719/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,8,9),false,(127/250)⟩,
   ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 30, 54, 39, 14],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 77, 54, 72, 60, 66, 11],⟨areaIndex (1,2,7),true,(97823/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 78, 55, 69, 1, 67, 12],⟨areaIndex (1,4,7),true,(68437/500000)⟩⟩, .regular ⟨.polynomial 15,[70, 56, 43, 76, 68, 2, 12],⟨areaIndex (0,4,7),true,(72437/500000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 33, 73, 57, 78, 48, 15],⟨areaIndex (1,2,5),true,(6513/62500)⟩⟩, .regular ⟨.polynomial 17,[81, 37, 72, 58, 80, 39, 24],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩,
   .regular ⟨.polynomial 18,[30, 6, 45],⟨areaIndex (0,3,8),false,(622877/1000000)⟩⟩, .regular ⟨.polynomial 19,[72, 1, 41],⟨areaIndex (0,3,8),true,(3561/12500)⟩⟩,
   .regular ⟨.polynomial 20,[6, 5, 56],⟨areaIndex (1,2,4),true,(327697/1000000)⟩⟩, .regular ⟨.polynomial 21,[28, 8, 48],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 63, 44],⟨areaIndex (1,3,8),true,(311719/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 58, 50],⟨areaIndex (2,3,4),true,(153481/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(153481/500000)⟩, ⟨areaIndex (1,3,8),true,(311719/1000000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩,
   ⟨areaIndex (1,2,4),true,(327697/1000000)⟩, ⟨areaIndex (0,3,8),true,(3561/12500)⟩, ⟨areaIndex (0,3,8),false,(622877/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(309/3125)⟩, ⟨areaIndex (1,2,5),true,(6513/62500)⟩, ⟨areaIndex (0,4,7),true,(72437/500000)⟩,
   ⟨areaIndex (1,4,7),true,(68437/500000)⟩, ⟨areaIndex (1,2,7),true,(97823/1000000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 15, 42],⟨areaIndex (3,4,9),true,(14773/50000)⟩⟩, .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(346519/500000)⟩⟩, .regular ⟨.polynomial 26,[64],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[40, 56, 12, 81, 87, 4],⟨areaIndex (2,3,7),true,(12141/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[41, 56, 17, 9, 92, 36],⟨areaIndex (1,4,8),false,(242303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[42, 57, 18, 10, 89, 6],⟨areaIndex (2,3,8),true,(132279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[43, 58, 19, 11, 23, 6],⟨areaIndex (3,8,9),true,(116917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[13, 54, 14, 85, 92, 22, 72],⟨areaIndex (1,7,9),true,(61587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[14, 55, 15, 86, 84, 62, 54],⟨areaIndex (4,5,7),true,(61263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 61, 21, 11, 96, 88, 85],⟨areaIndex (0,5,8),true,(60059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[13, 57, 76, 29, 98, 90, 23],⟨areaIndex (0,4,7),true,(192353/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(192353/1000000)⟩, ⟨areaIndex (0,5,8),true,(60059/500000)⟩, ⟨areaIndex (4,5,7),true,(61263/500000)⟩,
   ⟨areaIndex (1,7,9),true,(61587/500000)⟩, ⟨areaIndex (3,8,9),true,(116917/1000000)⟩, ⟨areaIndex (2,3,8),true,(132279/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(242303/500000)⟩, ⟨areaIndex (2,3,7),true,(12141/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(346519/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(14773/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[14, 58, 77, 30, 98, 90, 1],⟨areaIndex (0,5,7),true,(15483/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 64, 72, 6, 96, 49],⟨areaIndex (0,3,8),false,(297707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 65, 73, 7, 47, 46],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 64, 73, 10, 104, 103, 101],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[14, 65, 74, 11, 14],⟨areaIndex (2,3,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 7, 75, 77, 79, 16, 64],⟨areaIndex (3,7,9),true,(18141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[15, 8, 76, 78, 72, 60, 57],⟨areaIndex (7,8,9),true,(117959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[46, 64, 67, 70, 17, 16],⟨areaIndex (2,5,8),false,(599547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[46, 62, 12, 71, 51, 34],⟨areaIndex (1,3,8),false,(64013/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 63, 13, 72, 16, 81, 76],⟨areaIndex (2,7,8),true,(96807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[46, 62, 65, 12, 104, 103, 102],⟨areaIndex (0,2,7),true,(129303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[47, 63, 66, 13, 26, 30, 93],⟨areaIndex (1,2,7),true,(61799/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(61799/500000)⟩, ⟨areaIndex (0,2,7),true,(129303/1000000)⟩, ⟨areaIndex (2,7,8),true,(96807/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(64013/100000)⟩, ⟨areaIndex (2,5,8),false,(599547/1000000)⟩, ⟨areaIndex (7,8,9),true,(117959/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(18141/125000)⟩, ⟨areaIndex (2,3,7),false,(107/200)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(332621/500000)⟩, ⟨areaIndex (0,3,8),false,(297707/500000)⟩, ⟨areaIndex (0,5,7),true,(15483/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[30, 68],⟨areaIndex (0,3,4),true,(69873/100000)⟩⟩, .regular ⟨.polynomial 27,[2, 13, 85],⟨areaIndex (0,2,4),true,(6479/15625)⟩⟩,
   .regular ⟨.polynomial 28,[62, 103, 14],⟨areaIndex (3,4,7),false,(17609/31250)⟩⟩, .regular ⟨.polynomial 29,[104, 14, 76],⟨areaIndex (0,3,5),true,(38733/125000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 37, 88],⟨areaIndex (1,2,4),true,(5523/15625)⟩⟩, .regular ⟨.polynomial 31,[5, 94, 7],⟨areaIndex (1,2,8),true,(62681/200000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 21, 73],⟨areaIndex (1,4,9),true,(44131/125000)⟩⟩, .regular ⟨.polynomial 33,[96, 22, 12],⟨areaIndex (1,8,9),true,(334133/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 91, 83],⟨areaIndex (2,3,4),true,(318279/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 91, 23],⟨areaIndex (2,4,5),true,(154263/500000)⟩⟩,
   .regular ⟨.polynomial 3,[85, 26, 76],⟨areaIndex (3,4,9),true,(302917/1000000)⟩⟩, .regular ⟨.polynomial 36,[84, 17, 75],⟨areaIndex (3,5,9),true,(41391/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(41391/125000)⟩, ⟨areaIndex (3,4,9),true,(302917/1000000)⟩, ⟨areaIndex (2,4,5),true,(154263/500000)⟩,
   ⟨areaIndex (2,3,4),true,(318279/1000000)⟩, ⟨areaIndex (1,8,9),true,(334133/1000000)⟩, ⟨areaIndex (1,4,9),true,(44131/125000)⟩,
   ⟨areaIndex (1,2,8),true,(62681/200000)⟩, ⟨areaIndex (1,2,4),true,(5523/15625)⟩, ⟨areaIndex (0,3,5),true,(38733/125000)⟩,
   ⟨areaIndex (3,4,7),false,(17609/31250)⟩, ⟨areaIndex (0,2,4),true,(6479/15625)⟩, ⟨areaIndex (0,3,4),true,(69873/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[77, 76, 17],⟨areaIndex (5,8,9),true,(303959/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 51, 107, 106, 66],⟨areaIndex (1,2,3),true,(114911/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 89, 42, 5, 74],⟨areaIndex (2,3,8),true,(136077/1000000)⟩⟩, .regular ⟨.polynomial 7,[122, 4, 14, 101, 35],⟨areaIndex (0,3,9),true,(202329/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 5, 109, 102, 36],⟨areaIndex (1,3,9),true,(27559/200000)⟩⟩, .regular ⟨.polynomial 38,[16, 85, 29, 92, 14],⟨areaIndex (0,4,8),true,(147067/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 84, 11, 93, 68],⟨areaIndex (1,4,8),true,(14031/100000)⟩⟩, .regular ⟨.polynomial 39,[44, 85, 11, 94, 37],⟨areaIndex (3,8,9),true,(15493/125000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 132, 109, 19, 1, 121, 30],⟨areaIndex (1,4,7),true,(154663/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 100, 10, 22, 5, 105, 79],⟨areaIndex (2,3,7),true,(2183/15625)⟩⟩,
   .regular ⟨.polynomial 41,[10, 106, 103, 98, 108, 36, 44],⟨areaIndex (4,7,9),true,(94503/1000000)⟩⟩, .regular ⟨.polynomial 17,[135, 91, 22, 112, 134, 93, 78],⟨areaIndex (0,7,8),true,(24843/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24843/250000)⟩, ⟨areaIndex (4,7,9),true,(94503/1000000)⟩, ⟨areaIndex (2,3,7),true,(2183/15625)⟩,
   ⟨areaIndex (1,4,7),true,(154663/1000000)⟩, ⟨areaIndex (3,8,9),true,(15493/125000)⟩, ⟨areaIndex (1,4,8),true,(14031/100000)⟩,
   ⟨areaIndex (0,4,8),true,(147067/1000000)⟩, ⟨areaIndex (1,3,9),true,(27559/200000)⟩, ⟨areaIndex (0,3,9),true,(202329/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136077/1000000)⟩, ⟨areaIndex (1,2,3),true,(114911/1000000)⟩, ⟨areaIndex (5,8,9),true,(303959/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[125, 0, 94],⟨areaIndex (0,3,8),true,(71343/250000)⟩⟩, .regular ⟨.polynomial 20,[25, 4, 109],⟨areaIndex (1,2,4),true,(371261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 109, 101],⟨areaIndex (2,3,4),true,(322077/1000000)⟩⟩, .regular ⟨.polynomial 24,[102, 7, 93],⟨areaIndex (3,4,9),true,(38743/125000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [22, 32] ⟨areaIndex (1,2,5),true,(2027/15625)⟩, .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 32] ⟨areaIndex (1,2,3),true,(23459/200000)⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,5),false,(677923/1000000)⟩⟩, .regular ⟨.polynomial 26,[21],⟨areaIndex (2,3,4),false,(345737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[92, 107, 14, 7, 139, 5],⟨areaIndex (2,3,8),true,(68769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[93, 108, 15, 8, 17, 5],⟨areaIndex (3,8,9),true,(126367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[44, 104, 10, 135, 147, 4, 28],⟨areaIndex (1,2,7),true,(3287/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[45, 105, 11, 136, 143, 18, 27],⟨areaIndex (1,7,9),true,(138139/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(138139/1000000)⟩, ⟨areaIndex (1,2,7),true,(3287/25000)⟩, ⟨areaIndex (3,8,9),true,(126367/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(68769/500000)⟩, ⟨areaIndex (2,3,4),false,(345737/500000)⟩, ⟨areaIndex (2,4,5),false,(677923/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23459/200000)⟩, ⟨areaIndex (1,2,5),true,(2027/15625)⟩, ⟨areaIndex (3,4,9),true,(38743/125000)⟩,
   ⟨areaIndex (2,3,4),true,(322077/1000000)⟩, ⟨areaIndex (1,2,4),true,(371261/1000000)⟩, ⟨areaIndex (0,3,8),true,(71343/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[45, 38, 125, 1, 73, 26, 105],⟨areaIndex (4,5,7),true,(31429/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 112, 18, 62, 147, 33, 136],⟨areaIndex (0,5,8),true,(7939/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[41, 108, 127, 80, 149, 37, 20],⟨areaIndex (0,4,7),true,(99989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[42, 109, 128, 81, 149, 35, 1],⟨areaIndex (0,5,7),true,(32797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 115, 123, 7, 147, 100],⟨areaIndex (0,3,8),false,(36537/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 116, 124, 8, 98, 97],⟨areaIndex (1,2,8),false,(660517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 5, 124, 126, 128, 14, 30],⟨areaIndex (3,7,9),true,(38857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[12, 6, 125, 127, 121, 109, 30],⟨areaIndex (7,8,9),true,(6097/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[41, 112, 114, 119, 40, 143, 4],⟨areaIndex (0,5,8),true,(67547/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[95, 111, 11, 120, 100, 28],⟨areaIndex (1,3,8),false,(159039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[96, 112, 12, 121, 24, 130, 125],⟨areaIndex (2,7,8),true,(99259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[95, 111, 24, 10, 45, 152, 151],⟨areaIndex (0,2,7),true,(4157/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4157/31250)⟩, ⟨areaIndex (2,7,8),true,(99259/1000000)⟩, ⟨areaIndex (1,3,8),false,(159039/250000)⟩,
   ⟨areaIndex (0,5,8),true,(67547/500000)⟩, ⟨areaIndex (7,8,9),true,(6097/50000)⟩, ⟨areaIndex (3,7,9),true,(38857/250000)⟩,
   ⟨areaIndex (1,2,8),false,(660517/1000000)⟩, ⟨areaIndex (0,3,8),false,(36537/62500)⟩, ⟨areaIndex (0,5,7),true,(32797/250000)⟩,
   ⟨areaIndex (0,4,7),true,(99989/500000)⟩, ⟨areaIndex (0,5,8),true,(7939/62500)⟩, ⟨areaIndex (4,5,7),true,(31429/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[96, 112, 25, 11, 22, 19, 142],⟨areaIndex (1,2,7),true,(132269/1000000)⟩⟩, .regular ⟨.polynomial 0,[25, 117],⟨areaIndex (0,3,4),true,(349611/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 11, 134],⟨areaIndex (0,2,4),true,(213001/500000)⟩⟩, .regular ⟨.polynomial 28,[111, 152, 12],⟨areaIndex (3,4,7),false,(555863/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[153, 12, 125],⟨areaIndex (0,3,5),true,(79297/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 32, 137],⟨areaIndex (1,2,4),true,(94983/250000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 143, 7],⟨areaIndex (1,2,8),true,(20283/62500)⟩⟩, .regular ⟨.polynomial 32,[34, 19, 32],⟨areaIndex (1,4,9),true,(77461/200000)⟩⟩,
   .regular ⟨.polynomial 33,[145, 20, 12],⟨areaIndex (1,8,9),true,(353079/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 140, 132],⟨areaIndex (2,3,4),true,(161769/500000)⟩⟩,
   .regular ⟨.polynomial 35,[142, 140, 21],⟨areaIndex (2,4,5),true,(77929/250000)⟩⟩, .regular ⟨.polynomial 3,[134, 25, 125],⟨areaIndex (3,4,9),true,(312367/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(312367/1000000)⟩, ⟨areaIndex (2,4,5),true,(77929/250000)⟩, ⟨areaIndex (2,3,4),true,(161769/500000)⟩,
   ⟨areaIndex (1,8,9),true,(353079/1000000)⟩, ⟨areaIndex (1,4,9),true,(77461/200000)⟩, ⟨areaIndex (1,2,8),true,(20283/62500)⟩,
   ⟨areaIndex (1,2,4),true,(94983/250000)⟩, ⟨areaIndex (0,3,5),true,(79297/250000)⟩, ⟨areaIndex (3,4,7),false,(555863/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(213001/500000)⟩, ⟨areaIndex (0,3,4),true,(349611/500000)⟩, ⟨areaIndex (1,2,7),true,(132269/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[133, 17, 124],⟨areaIndex (3,5,9),true,(85357/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 44, 155, 154, 114],⟨areaIndex (1,2,3),true,(13071/100000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 148, 156, 4, 119],⟨areaIndex (2,4,9),true,(94269/1000000)⟩⟩, .regular ⟨.polynomial 6,[170, 138, 38, 5, 123],⟨areaIndex (2,3,8),true,(13803/100000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 4, 14, 150, 32],⟨areaIndex (0,3,9),true,(42937/200000)⟩⟩, .regular ⟨.polynomial 8,[40, 5, 0, 140, 125],⟨areaIndex (3,8,9),true,(25707/200000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 6, 159, 152, 34],⟨areaIndex (1,3,9),true,(76193/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 142, 17, 150, 35],⟨areaIndex (0,4,8),true,(151337/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[161, 134, 12, 143, 118],⟨areaIndex (1,4,8),true,(144901/1000000)⟩⟩, .regular ⟨.polynomial 14,[137, 181, 158, 19, 0, 170, 28],⟨areaIndex (1,4,7),true,(79167/500000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 149, 10, 22, 5, 154, 128],⟨areaIndex (2,3,7),true,(143779/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 155, 152, 147, 157, 34, 93],⟨areaIndex (4,7,9),true,(96243/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(96243/1000000)⟩, ⟨areaIndex (2,3,7),true,(143779/1000000)⟩, ⟨areaIndex (1,4,7),true,(79167/500000)⟩,
   ⟨areaIndex (1,4,8),true,(144901/1000000)⟩, ⟨areaIndex (0,4,8),true,(151337/1000000)⟩, ⟨areaIndex (1,3,9),true,(76193/500000)⟩,
   ⟨areaIndex (3,8,9),true,(25707/200000)⟩, ⟨areaIndex (0,3,9),true,(42937/200000)⟩, ⟨areaIndex (2,3,8),true,(13803/100000)⟩,
   ⟨areaIndex (2,4,9),true,(94269/1000000)⟩, ⟨areaIndex (1,2,3),true,(13071/100000)⟩, ⟨areaIndex (3,5,9),true,(85357/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[184, 140, 22, 161, 183, 142, 127],⟨areaIndex (0,7,8),true,(99423/1000000)⟩⟩, .regular ⟨.polynomial 19,[174, 0, 143],⟨areaIndex (0,3,8),true,(285423/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 157, 149],⟨areaIndex (2,3,4),true,(32403/100000)⟩⟩, .regular ⟨.polynomial 24,[150, 9, 141],⟨areaIndex (3,4,9),true,(62907/200000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [23, 98] ⟨areaIndex (0,2,5),true,(93637/1000000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(67597/100000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(172071/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[139, 154, 11, 5, 186, 4],⟨areaIndex (2,3,8),true,(69107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[140, 155, 12, 6, 184, 166, 17],⟨areaIndex (2,8,9),true,(46713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[141, 156, 13, 7, 16, 5],⟨areaIndex (3,8,9),true,(129283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[41, 152, 9, 183, 195, 20, 27],⟨areaIndex (1,2,7),true,(68123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[42, 153, 10, 184, 191, 16, 26],⟨areaIndex (1,7,9),true,(72237/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(72237/500000)⟩, ⟨areaIndex (1,2,7),true,(68123/500000)⟩, ⟨areaIndex (3,8,9),true,(129283/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(46713/500000)⟩, ⟨areaIndex (2,3,8),true,(69107/500000)⟩, ⟨areaIndex (2,3,4),false,(172071/250000)⟩,
   ⟨areaIndex (2,4,5),false,(67597/100000)⟩, ⟨areaIndex (0,2,5),true,(93637/1000000)⟩, ⟨areaIndex (3,4,9),true,(62907/200000)⟩,
   ⟨areaIndex (2,3,4),true,(32403/100000)⟩, ⟨areaIndex (0,3,8),true,(285423/1000000)⟩, ⟨areaIndex (0,7,8),true,(99423/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[140, 168, 14, 1, 27, 3, 150],⟨areaIndex (7,8,9),true,(6213/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 38, 174, 2, 122, 26, 154],⟨areaIndex (4,5,7),true,(63233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[141, 162, 16, 128, 180, 172, 23],⟨areaIndex (2,7,9),true,(46589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[41, 157, 176, 129, 198, 37, 19],⟨areaIndex (0,4,7),true,(100741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[42, 158, 177, 130, 198, 35, 43],⟨areaIndex (0,5,7),true,(33523/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 164, 172, 9, 196, 149],⟨areaIndex (0,3,8),false,(583367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 165, 173, 10, 147, 146],⟨areaIndex (1,2,8),false,(659983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 5, 173, 175, 177, 15, 30],⟨areaIndex (3,7,9),true,(157657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[40, 160, 162, 167, 39, 191, 3],⟨areaIndex (0,5,8),true,(137383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[143, 159, 11, 168, 148, 26],⟨areaIndex (1,3,8),false,(634201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[144, 160, 12, 169, 23, 178, 7],⟨areaIndex (2,7,8),true,(24957/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[143, 159, 23, 9, 44, 18, 199],⟨areaIndex (0,2,7),true,(67259/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(67259/500000)⟩, ⟨areaIndex (2,7,8),true,(24957/250000)⟩, ⟨areaIndex (1,3,8),false,(634201/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137383/1000000)⟩, ⟨areaIndex (3,7,9),true,(157657/1000000)⟩, ⟨areaIndex (1,2,8),false,(659983/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(583367/1000000)⟩, ⟨areaIndex (0,5,7),true,(33523/250000)⟩, ⟨areaIndex (0,4,7),true,(100741/500000)⟩,
   ⟨areaIndex (2,7,9),true,(46589/500000)⟩, ⟨areaIndex (4,5,7),true,(63233/500000)⟩, ⟨areaIndex (7,8,9),true,(6213/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[23, 164],⟨areaIndex (0,3,4),true,(699273/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 9, 181],⟨areaIndex (0,2,4),true,(429/1000)⟩⟩,
   .regular ⟨.polynomial 28,[158, 199, 10],⟨areaIndex (3,4,7),false,(554359/1000000)⟩⟩, .regular ⟨.polynomial 29,[200, 10, 172],⟨areaIndex (0,3,5),true,(80023/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 30, 184],⟨areaIndex (1,2,4),true,(19379/50000)⟩⟩, .regular ⟨.polynomial 31,[18, 190, 6],⟨areaIndex (1,2,8),true,(164537/500000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 18, 30],⟨areaIndex (1,4,9),true,(399051/1000000)⟩⟩, .regular ⟨.polynomial 33,[192, 19, 18],⟨areaIndex (1,8,9),true,(180867/500000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 187, 179],⟨areaIndex (2,3,4),true,(162107/500000)⟩⟩, .regular ⟨.polynomial 35,[189, 187, 19],⟨areaIndex (2,4,5),true,(156233/500000)⟩⟩,
   .regular ⟨.polynomial 3,[181, 24, 172],⟨areaIndex (3,4,9),true,(315283/1000000)⟩⟩, .regular ⟨.polynomial 36,[180, 15, 171],⟨areaIndex (3,5,9),true,(343657/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(343657/1000000)⟩, ⟨areaIndex (3,4,9),true,(315283/1000000)⟩, ⟨areaIndex (2,4,5),true,(156233/500000)⟩,
   ⟨areaIndex (2,3,4),true,(162107/500000)⟩, ⟨areaIndex (1,8,9),true,(180867/500000)⟩, ⟨areaIndex (1,4,9),true,(399051/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(164537/500000)⟩, ⟨areaIndex (1,2,4),true,(19379/50000)⟩, ⟨areaIndex (0,3,5),true,(80023/250000)⟩,
   ⟨areaIndex (3,4,7),false,(554359/1000000)⟩, ⟨areaIndex (0,2,4),true,(429/1000)⟩, ⟨areaIndex (0,3,4),true,(699273/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[7, 41, 202, 201, 161],⟨areaIndex (1,2,3),true,(34553/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 195, 203, 4, 166],⟨areaIndex (2,4,9),true,(11923/125000)⟩⟩,
   .regular ⟨.polynomial 6,[217, 185, 36, 5, 170],⟨areaIndex (2,3,8),true,(34569/250000)⟩⟩, .regular ⟨.polynomial 7,[218, 4, 14, 197, 32],⟨areaIndex (0,3,9),true,(108409/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 5, 0, 187, 172],⟨areaIndex (3,8,9),true,(16221/125000)⟩⟩, .regular ⟨.polynomial 9,[4, 6, 206, 199, 34],⟨areaIndex (1,3,9),true,(157083/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 189, 17, 197, 35],⟨areaIndex (0,4,8),true,(3049/20000)⟩⟩, .regular ⟨.polynomial 12,[208, 181, 12, 190, 165],⟨areaIndex (1,4,8),true,(5859/40000)⟩⟩,
   .regular ⟨.polynomial 14,[184, 228, 205, 19, 0, 217, 26],⟨areaIndex (1,4,7),true,(79463/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 30, 10, 21, 5, 201, 175],⟨areaIndex (2,3,7),true,(145127/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 202, 199, 194, 204, 32, 140],⟨areaIndex (4,7,9),true,(96627/1000000)⟩⟩, .regular ⟨.polynomial 17,[231, 187, 22, 208, 230, 189, 174],⟨areaIndex (0,7,8),true,(99429/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99429/1000000)⟩, ⟨areaIndex (4,7,9),true,(96627/1000000)⟩, ⟨areaIndex (2,3,7),true,(145127/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(79463/500000)⟩, ⟨areaIndex (1,4,8),true,(5859/40000)⟩, ⟨areaIndex (0,4,8),true,(3049/20000)⟩,
   ⟨areaIndex (1,3,9),true,(157083/1000000)⟩, ⟨areaIndex (3,8,9),true,(16221/125000)⟩, ⟨areaIndex (0,3,9),true,(108409/500000)⟩,
   ⟨areaIndex (2,3,8),true,(34569/250000)⟩, ⟨areaIndex (2,4,9),true,(11923/125000)⟩, ⟨areaIndex (1,2,3),true,(34553/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[221, 0, 190],⟨areaIndex (0,3,8),true,(285429/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 204, 196],⟨areaIndex (2,3,4),true,(81069/250000)⟩⟩,
   .regular ⟨.polynomial 24,[197, 9, 188],⟨areaIndex (3,4,9),true,(39471/125000)⟩⟩, .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [23, 145] ⟨areaIndex (0,2,5),true,(47247/500000)⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(168931/250000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(343767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[186, 201, 11, 5, 186],⟨areaIndex (0,4,8),false,(117603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[187, 202, 12, 6, 238, 182],⟨areaIndex (1,4,8),false,(121007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[188, 203, 13, 7, 235, 6],⟨areaIndex (2,3,8),true,(138299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[189, 204, 14, 8, 233, 215, 19],⟨areaIndex (2,8,9),true,(93801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[190, 205, 15, 9, 18, 7],⟨areaIndex (3,8,9),true,(64967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[41, 201, 11, 232, 244, 22, 29],⟨areaIndex (1,2,7),true,(6917/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6917/50000)⟩, ⟨areaIndex (3,8,9),true,(64967/500000)⟩, ⟨areaIndex (2,8,9),true,(93801/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(138299/1000000)⟩, ⟨areaIndex (1,4,8),false,(121007/250000)⟩, ⟨areaIndex (0,4,8),false,(117603/250000)⟩,
   ⟨areaIndex (2,3,4),false,(343767/500000)⟩, ⟨areaIndex (2,4,5),false,(168931/250000)⟩, ⟨areaIndex (0,2,5),true,(47247/500000)⟩,
   ⟨areaIndex (3,4,9),true,(39471/125000)⟩, ⟨areaIndex (2,3,4),true,(81069/250000)⟩, ⟨areaIndex (0,3,8),true,(285429/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[42, 202, 12, 233, 240, 18, 28],⟨areaIndex (1,7,9),true,(146763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[189, 217, 16, 1, 29, 3, 199],⟨areaIndex (7,8,9),true,(1003/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 39, 223, 2, 171, 28, 203],⟨areaIndex (4,5,7),true,(63307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[190, 211, 18, 177, 229, 221, 25],⟨areaIndex (2,7,9),true,(18667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[42, 206, 225, 178, 247, 39, 21],⟨areaIndex (0,4,7),true,(101003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[43, 207, 226, 179, 247, 37, 44],⟨areaIndex (0,5,7),true,(135099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 213, 221, 9, 245, 198],⟨areaIndex (0,3,8),false,(291539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 214, 222, 10, 196, 195],⟨areaIndex (1,2,8),false,(41241/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 5, 222, 224, 226, 17, 32],⟨areaIndex (3,7,9),true,(158157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[42, 209, 211, 216, 41, 240, 3],⟨areaIndex (0,5,8),true,(138159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[192, 208, 11, 217, 197, 28],⟨areaIndex (1,3,8),false,(633571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[193, 209, 12, 218, 25, 227, 7],⟨areaIndex (2,7,8),true,(10003/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10003/100000)⟩, ⟨areaIndex (1,3,8),false,(633571/1000000)⟩, ⟨areaIndex (0,5,8),true,(138159/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(158157/1000000)⟩, ⟨areaIndex (1,2,8),false,(41241/62500)⟩, ⟨areaIndex (0,3,8),false,(291539/500000)⟩,
   ⟨areaIndex (0,5,7),true,(135099/1000000)⟩, ⟨areaIndex (0,4,7),true,(101003/500000)⟩, ⟨areaIndex (2,7,9),true,(18667/200000)⟩,
   ⟨areaIndex (4,5,7),true,(63307/500000)⟩, ⟨areaIndex (7,8,9),true,(1003/8000)⟩, ⟨areaIndex (1,7,9),true,(146763/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[192, 208, 25, 9, 46, 20, 248],⟨areaIndex (0,2,7),true,(135003/1000000)⟩⟩, .regular ⟨.polynomial 0,[25, 213],⟨areaIndex (0,3,4),true,(699279/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 9, 230],⟨areaIndex (0,2,4),true,(430009/1000000)⟩⟩, .regular ⟨.polynomial 28,[207, 248, 10],⟨areaIndex (3,4,7),false,(110767/200000)⟩⟩,
   .regular ⟨.polynomial 29,[249, 10, 221],⟨areaIndex (0,3,5),true,(321099/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 32, 233],⟨areaIndex (1,2,4),true,(195133/500000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 239, 6],⟨areaIndex (1,2,8),true,(33137/100000)⟩⟩, .regular ⟨.polynomial 32,[34, 18, 32],⟨areaIndex (1,4,9),true,(100579/250000)⟩⟩,
   .regular ⟨.polynomial 33,[241, 19, 18],⟨areaIndex (1,8,9),true,(182569/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 236, 228],⟨areaIndex (2,3,4),true,(324299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[238, 236, 19],⟨areaIndex (2,4,5),true,(156307/500000)⟩⟩, .regular ⟨.polynomial 3,[230, 24, 221],⟨areaIndex (3,4,9),true,(157967/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(157967/500000)⟩, ⟨areaIndex (2,4,5),true,(156307/500000)⟩, ⟨areaIndex (2,3,4),true,(324299/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(182569/500000)⟩, ⟨areaIndex (1,4,9),true,(100579/250000)⟩, ⟨areaIndex (1,2,8),true,(33137/100000)⟩,
   ⟨areaIndex (1,2,4),true,(195133/500000)⟩, ⟨areaIndex (0,3,5),true,(321099/1000000)⟩, ⟨areaIndex (3,4,7),false,(110767/200000)⟩,
   ⟨areaIndex (0,2,4),true,(430009/1000000)⟩, ⟨areaIndex (0,3,4),true,(699279/1000000)⟩, ⟨areaIndex (0,2,7),true,(135003/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[229, 15, 220],⟨areaIndex (3,5,9),true,(344157/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 43, 251, 250, 210],⟨areaIndex (1,2,3),true,(140719/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 244, 252, 4, 215],⟨areaIndex (2,4,9),true,(19151/200000)⟩⟩, .regular ⟨.polynomial 6,[266, 234, 38, 5, 219],⟨areaIndex (2,3,8),true,(138307/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[267, 4, 14, 246, 34],⟨areaIndex (0,3,9),true,(54327/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 5, 254, 247, 35],⟨areaIndex (1,3,9),true,(158537/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 237, 16, 245, 36],⟨areaIndex (0,4,8),true,(76377/500000)⟩⟩, .regular ⟨.polynomial 12,[256, 229, 11, 238, 213],⟨areaIndex (1,4,8),true,(4591/31250)⟩⟩,
   .regular ⟨.polynomial 39,[189, 230, 11, 239, 36],⟨areaIndex (3,8,9),true,(130049/1000000)⟩⟩, .regular ⟨.polynomial 14,[233, 277, 254, 19, 1, 266, 26],⟨areaIndex (1,4,7),true,(6363/40000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 30, 10, 21, 5, 250, 224],⟨areaIndex (2,3,7),true,(72789/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 251, 248, 243, 253, 32, 189],⟨areaIndex (4,7,9),true,(96711/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(96711/1000000)⟩, ⟨areaIndex (2,3,7),true,(72789/500000)⟩, ⟨areaIndex (1,4,7),true,(6363/40000)⟩,
   ⟨areaIndex (3,8,9),true,(130049/1000000)⟩, ⟨areaIndex (1,4,8),true,(4591/31250)⟩, ⟨areaIndex (0,4,8),true,(76377/500000)⟩,
   ⟨areaIndex (1,3,9),true,(158537/1000000)⟩, ⟨areaIndex (0,3,9),true,(54327/250000)⟩, ⟨areaIndex (2,3,8),true,(138307/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19151/200000)⟩, ⟨areaIndex (1,2,3),true,(140719/1000000)⟩, ⟨areaIndex (3,5,9),true,(344157/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[8, 251, 243],⟨areaIndex (2,3,4),true,(324307/1000000)⟩⟩, .regular ⟨.polynomial 24,[244, 4, 235],⟨areaIndex (3,4,9),true,(316049/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [21, 192] ⟨areaIndex (0,2,5),true,(94791/1000000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(675693/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17],⟨areaIndex (2,3,4),false,(343693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[233, 248, 10, 52, 280, 4],⟨areaIndex (2,3,8),true,(13831/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[234, 249, 11, 53, 278, 260, 15],⟨areaIndex (2,8,9),true,(46963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[235, 250, 12, 54, 14, 5],⟨areaIndex (3,8,9),true,(65041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[37, 246, 56, 277, 289, 18, 25],⟨areaIndex (1,2,7),true,(34789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[38, 247, 57, 278, 285, 15, 24],⟨areaIndex (1,7,9),true,(147581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[234, 262, 12, 1, 25, 3, 244],⟨areaIndex (7,8,9),true,(125809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[39, 35, 268, 2, 216, 24, 248],⟨areaIndex (4,5,7),true,(63323/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(63323/500000)⟩, ⟨areaIndex (7,8,9),true,(125809/1000000)⟩, ⟨areaIndex (1,7,9),true,(147581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(34789/250000)⟩, ⟨areaIndex (3,8,9),true,(65041/500000)⟩, ⟨areaIndex (2,8,9),true,(46963/500000)⟩,
   ⟨areaIndex (2,3,8),true,(13831/100000)⟩, ⟨areaIndex (2,3,4),false,(343693/500000)⟩, ⟨areaIndex (2,4,5),false,(675693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94791/1000000)⟩, ⟨areaIndex (3,4,9),true,(316049/1000000)⟩, ⟨areaIndex (2,3,4),true,(324307/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[235, 256, 14, 222, 274, 266, 21],⟨areaIndex (2,7,9),true,(93387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[38, 251, 270, 223, 292, 35, 18],⟨areaIndex (0,4,7),true,(202163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[39, 252, 271, 224, 292, 33, 40],⟨areaIndex (0,5,7),true,(67721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 258, 266, 9, 290, 243],⟨areaIndex (0,3,8),false,(583021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 259, 267, 10, 241, 240],⟨areaIndex (1,2,8),false,(659831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 260, 268, 11, 27, 240],⟨areaIndex (1,3,8),false,(633277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 6, 268, 270, 272, 16, 29],⟨areaIndex (3,7,9),true,(39567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[39, 255, 257, 262, 38, 286, 4],⟨areaIndex (0,5,8),true,(138429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[238, 254, 12, 263, 21, 272, 7],⟨areaIndex (2,7,8),true,(100097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[237, 253, 21, 9, 42, 18, 293],⟨areaIndex (0,2,7),true,(135167/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 8, 274],⟨areaIndex (0,2,4),true,(43033/100000)⟩⟩, .regular ⟨.polynomial 28,[251, 292, 9],⟨areaIndex (3,4,7),false,(276839/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(276839/500000)⟩, ⟨areaIndex (0,2,4),true,(43033/100000)⟩, ⟨areaIndex (0,2,7),true,(135167/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100097/1000000)⟩, ⟨areaIndex (0,5,8),true,(138429/1000000)⟩, ⟨areaIndex (3,7,9),true,(39567/250000)⟩,
   ⟨areaIndex (1,3,8),false,(633277/1000000)⟩, ⟨areaIndex (1,2,8),false,(659831/1000000)⟩, ⟨areaIndex (0,3,8),false,(583021/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(67721/500000)⟩, ⟨areaIndex (0,4,7),true,(202163/1000000)⟩, ⟨areaIndex (2,7,9),true,(93387/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[293, 9, 265],⟨areaIndex (0,3,5),true,(160721/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 27, 277],⟨areaIndex (1,2,4),true,(391231/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 283, 5],⟨areaIndex (1,2,8),true,(332253/1000000)⟩⟩, .regular ⟨.polynomial 32,[29, 17, 27],⟨areaIndex (1,4,9),true,(403367/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[285, 18, 17],⟨areaIndex (1,8,9),true,(36639/100000)⟩⟩, .regular ⟨.polynomial 34,[23, 280, 272],⟨areaIndex (2,3,4),true,(32431/100000)⟩⟩,
   .regular ⟨.polynomial 35,[282, 280, 18],⟨areaIndex (2,4,5),true,(156323/500000)⟩⟩, .regular ⟨.polynomial 3,[274, 23, 265],⟨areaIndex (3,4,9),true,(158041/500000)⟩⟩,
   .regular ⟨.polynomial 36,[273, 13, 264],⟨areaIndex (3,5,9),true,(86067/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 39, 295, 294, 254],⟨areaIndex (1,2,3),true,(5661/40000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 288, 296, 4, 259],⟨areaIndex (2,4,9),true,(47943/500000)⟩⟩, .regular ⟨.polynomial 6,[310, 278, 82, 5, 263],⟨areaIndex (2,3,8),true,(138311/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(138311/1000000)⟩, ⟨areaIndex (2,4,9),true,(47943/500000)⟩, ⟨areaIndex (1,2,3),true,(5661/40000)⟩,
   ⟨areaIndex (3,5,9),true,(86067/250000)⟩, ⟨areaIndex (3,4,9),true,(158041/500000)⟩, ⟨areaIndex (2,4,5),true,(156323/500000)⟩,
   ⟨areaIndex (2,3,4),true,(32431/100000)⟩, ⟨areaIndex (1,8,9),true,(36639/100000)⟩, ⟨areaIndex (1,4,9),true,(403367/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(332253/1000000)⟩, ⟨areaIndex (1,2,4),true,(391231/1000000)⟩, ⟨areaIndex (0,3,5),true,(160721/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[311, 4, 58, 290, 31],⟨areaIndex (0,3,9),true,(217413/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 5, 298, 291, 32],⟨areaIndex (1,3,9),true,(39743/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 281, 60, 289, 33],⟨areaIndex (0,4,8),true,(15283/100000)⟩⟩, .regular ⟨.polynomial 12,[300, 273, 11, 282, 257],⟨areaIndex (1,4,8),true,(147053/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[233, 274, 11, 283, 80],⟨areaIndex (3,8,9),true,(13029/100000)⟩⟩, .regular ⟨.polynomial 14,[277, 321, 298, 63, 1, 310, 25],⟨areaIndex (1,4,7),true,(159113/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[64, 29, 10, 20, 5, 294, 268],⟨areaIndex (2,3,7),true,(9107/62500)⟩⟩, .regular ⟨.polynomial 41,[10, 295, 292, 287, 297, 31, 233],⟨areaIndex (4,7,9),true,(96729/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 295, 287],⟨areaIndex (2,3,4),true,(324311/1000000)⟩⟩, .regular ⟨.polynomial 24,[288, 4, 279],⟨areaIndex (3,4,9),true,(31629/100000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [21, 236] ⟨areaIndex (0,2,5),true,(23723/250000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(675689/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(675689/1000000)⟩, ⟨areaIndex (0,2,5),true,(23723/250000)⟩, ⟨areaIndex (3,4,9),true,(31629/100000)⟩,
   ⟨areaIndex (2,3,4),true,(324311/1000000)⟩, ⟨areaIndex (4,7,9),true,(96729/1000000)⟩, ⟨areaIndex (2,3,7),true,(9107/62500)⟩,
   ⟨areaIndex (1,4,7),true,(159113/1000000)⟩, ⟨areaIndex (3,8,9),true,(13029/100000)⟩, ⟨areaIndex (1,4,8),true,(147053/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(15283/100000)⟩, ⟨areaIndex (1,3,9),true,(39743/250000)⟩, ⟨areaIndex (0,3,9),true,(217413/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[17],⟨areaIndex (2,3,4),false,(343677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[277, 292, 10, 96, 321, 303, 14],⟨areaIndex (2,8,9),true,(9397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[34, 288, 98, 319, 331, 16, 23],⟨areaIndex (1,2,7),true,(139439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[35, 289, 99, 320, 327, 13, 22],⟨areaIndex (1,7,9),true,(7393/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[276, 304, 10, 1, 23, 2, 286],⟨areaIndex (7,8,9),true,(7873/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 32, 310, 2, 258, 22, 290],⟨areaIndex (4,5,7),true,(63327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[277, 298, 12, 264, 316, 308, 19],⟨areaIndex (2,7,9),true,(18681/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[278, 298, 15, 248, 317, 309, 20],⟨areaIndex (2,8,9),true,(18801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[38, 294, 313, 266, 335, 78, 17],⟨areaIndex (0,4,7),true,(202223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[39, 295, 314, 267, 335, 32, 37],⟨areaIndex (0,5,7),true,(67783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 301, 309, 22, 333, 286],⟨areaIndex (0,3,8),false,(18219/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 302, 310, 23, 284, 283],⟨areaIndex (1,2,8),false,(329913/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(329913/500000)⟩, ⟨areaIndex (0,3,8),false,(18219/31250)⟩, ⟨areaIndex (0,5,7),true,(67783/500000)⟩,
   ⟨areaIndex (0,4,7),true,(202223/1000000)⟩, ⟨areaIndex (2,8,9),true,(18801/200000)⟩, ⟨areaIndex (2,7,9),true,(18681/200000)⟩,
   ⟨areaIndex (4,5,7),true,(63327/500000)⟩, ⟨areaIndex (7,8,9),true,(7873/62500)⟩, ⟨areaIndex (1,7,9),true,(7393/50000)⟩,
   ⟨areaIndex (1,2,7),true,(139439/1000000)⟩, ⟨areaIndex (2,8,9),true,(9397/100000)⟩, ⟨areaIndex (2,3,4),false,(343677/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 303, 311, 24, 26, 283],⟨areaIndex (1,3,8),false,(126631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 7, 311, 313, 315, 15, 28],⟨areaIndex (3,7,9),true,(39579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[281, 299, 302, 305, 252, 14],⟨areaIndex (2,5,8),false,(298367/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[39, 299, 301, 306, 38, 330, 5],⟨areaIndex (0,5,8),true,(3463/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[282, 298, 23, 307, 21, 316, 9],⟨areaIndex (2,7,8),true,(100117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[281, 297, 21, 11, 42, 18, 337],⟨areaIndex (0,2,7),true,(6761/50000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 9, 318],⟨areaIndex (0,2,4),true,(430443/1000000)⟩⟩, .regular ⟨.polynomial 28,[295, 336, 10],⟨areaIndex (3,4,7),false,(276809/500000)⟩⟩,
   .regular ⟨.polynomial 29,[337, 10, 309],⟨areaIndex (0,3,5),true,(160783/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 27, 321],⟨areaIndex (1,2,4),true,(6118/15625)⟩⟩,
   .regular ⟨.polynomial 31,[19, 327, 5],⟨areaIndex (1,2,8),true,(83139/250000)⟩⟩, .regular ⟨.polynomial 32,[29, 19, 27],⟨areaIndex (1,4,9),true,(201851/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(201851/500000)⟩, ⟨areaIndex (1,2,8),true,(83139/250000)⟩, ⟨areaIndex (1,2,4),true,(6118/15625)⟩,
   ⟨areaIndex (0,3,5),true,(160783/500000)⟩, ⟨areaIndex (3,4,7),false,(276809/500000)⟩, ⟨areaIndex (0,2,4),true,(430443/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6761/50000)⟩, ⟨areaIndex (2,7,8),true,(100117/1000000)⟩, ⟨areaIndex (0,5,8),true,(3463/25000)⟩,
   ⟨areaIndex (2,5,8),false,(298367/500000)⟩, ⟨areaIndex (3,7,9),true,(39579/250000)⟩, ⟨areaIndex (1,3,8),false,(126631/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[329, 20, 19],⟨areaIndex (1,8,9),true,(91707/250000)⟩⟩, .regular ⟨.polynomial 35,[325, 323, 19],⟨areaIndex (2,4,5),true,(156327/500000)⟩⟩,
   .regular ⟨.polynomial 36,[315, 12, 306],⟨areaIndex (3,5,9),true,(86079/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 37, 337, 336, 296],⟨areaIndex (1,2,3),true,(35443/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 330, 338, 31, 301],⟨areaIndex (2,4,9),true,(95929/1000000)⟩⟩, .regular ⟨.polynomial 7,[352, 31, 99, 331, 28],⟨areaIndex (0,3,9),true,(6797/31250)⟩⟩,
   .regular ⟨.polynomial 9,[2, 32, 339, 332, 29],⟨areaIndex (1,3,9),true,(4973/31250)⟩⟩, .regular ⟨.polynomial 45,[12, 322, 101, 330, 30],⟨areaIndex (0,4,8),true,(152853/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[341, 314, 8, 323, 298],⟨areaIndex (1,4,8),true,(73549/500000)⟩⟩, .regular ⟨.polynomial 39,[274, 315, 8, 324, 121],⟨areaIndex (3,8,9),true,(65187/500000)⟩⟩,
   .regular ⟨.polynomial 14,[318, 362, 339, 104, 1, 351, 23],⟨areaIndex (1,4,7),true,(39781/250000)⟩⟩, .regular ⟨.polynomial 40,[105, 28, 37, 17, 5, 335, 309],⟨areaIndex (2,3,7),true,(145787/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(145787/1000000)⟩, ⟨areaIndex (1,4,7),true,(39781/250000)⟩, ⟨areaIndex (3,8,9),true,(65187/500000)⟩,
   ⟨areaIndex (1,4,8),true,(73549/500000)⟩, ⟨areaIndex (0,4,8),true,(152853/1000000)⟩, ⟨areaIndex (1,3,9),true,(4973/31250)⟩,
   ⟨areaIndex (0,3,9),true,(6797/31250)⟩, ⟨areaIndex (2,4,9),true,(95929/1000000)⟩, ⟨areaIndex (1,2,3),true,(35443/250000)⟩,
   ⟨areaIndex (3,5,9),true,(86079/250000)⟩, ⟨areaIndex (2,4,5),true,(156327/500000)⟩, ⟨areaIndex (1,8,9),true,(91707/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[9, 336, 333, 328, 338, 30, 274],⟨areaIndex (4,7,9),true,(3023/31250)⟩⟩, .regular ⟨.polynomial 24,[328, 3, 319],⟨areaIndex (3,4,9),true,(158187/500000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [17, 276] ⟨areaIndex (0,2,5),true,(94929/1000000)⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(343673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[29, 326, 136, 357, 369, 12, 17],⟨areaIndex (1,2,7),true,(139531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[30, 327, 137, 358, 365, 10, 16],⟨areaIndex (1,7,9),true,(147959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[314, 342, 7, 1, 17, 34, 324],⟨areaIndex (7,8,9),true,(31507/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 26, 348, 2, 296, 17, 328],⟨areaIndex (4,5,7),true,(1979/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[315, 336, 9, 302, 354, 346, 15],⟨areaIndex (2,7,9),true,(93411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[316, 336, 12, 286, 355, 347, 16],⟨areaIndex (2,8,9),true,(4701/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[33, 332, 351, 304, 373, 116, 14],⟨areaIndex (0,4,7),true,(101123/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[34, 333, 352, 305, 373, 26, 31],⟨areaIndex (0,5,7),true,(13561/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(13561/100000)⟩, ⟨areaIndex (0,4,7),true,(101123/500000)⟩, ⟨areaIndex (2,8,9),true,(4701/50000)⟩,
   ⟨areaIndex (2,7,9),true,(93411/1000000)⟩, ⟨areaIndex (4,5,7),true,(1979/15625)⟩, ⟨areaIndex (7,8,9),true,(31507/250000)⟩,
   ⟨areaIndex (1,7,9),true,(147959/1000000)⟩, ⟨areaIndex (1,2,7),true,(139531/1000000)⟩, ⟨areaIndex (2,3,4),false,(343673/500000)⟩,
   ⟨areaIndex (0,2,5),true,(94929/1000000)⟩, ⟨areaIndex (3,4,9),true,(158187/500000)⟩, ⟨areaIndex (4,7,9),true,(3023/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 339, 347, 60, 326, 325],⟨areaIndex (0,2,8),false,(730071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 340, 348, 61, 372, 325],⟨areaIndex (0,3,8),false,(116601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 341, 349, 62, 323, 322],⟨areaIndex (1,2,8),false,(41239/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 342, 350, 63, 23, 322],⟨areaIndex (1,3,8),false,(633119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[12, 343, 351, 64, 362, 322, 321],⟨areaIndex (1,8,9),false,(734963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[53, 9, 351, 353, 355, 15, 26],⟨areaIndex (3,7,9),true,(31667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[34, 338, 340, 345, 382, 381, 278],⟨areaIndex (0,1,8),true,(109883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[35, 339, 341, 346, 34, 370, 7],⟨areaIndex (0,5,8),true,(138553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[322, 338, 22, 347, 20, 356, 11],⟨areaIndex (2,7,8),true,(3129/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[321, 337, 20, 13, 38, 18, 377],⟨areaIndex (0,2,7),true,(135239/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 11, 358],⟨areaIndex (0,2,4),true,(86097/200000)⟩⟩, .regular ⟨.polynomial 28,[335, 376, 12],⟨areaIndex (3,4,7),false,(110719/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(110719/200000)⟩, ⟨areaIndex (0,2,4),true,(86097/200000)⟩, ⟨areaIndex (0,2,7),true,(135239/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3129/31250)⟩, ⟨areaIndex (0,5,8),true,(138553/1000000)⟩, ⟨areaIndex (0,1,8),true,(109883/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(31667/200000)⟩, ⟨areaIndex (1,8,9),false,(734963/1000000)⟩, ⟨areaIndex (1,3,8),false,(633119/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(41239/62500)⟩, ⟨areaIndex (0,3,8),false,(116601/200000)⟩, ⟨areaIndex (0,2,8),false,(730071/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[377, 12, 349],⟨areaIndex (0,3,5),true,(32161/100000)⟩⟩, .regular ⟨.polynomial 30,[20, 26, 361],⟨areaIndex (1,2,4),true,(78331/200000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 367, 5],⟨areaIndex (1,2,8),true,(332659/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 21, 26],⟨areaIndex (1,4,9),true,(403819/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[369, 22, 21],⟨areaIndex (1,8,9),true,(366987/1000000)⟩⟩, .regular ⟨.polynomial 35,[365, 363, 21],⟨areaIndex (2,4,5),true,(19541/62500)⟩⟩,
   .regular ⟨.polynomial 36,[355, 12, 346],⟨areaIndex (3,5,9),true,(68867/200000)⟩⟩, .regular ⟨.polynomial 4,[5, 36, 377, 376, 336],⟨areaIndex (1,2,3),true,(70931/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 370, 378, 71, 341],⟨areaIndex (2,4,9),true,(95943/1000000)⟩⟩, .regular ⟨.polynomial 7,[392, 31, 139, 371, 29],⟨areaIndex (0,3,9),true,(217539/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 32, 379, 372, 30],⟨areaIndex (1,3,9),true,(159197/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 362, 141, 370, 31],⟨areaIndex (0,4,8),true,(7643/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7643/50000)⟩, ⟨areaIndex (1,3,9),true,(159197/1000000)⟩, ⟨areaIndex (0,3,9),true,(217539/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95943/1000000)⟩, ⟨areaIndex (1,2,3),true,(70931/500000)⟩, ⟨areaIndex (3,5,9),true,(68867/200000)⟩,
   ⟨areaIndex (2,4,5),true,(19541/62500)⟩, ⟨areaIndex (1,8,9),true,(366987/1000000)⟩, ⟨areaIndex (1,4,9),true,(403819/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(332659/1000000)⟩, ⟨areaIndex (1,2,4),true,(78331/200000)⟩, ⟨areaIndex (0,3,5),true,(32161/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[381, 354, 8, 363, 338],⟨areaIndex (1,4,8),true,(73557/500000)⟩⟩, .regular ⟨.polynomial 39,[314, 355, 8, 364, 161],⟨areaIndex (3,8,9),true,(32601/250000)⟩⟩,
   .regular ⟨.polynomial 14,[358, 402, 379, 144, 1, 391, 24],⟨areaIndex (1,4,7),true,(159127/1000000)⟩⟩, .regular ⟨.polynomial 40,[145, 30, 37, 17, 5, 375, 349],⟨areaIndex (2,3,7),true,(29163/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 376, 373, 368, 378, 32, 314],⟨areaIndex (4,7,9),true,(96739/1000000)⟩⟩, .regular ⟨.polynomial 24,[368, 3, 359],⟨areaIndex (3,4,9),true,(79101/250000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [17, 316] ⟨areaIndex (0,2,5),true,(47471/500000)⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(42959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 366, 176, 397, 409, 12, 17],⟨areaIndex (1,2,7),true,(139563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[31, 367, 177, 398, 405, 10, 16],⟨areaIndex (1,7,9),true,(29599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[354, 382, 7, 1, 17, 36, 364],⟨areaIndex (7,8,9),true,(2521/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 26, 388, 2, 336, 17, 368],⟨areaIndex (4,5,7),true,(126657/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126657/1000000)⟩, ⟨areaIndex (7,8,9),true,(2521/20000)⟩, ⟨areaIndex (1,7,9),true,(29599/200000)⟩,
   ⟨areaIndex (1,2,7),true,(139563/1000000)⟩, ⟨areaIndex (2,3,4),false,(42959/62500)⟩, ⟨areaIndex (0,2,5),true,(47471/500000)⟩,
   ⟨areaIndex (3,4,9),true,(79101/250000)⟩, ⟨areaIndex (4,7,9),true,(96739/1000000)⟩, ⟨areaIndex (2,3,7),true,(29163/200000)⟩,
   ⟨areaIndex (1,4,7),true,(159127/1000000)⟩, ⟨areaIndex (3,8,9),true,(32601/250000)⟩, ⟨areaIndex (1,4,8),true,(73557/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[355, 376, 9, 342, 394, 386, 15],⟨areaIndex (2,7,9),true,(93413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[356, 376, 12, 326, 395, 387, 16],⟨areaIndex (2,8,9),true,(3761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[34, 372, 391, 344, 413, 156, 14],⟨areaIndex (0,4,7),true,(202253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[35, 373, 392, 345, 413, 26, 31],⟨areaIndex (0,5,7),true,(67813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 379, 387, 100, 411, 364],⟨areaIndex (0,3,8),false,(145751/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 380, 388, 101, 21, 360],⟨areaIndex (1,3,8),false,(316553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 6, 388, 390, 392, 12, 23],⟨areaIndex (3,7,9),true,(158341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 375, 377, 382, 30, 406, 3],⟨areaIndex (0,5,8),true,(27713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[358, 374, 18, 383, 16, 392, 7],⟨areaIndex (2,7,8),true,(25033/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[357, 373, 16, 9, 34, 14, 413],⟨areaIndex (0,2,7),true,(67623/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 7, 394],⟨areaIndex (0,2,4),true,(430499/1000000)⟩⟩, .regular ⟨.polynomial 29,[412, 7, 384],⟨areaIndex (0,3,5),true,(160813/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(160813/500000)⟩, ⟨areaIndex (0,2,4),true,(430499/1000000)⟩, ⟨areaIndex (0,2,7),true,(67623/500000)⟩,
   ⟨areaIndex (2,7,8),true,(25033/250000)⟩, ⟨areaIndex (0,5,8),true,(27713/200000)⟩, ⟨areaIndex (3,7,9),true,(158341/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(316553/500000)⟩, ⟨areaIndex (0,3,8),false,(145751/250000)⟩, ⟨areaIndex (0,5,7),true,(67813/500000)⟩,
   ⟨areaIndex (0,4,7),true,(202253/1000000)⟩, ⟨areaIndex (2,8,9),true,(3761/40000)⟩, ⟨areaIndex (2,7,9),true,(93413/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[15, 21, 396],⟨areaIndex (1,2,4),true,(39169/100000)⟩⟩, .regular ⟨.polynomial 31,[16, 402, 4],⟨areaIndex (1,2,8),true,(66539/200000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 16, 21],⟨areaIndex (1,4,9),true,(403861/1000000)⟩⟩, .regular ⟨.polynomial 33,[404, 17, 16],⟨areaIndex (1,8,9),true,(73409/200000)⟩⟩,
   .regular ⟨.polynomial 35,[400, 398, 16],⟨areaIndex (2,4,5),true,(312657/1000000)⟩⟩, .regular ⟨.polynomial 36,[390, 10, 381],⟨areaIndex (3,5,9),true,(344341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 31, 412, 411, 371],⟨areaIndex (1,2,3),true,(28379/200000)⟩⟩, .regular ⟨.polynomial 44,[6, 405, 413, 106, 376],⟨areaIndex (2,4,9),true,(23987/250000)⟩⟩,
   .regular ⟨.polynomial 7,[427, 26, 174, 406, 24],⟨areaIndex (0,3,9),true,(217551/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 27, 414, 407, 25],⟨areaIndex (1,3,9),true,(79609/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 397, 176, 405, 26],⟨areaIndex (0,4,8),true,(76431/500000)⟩⟩, .regular ⟨.polynomial 12,[416, 389, 8, 398, 373],⟨areaIndex (1,4,8),true,(147119/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147119/1000000)⟩, ⟨areaIndex (0,4,8),true,(76431/500000)⟩, ⟨areaIndex (1,3,9),true,(79609/500000)⟩,
   ⟨areaIndex (0,3,9),true,(217551/1000000)⟩, ⟨areaIndex (2,4,9),true,(23987/250000)⟩, ⟨areaIndex (1,2,3),true,(28379/200000)⟩,
   ⟨areaIndex (3,5,9),true,(344341/1000000)⟩, ⟨areaIndex (2,4,5),true,(312657/1000000)⟩, ⟨areaIndex (1,8,9),true,(73409/200000)⟩,
   ⟨areaIndex (1,4,9),true,(403861/1000000)⟩, ⟨areaIndex (1,2,8),true,(66539/200000)⟩, ⟨areaIndex (1,2,4),true,(39169/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[349, 390, 8, 399, 196],⟨areaIndex (3,8,9),true,(8151/62500)⟩⟩, .regular ⟨.polynomial 14,[393, 437, 414, 179, 1, 426, 20],⟨areaIndex (1,4,7),true,(159129/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[180, 25, 32, 16, 5, 410, 384],⟨areaIndex (2,3,7),true,(5833/40000)⟩⟩, .regular ⟨.polynomial 41,[9, 411, 408, 403, 413, 27, 349],⟨areaIndex (4,7,9),true,(4837/50000)⟩⟩,
   .regular ⟨.polynomial 24,[403, 3, 394],⟨areaIndex (3,4,9),true,(4944/15625)⟩⟩, .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [17, 351] ⟨areaIndex (0,2,5),true,(94947/1000000)⟩,
   .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(687343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[26, 401, 211, 432, 444, 12, 17],⟨areaIndex (1,2,7),true,(69787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[27, 402, 212, 433, 440, 10, 16],⟨areaIndex (1,7,9),true,(18501/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[389, 417, 7, 1, 17, 31, 399],⟨areaIndex (7,8,9),true,(63029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[389, 410, 8, 376, 428, 420, 14],⟨areaIndex (2,7,9),true,(46707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[390, 410, 11, 360, 429, 421, 15],⟨areaIndex (2,8,9),true,(94027/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(94027/1000000)⟩, ⟨areaIndex (2,7,9),true,(46707/500000)⟩, ⟨areaIndex (7,8,9),true,(63029/500000)⟩,
   ⟨areaIndex (1,7,9),true,(18501/125000)⟩, ⟨areaIndex (1,2,7),true,(69787/500000)⟩, ⟨areaIndex (2,3,4),false,(687343/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94947/1000000)⟩, ⟨areaIndex (3,4,9),true,(4944/15625)⟩, ⟨areaIndex (4,7,9),true,(4837/50000)⟩,
   ⟨areaIndex (2,3,7),true,(5833/40000)⟩, ⟨areaIndex (1,4,7),true,(159129/1000000)⟩, ⟨areaIndex (3,8,9),true,(8151/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[30, 406, 425, 378, 447, 190, 13],⟨areaIndex (0,4,7),true,(40451/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 407, 426, 379, 447, 25, 29],⟨areaIndex (0,5,7),true,(8477/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[7, 413, 421, 134, 27, 192],⟨areaIndex (0,4,8),true,(152863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 414, 422, 135, 443, 398, 397],⟨areaIndex (0,8,9),false,(147177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 415, 423, 136, 21, 395],⟨areaIndex (1,3,8),false,(633101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[391, 407, 16, 416, 10, 427],⟨areaIndex (2,3,8),false,(98133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[392, 408, 17, 417, 15, 426, 7],⟨areaIndex (2,7,8),true,(50067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[391, 407, 15, 43, 32, 13, 447],⟨areaIndex (0,2,7),true,(8453/62500)⟩⟩,
   .regular ⟨.polynomial 27,[0, 7, 428],⟨areaIndex (0,2,4),true,(430503/1000000)⟩⟩, .regular ⟨.polynomial 28,[405, 446, 8],⟨areaIndex (3,4,7),false,(276793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[447, 8, 419],⟨areaIndex (0,3,5),true,(10051/31250)⟩⟩, .regular ⟨.polynomial 30,[15, 21, 431],⟨areaIndex (1,2,4),true,(391703/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(391703/1000000)⟩, ⟨areaIndex (0,3,5),true,(10051/31250)⟩, ⟨areaIndex (3,4,7),false,(276793/500000)⟩,
   ⟨areaIndex (0,2,4),true,(430503/1000000)⟩, ⟨areaIndex (0,2,7),true,(8453/62500)⟩, ⟨areaIndex (2,7,8),true,(50067/500000)⟩,
   ⟨areaIndex (2,3,8),false,(98133/200000)⟩, ⟨areaIndex (1,3,8),false,(633101/1000000)⟩, ⟨areaIndex (0,8,9),false,(147177/200000)⟩,
   ⟨areaIndex (0,4,8),true,(152863/1000000)⟩, ⟨areaIndex (0,5,7),true,(8477/62500)⟩, ⟨areaIndex (0,4,7),true,(40451/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[16, 437, 5],⟨areaIndex (1,2,8),true,(83177/250000)⟩⟩, .regular ⟨.polynomial 32,[23, 16, 21],⟨areaIndex (1,4,9),true,(403877/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[439, 17, 16],⟨areaIndex (1,8,9),true,(183533/500000)⟩⟩, .regular ⟨.polynomial 47,[433, 8, 416],⟨areaIndex (2,5,8),true,(143067/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 427, 420],⟨areaIndex (3,7,8),false,(183793/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 31, 447, 446, 406],⟨areaIndex (1,2,3),true,(141907/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 25, 447, 440, 23],⟨areaIndex (1,3,9),true,(159227/1000000)⟩⟩, .regular ⟨.polynomial 12,[448, 421, 5, 430, 405],⟨areaIndex (1,4,8),true,(147121/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[381, 422, 5, 431, 228],⟨areaIndex (3,8,9),true,(6521/50000)⟩⟩, .regular ⟨.polynomial 49,[28, 365, 7, 458, 2, 20, 412],⟨areaIndex (0,7,9),true,(3549/31250)⟩⟩,
   .regular ⟨.polynomial 50,[21, 0, 30],⟨areaIndex (0,4,9),true,(412563/1000000)⟩⟩, .regular ⟨.polynomial 51,[239, 1, 25],⟨areaIndex (0,8,9),true,(67811/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(67811/200000)⟩, ⟨areaIndex (0,4,9),true,(412563/1000000)⟩, ⟨areaIndex (0,7,9),true,(3549/31250)⟩,
   ⟨areaIndex (3,8,9),true,(6521/50000)⟩, ⟨areaIndex (1,4,8),true,(147121/1000000)⟩, ⟨areaIndex (1,3,9),true,(159227/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(141907/1000000)⟩, ⟨areaIndex (3,7,8),false,(183793/500000)⟩, ⟨areaIndex (2,5,8),true,(143067/500000)⟩,
   ⟨areaIndex (1,8,9),true,(183533/500000)⟩, ⟨areaIndex (1,4,9),true,(403877/1000000)⟩, ⟨areaIndex (1,2,8),true,(83177/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[435, 3, 426],⟨areaIndex (3,4,9),true,(15821/50000)⟩⟩, .support 46 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [14, 383] ⟨areaIndex (0,2,5),true,(94949/1000000)⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (1,2,5),true,(141907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[58, 433, 243, 464, 476, 9, 14],⟨areaIndex (1,2,7),true,(69789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[59, 434, 244, 465, 472, 9, 13],⟨areaIndex (1,7,9),true,(148013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[421, 449, 39, 1, 14, 29, 431],⟨areaIndex (7,8,9),true,(126061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[99, 23, 455, 2, 479, 101],⟨areaIndex (0,2,7),false,(251131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[100, 24, 456, 3, 4, 136],⟨areaIndex (2,5,7),false,(100133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,9, false⟩,[27, 438, 457, 410, 422, 412],⟨areaIndex (3,7,9),false,(280813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,3, true⟩,[100, 3, 4, 458, 28, 14],⟨areaIndex (1,3,7),false,(424253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[418, 434, 42, 70, 25, 8, 474],⟨areaIndex (0,2,7),true,(135249/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(135249/1000000)⟩, ⟨areaIndex (1,3,7),false,(424253/1000000)⟩, ⟨areaIndex (3,7,9),false,(280813/500000)⟩,
   ⟨areaIndex (2,5,7),false,(100133/250000)⟩, ⟨areaIndex (0,2,7),false,(251131/500000)⟩, ⟨areaIndex (7,8,9),true,(126061/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(148013/1000000)⟩, ⟨areaIndex (1,2,7),true,(69789/500000)⟩, ⟨areaIndex (1,2,5),true,(141907/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (3,4,9),true,(15821/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(109883/1000000)⟩, ⟨areaIndex (0,2,3),true,(66765750713/250000000000)⟩, ⟨areaIndex (0,2,3),false,(833589700723/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(430503/1000000)⟩, ⟨areaIndex (0,2,7),true,(135249/1000000)⟩, ⟨areaIndex (0,2,7),false,(251131/500000)⟩,
   ⟨areaIndex (0,3,4),true,(699279/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(10051/31250)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(152863/1000000)⟩, ⟨areaIndex (0,4,8),false,(117603/250000)⟩,
   ⟨areaIndex (0,4,9),true,(412563/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(99429/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,8,9),true,(67811/200000)⟩, ⟨areaIndex (0,8,9),false,(147177/200000)⟩,
   ⟨areaIndex (1,2,4),true,(391703/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,7),true,(125719/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(424253/1000000)⟩, ⟨areaIndex (1,3,8),true,(311719/1000000)⟩, ⟨areaIndex (1,4,8),true,(147121/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(121007/250000)⟩, ⟨areaIndex (1,4,9),true,(403877/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(324311/1000000)⟩, ⟨areaIndex (2,3,4),false,(687343/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(107/200)⟩, ⟨areaIndex (2,3,8),true,(138311/1000000)⟩, ⟨areaIndex (2,3,8),false,(98133/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(675689/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),false,(100133/250000)⟩,
   ⟨areaIndex (2,5,8),true,(143067/500000)⟩, ⟨areaIndex (2,7,8),true,(50067/500000)⟩, ⟨areaIndex (2,7,9),true,(46707/500000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),false,(276793/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(15821/50000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(183793/500000)⟩, ⟨areaIndex (3,7,9),false,(280813/500000)⟩,
   ⟨areaIndex (4,5,7),true,(126657/1000000)⟩, ⟨areaIndex (4,5,7),false,(120192502353/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(4837/50000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmmStage0
