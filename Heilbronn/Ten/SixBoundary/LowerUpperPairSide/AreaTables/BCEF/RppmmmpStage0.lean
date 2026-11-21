module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmpStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(409094013/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(286750450499/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(197915365869/500000000000)⟩, ⟨areaIndex (2,3,5),false,(476883641/500000000)⟩, ⟨areaIndex (2,3,4),false,(857901917/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(19128882949/20000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(22807439331/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(295471007627/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(418987273383/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(214488491967/500000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(14911419027/50000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(66765750713/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (409094013/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (197915365869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476883641/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (19128882949/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (22807439331/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295471007627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (418987273383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (214488491967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 2 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 8 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 7 0 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 1 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 0 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 7 1 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 7 0 3 4 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 8 0 2 3 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 0 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,5,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .six 4 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,4,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,3,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,2,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 4 2 3 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 5 8 2 3 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,3,4)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 58, 31],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 48, 32],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 33, 25],⟨areaIndex (3,8,9),false,(127/250)⟩⟩, .regular ⟨.polynomial 3,[56, 51, 54, 53, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 36, 65, 54, 23],⟨areaIndex (1,3,7),true,(125719/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 36, 65, 47, 24],⟨areaIndex (2,3,8),true,(60481/500000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 36, 68, 46, 11],⟨areaIndex (0,3,9),true,(40521/250000)⟩⟩, .regular ⟨.polynomial 7,[67, 37, 0, 38, 26],⟨areaIndex (3,8,9),true,(5473/50000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 38, 58, 48, 13],⟨areaIndex (1,3,9),true,(54069/500000)⟩⟩, .regular ⟨.polynomial 9,[58, 39, 0, 42, 19],⟨areaIndex (3,5,9),true,(33513/200000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 33, 67, 41, 11],⟨areaIndex (0,4,8),true,(33241/250000)⟩⟩, .regular ⟨.polynomial 11,[61, 34, 57, 42, 12],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (0,4,8),true,(33241/250000)⟩, ⟨areaIndex (3,5,9),true,(33513/200000)⟩,
   ⟨areaIndex (1,3,9),true,(54069/500000)⟩, ⟨areaIndex (3,8,9),true,(5473/50000)⟩, ⟨areaIndex (0,3,9),true,(40521/250000)⟩,
   ⟨areaIndex (2,3,8),true,(60481/500000)⟩, ⟨areaIndex (1,3,7),true,(125719/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(127/250)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 2, 47, 45, 16],⟨areaIndex (4,5,9),true,(130631/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 0, 48, 43, 13],⟨areaIndex (2,4,9),true,(54993/500000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 83, 58, 78, 66, 75, 13],⟨areaIndex (1,2,7),true,(97823/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 84, 59, 77, 3, 76, 14],⟨areaIndex (1,4,7),true,(68437/500000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 60, 48, 82, 77, 4, 14],⟨areaIndex (0,4,7),true,(72437/500000)⟩⟩, .regular ⟨.polynomial 17,[79, 39, 47, 73, 10, 43, 32],⟨areaIndex (3,5,7),true,(119939/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[87, 42, 80, 62, 86, 46, 28],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩, .regular ⟨.polynomial 19,[81, 41, 52, 73, 78, 46, 37],⟨areaIndex (4,7,9),true,(112639/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 9, 51],⟨areaIndex (0,3,8),false,(622877/1000000)⟩⟩, .regular ⟨.polynomial 21,[82, 77, 3],⟨areaIndex (0,3,5),true,(305939/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 3, 50],⟨areaIndex (0,3,8),true,(3561/12500)⟩⟩, .regular ⟨.polynomial 23,[8, 67, 57],⟨areaIndex (1,2,8),true,(283823/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(283823/1000000)⟩, ⟨areaIndex (0,3,8),true,(3561/12500)⟩, ⟨areaIndex (0,3,5),true,(305939/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(622877/1000000)⟩, ⟨areaIndex (4,7,9),true,(112639/1000000)⟩, ⟨areaIndex (0,7,8),true,(309/3125)⟩,
   ⟨areaIndex (3,5,7),true,(119939/1000000)⟩, ⟨areaIndex (0,4,7),true,(72437/500000)⟩, ⟨areaIndex (1,4,7),true,(68437/500000)⟩,
   ⟨areaIndex (1,2,7),true,(97823/1000000)⟩, ⟨areaIndex (2,4,9),true,(54993/500000)⟩, ⟨areaIndex (4,5,9),true,(130631/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[34, 12, 55],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 25,[20, 69, 53],⟨areaIndex (1,3,8),true,(311719/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 63, 57],⟨areaIndex (2,3,4),true,(153481/500000)⟩⟩, .regular ⟨.polynomial 27,[58, 19, 50],⟨areaIndex (3,4,9),true,(14773/50000)⟩⟩,
   .regular ⟨.polynomial 28,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,5),false,(346519/500000)⟩⟩,
   .regular ⟨.polynomial 29,[69],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[50, 63, 14, 92, 95, 4],⟨areaIndex (2,3,7),true,(12141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[51, 63, 21, 9, 96, 5],⟨areaIndex (2,3,8),true,(132279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[52, 64, 22, 10, 96, 73, 19],⟨areaIndex (2,8,9),true,(987/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[53, 65, 23, 11, 27, 6],⟨areaIndex (3,8,9),true,(116917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[14, 63, 16, 96, 105, 31, 11],⟨areaIndex (1,2,7),true,(12279/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12279/100000)⟩, ⟨areaIndex (3,8,9),true,(116917/1000000)⟩, ⟨areaIndex (2,8,9),true,(987/10000)⟩,
   ⟨areaIndex (2,3,8),true,(132279/1000000)⟩, ⟨areaIndex (2,3,7),true,(12141/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(346519/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(14773/50000)⟩,
   ⟨areaIndex (2,3,4),true,(153481/500000)⟩, ⟨areaIndex (1,3,8),true,(311719/1000000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[15, 64, 17, 97, 101, 27, 79],⟨areaIndex (1,7,9),true,(61587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[16, 65, 18, 98, 96, 70, 62],⟨areaIndex (4,5,7),true,(61263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[52, 60, 92, 94, 100, 71, 10],⟨areaIndex (3,4,7),true,(32459/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[53, 61, 93, 95, 16, 68, 4],⟨areaIndex (3,7,8),true,(57901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[54, 62, 94, 96, 29, 65, 63],⟨areaIndex (4,7,8),true,(48611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[53, 79, 25, 5, 84, 7, 64],⟨areaIndex (7,8,9),true,(1163/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[52, 73, 30, 16, 109, 20, 101],⟨areaIndex (0,5,8),true,(24809/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[52, 25, 88, 38, 94, 83, 78],⟨areaIndex (2,7,9),true,(23323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[19, 4, 88, 39, 112, 106, 33],⟨areaIndex (0,4,7),true,(192353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[20, 5, 89, 40, 112, 23, 2],⟨areaIndex (0,5,7),true,(64167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[52, 68, 9, 91, 20, 75, 11],⟨areaIndex (3,7,8),true,(7287/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[16, 78, 84, 14, 111, 66],⟨areaIndex (0,3,8),false,(297707/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(297707/500000)⟩, ⟨areaIndex (3,7,8),true,(7287/62500)⟩, ⟨areaIndex (0,5,7),true,(64167/500000)⟩,
   ⟨areaIndex (0,4,7),true,(192353/1000000)⟩, ⟨areaIndex (2,7,9),true,(23323/200000)⟩, ⟨areaIndex (0,5,8),true,(24809/200000)⟩,
   ⟨areaIndex (7,8,9),true,(1163/10000)⟩, ⟨areaIndex (4,7,8),true,(48611/500000)⟩, ⟨areaIndex (3,7,8),true,(57901/500000)⟩,
   ⟨areaIndex (3,4,7),true,(32459/100000)⟩, ⟨areaIndex (4,5,7),true,(61263/500000)⟩, ⟨areaIndex (1,7,9),true,(61587/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[17, 79, 85, 15, 61, 60],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 31, 85, 17, 119, 118, 116],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[21, 32, 86, 18, 19, 52],⟨areaIndex (3,4,7),false,(603163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[53, 76, 80, 82, 91, 37, 86],⟨areaIndex (2,8,9),true,(31479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[1, 11, 5, 83, 121, 120, 2],⟨areaIndex (0,1,8),true,(10967/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[54, 76, 18, 84, 31, 112, 108],⟨areaIndex (0,5,8),true,(7323/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[55, 77, 19, 85, 64, 45],⟨areaIndex (1,3,8),false,(64013/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[56, 78, 20, 86, 23, 93, 11],⟨areaIndex (2,7,8),true,(99971/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [91, 26] ⟨areaIndex (2,4,9),true,(174459/1000000)⟩, .regular ⟨.polynomial 31,[38, 16],⟨areaIndex (0,3,4),true,(87869/125000)⟩⟩,
   .regular ⟨.polynomial 32,[102, 17],⟨areaIndex (1,3,4),true,(43567/62500)⟩⟩, .regular ⟨.polynomial 33,[78, 120, 14],⟨areaIndex (3,4,7),false,(17609/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(17609/31250)⟩, ⟨areaIndex (1,3,4),true,(43567/62500)⟩, ⟨areaIndex (0,3,4),true,(87869/125000)⟩,
   ⟨areaIndex (2,4,9),true,(174459/1000000)⟩, ⟨areaIndex (2,7,8),true,(99971/1000000)⟩, ⟨areaIndex (1,3,8),false,(64013/100000)⟩,
   ⟨areaIndex (0,5,8),true,(7323/50000)⟩, ⟨areaIndex (0,1,8),true,(10967/100000)⟩, ⟨areaIndex (2,8,9),true,(31479/250000)⟩,
   ⟨areaIndex (3,4,7),false,(603163/1000000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (1,2,8),false,(332621/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[121, 14, 42],⟨areaIndex (0,3,5),true,(341273/1000000)⟩⟩, .regular ⟨.polynomial 35,[122, 42, 14],⟨areaIndex (0,3,8),true,(38559/125000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 46, 100],⟨areaIndex (1,2,4),true,(44083/125000)⟩⟩, .regular ⟨.polynomial 37,[27, 107, 7],⟨areaIndex (1,2,8),true,(315761/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 27, 44],⟨areaIndex (1,4,9),true,(372687/1000000)⟩⟩, .regular ⟨.polynomial 39,[109, 28, 23],⟨areaIndex (1,8,9),true,(166237/500000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 103, 97],⟨areaIndex (2,3,4),true,(318279/1000000)⟩⟩, .regular ⟨.polynomial 41,[105, 103, 29],⟨areaIndex (2,4,5),true,(154263/500000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 24, 90],⟨areaIndex (2,5,9),true,(60523/200000)⟩⟩, .regular ⟨.polynomial 2,[100, 34, 92],⟨areaIndex (3,4,9),true,(302917/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 61, 121, 11, 77],⟨areaIndex (1,2,3),true,(115133/1000000)⟩⟩, .regular ⟨.polynomial 4,[140, 32, 132, 12, 90],⟨areaIndex (1,3,7),true,(67087/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(67087/500000)⟩, ⟨areaIndex (1,2,3),true,(115133/1000000)⟩, ⟨areaIndex (3,4,9),true,(302917/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(60523/200000)⟩, ⟨areaIndex (2,4,5),true,(154263/500000)⟩, ⟨areaIndex (2,3,4),true,(318279/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(166237/500000)⟩, ⟨areaIndex (1,4,9),true,(372687/1000000)⟩, ⟨areaIndex (1,2,8),true,(315761/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(44083/125000)⟩, ⟨areaIndex (0,3,8),true,(38559/125000)⟩, ⟨areaIndex (0,3,5),true,(341273/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[136, 33, 133, 5, 91],⟨areaIndex (2,3,7),true,(136993/1000000)⟩⟩, .regular ⟨.polynomial 5,[137, 104, 11, 6, 92],⟨areaIndex (2,3,8),true,(144923/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[138, 4, 16, 114, 43],⟨areaIndex (0,3,9),true,(101437/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 5, 0, 106, 94],⟨areaIndex (3,8,9),true,(33077/250000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 6, 17, 116, 45],⟨areaIndex (1,3,9),true,(34571/250000)⟩⟩, .regular ⟨.polynomial 44,[118, 7, 117, 110, 46],⟨areaIndex (3,5,9),true,(106009/500000)⟩⟩,
   .regular ⟨.polynomial 45,[146, 111, 137, 19, 97],⟨areaIndex (1,4,5),true,(13889/125000)⟩⟩, .regular ⟨.polynomial 46,[21, 38, 34, 110, 19],⟨areaIndex (0,4,8),true,(153031/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 103, 15, 111, 81],⟨areaIndex (1,4,8),true,(143353/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 150, 125, 23, 0, 142, 33],⟨areaIndex (1,4,7),true,(156869/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 32, 17, 143, 5, 37, 92],⟨areaIndex (0,7,9),true,(5127/50000)⟩⟩, .regular ⟨.polynomial 48,[116, 33, 142, 11, 22, 1, 102],⟨areaIndex (1,5,7),true,(110801/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(110801/1000000)⟩, ⟨areaIndex (0,7,9),true,(5127/50000)⟩, ⟨areaIndex (1,4,7),true,(156869/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(143353/1000000)⟩, ⟨areaIndex (0,4,8),true,(153031/1000000)⟩, ⟨areaIndex (1,4,5),true,(13889/125000)⟩,
   ⟨areaIndex (3,5,9),true,(106009/500000)⟩, ⟨areaIndex (1,3,9),true,(34571/250000)⟩, ⟨areaIndex (3,8,9),true,(33077/250000)⟩,
   ⟨areaIndex (0,3,9),true,(101437/500000)⟩, ⟨areaIndex (2,3,8),true,(144923/1000000)⟩, ⟨areaIndex (2,3,7),true,(136993/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[148, 128, 11, 31, 145, 20, 29],⟨areaIndex (0,2,7),true,(6759/62500)⟩⟩, .regular ⟨.polynomial 50,[27, 41, 15, 0, 10, 123, 100],⟨areaIndex (2,3,7),true,(30359/200000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 124, 17, 47, 126, 48, 57],⟨areaIndex (4,7,9),true,(179387/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 109, 17, 41, 12, 49, 102],⟨areaIndex (3,5,7),true,(146689/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[157, 47, 30, 132, 156, 41, 98],⟨areaIndex (0,7,8),true,(103313/1000000)⟩⟩, .regular ⟨.polynomial 21,[150, 43, 1],⟨areaIndex (0,3,5),true,(368023/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[151, 1, 43],⟨areaIndex (0,3,8),true,(62581/200000)⟩⟩, .regular ⟨.polynomial 52,[45, 8, 113],⟨areaIndex (0,5,9),true,(161937/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 55, 5],⟨areaIndex (1,4,9),true,(45943/100000)⟩⟩, .regular ⟨.polynomial 26,[19, 130, 124],⟨areaIndex (2,3,4),true,(330923/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[65, 97, 25],⟨areaIndex (3,5,9),false,(101777/125000)⟩⟩, .regular ⟨.polynomial 27,[126, 19, 118],⟨areaIndex (3,4,9),true,(79577/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(79577/250000)⟩, ⟨areaIndex (3,5,9),false,(101777/125000)⟩, ⟨areaIndex (2,3,4),true,(330923/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(45943/100000)⟩, ⟨areaIndex (0,5,9),true,(161937/500000)⟩, ⟨areaIndex (0,3,8),true,(62581/200000)⟩,
   ⟨areaIndex (0,3,5),true,(368023/1000000)⟩, ⟨areaIndex (0,7,8),true,(103313/1000000)⟩, ⟨areaIndex (3,5,7),true,(146689/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(179387/1000000)⟩, ⟨areaIndex (2,3,7),true,(30359/200000)⟩, ⟨areaIndex (0,2,7),true,(6759/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [32, 41] ⟨areaIndex (1,2,3),true,(118177/1000000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(669077/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (2,3,4),false,(345737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[118, 60, 54, 160, 164, 22, 6],⟨areaIndex (1,7,9),true,(8963/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[119, 131, 20, 9, 164, 6],⟨areaIndex (2,3,8),true,(75623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[120, 132, 21, 10, 26, 5],⟨areaIndex (3,8,9),true,(139563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[54, 55, 13, 163, 172, 5, 38],⟨areaIndex (1,2,7),true,(66081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[117, 125, 20, 57, 45, 136, 7],⟨areaIndex (3,4,7),true,(41191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[118, 126, 21, 58, 13, 133, 2],⟨areaIndex (3,7,8),true,(4921/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[119, 127, 22, 59, 25, 130, 128],⟨areaIndex (4,7,8),true,(99343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[118, 144, 24, 3, 40, 54, 129],⟨areaIndex (7,8,9),true,(128359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[58, 51, 151, 4, 28, 39, 132],⟨areaIndex (4,5,7),true,(31463/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(31463/250000)⟩, ⟨areaIndex (7,8,9),true,(128359/1000000)⟩, ⟨areaIndex (4,7,8),true,(99343/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4921/40000)⟩, ⟨areaIndex (3,4,7),true,(41191/125000)⟩, ⟨areaIndex (1,2,7),true,(66081/500000)⟩,
   ⟨areaIndex (3,8,9),true,(139563/1000000)⟩, ⟨areaIndex (2,3,8),true,(75623/500000)⟩, ⟨areaIndex (1,7,9),true,(8963/62500)⟩,
   ⟨areaIndex (2,3,4),false,(345737/500000)⟩, ⟨areaIndex (2,4,5),false,(669077/1000000)⟩, ⟨areaIndex (1,2,3),true,(118177/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 20, 24, 36, 159, 148, 39],⟨areaIndex (2,7,9),true,(30351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[54, 4, 153, 37, 177, 51, 29],⟨areaIndex (0,4,7),true,(50597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 5, 154, 38, 177, 20, 56],⟨areaIndex (0,5,7),true,(144161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 142, 148, 10, 175, 130],⟨areaIndex (0,3,8),false,(36537/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 143, 149, 11, 125, 124],⟨areaIndex (1,2,8),false,(660517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[115, 138, 142, 144, 153, 56, 44],⟨areaIndex (2,8,9),true,(140201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[54, 8, 9, 145, 183, 182, 64],⟨areaIndex (0,1,8),true,(55283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[116, 138, 13, 146, 25, 174, 23],⟨areaIndex (0,5,8),true,(160793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[117, 139, 14, 147, 126, 39],⟨areaIndex (1,3,8),false,(636091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[118, 140, 15, 148, 31, 155, 8],⟨areaIndex (2,7,8),true,(20937/200000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [49, 20] ⟨areaIndex (2,4,9),true,(96573/500000)⟩, .regular ⟨.polynomial 31,[30, 13],⟨areaIndex (0,3,4),true,(354753/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(354753/500000)⟩, ⟨areaIndex (2,4,9),true,(96573/500000)⟩, ⟨areaIndex (2,7,8),true,(20937/200000)⟩,
   ⟨areaIndex (1,3,8),false,(636091/1000000)⟩, ⟨areaIndex (0,5,8),true,(160793/1000000)⟩, ⟨areaIndex (0,1,8),true,(55283/500000)⟩,
   ⟨areaIndex (2,8,9),true,(140201/1000000)⟩, ⟨areaIndex (1,2,8),false,(660517/1000000)⟩, ⟨areaIndex (0,3,8),false,(36537/62500)⟩,
   ⟨areaIndex (0,5,7),true,(144161/1000000)⟩, ⟨areaIndex (0,4,7),true,(50597/250000)⟩, ⟨areaIndex (2,7,9),true,(30351/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[164, 14],⟨areaIndex (1,3,4),true,(699193/1000000)⟩⟩, .regular ⟨.polynomial 33,[140, 182, 11],⟨areaIndex (3,4,7),false,(553453/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[183, 11, 34],⟨areaIndex (0,3,5),true,(7677/20000)⟩⟩, .regular ⟨.polynomial 35,[184, 34, 18],⟨areaIndex (0,3,8),true,(159669/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 42, 162],⟨areaIndex (1,2,4),true,(382031/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 169, 7],⟨areaIndex (1,2,8),true,(329847/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 26, 39],⟨areaIndex (1,4,9),true,(29979/62500)⟩⟩, .regular ⟨.polynomial 39,[171, 27, 20],⟨areaIndex (1,8,9),true,(364767/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 165, 159],⟨areaIndex (2,3,4),true,(168623/500000)⟩⟩, .regular ⟨.polynomial 41,[167, 165, 21],⟨areaIndex (2,4,5),true,(77963/250000)⟩⟩,
   .regular ⟨.polynomial 42,[166, 21, 152],⟨areaIndex (2,5,9),true,(76851/250000)⟩⟩, .regular ⟨.polynomial 2,[162, 29, 154],⟨areaIndex (3,4,9),true,(325563/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(325563/1000000)⟩, ⟨areaIndex (2,5,9),true,(76851/250000)⟩, ⟨areaIndex (2,4,5),true,(77963/250000)⟩,
   ⟨areaIndex (2,3,4),true,(168623/500000)⟩, ⟨areaIndex (1,8,9),true,(364767/1000000)⟩, ⟨areaIndex (1,4,9),true,(29979/62500)⟩,
   ⟨areaIndex (1,2,8),true,(329847/1000000)⟩, ⟨areaIndex (1,2,4),true,(382031/1000000)⟩, ⟨areaIndex (0,3,8),true,(159669/500000)⟩,
   ⟨areaIndex (0,3,5),true,(7677/20000)⟩, ⟨areaIndex (3,4,7),false,(553453/1000000)⟩, ⟨areaIndex (1,3,4),true,(699193/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[7, 55, 183, 11, 139],⟨areaIndex (1,2,3),true,(65891/500000)⟩⟩, .regular ⟨.polynomial 4,[202, 29, 194, 12, 152],⟨areaIndex (1,3,7),true,(67643/500000)⟩⟩,
   .regular ⟨.polynomial 5,[198, 165, 10, 5, 153],⟨areaIndex (2,3,8),true,(156133/1000000)⟩⟩, .regular ⟨.polynomial 6,[199, 3, 15, 175, 36],⟨areaIndex (0,3,9),true,(44233/200000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 4, 0, 167, 155],⟨areaIndex (3,8,9),true,(146709/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 5, 16, 177, 38],⟨areaIndex (1,3,9),true,(39021/250000)⟩⟩,
   .regular ⟨.polynomial 44,[179, 6, 178, 171, 39],⟨areaIndex (3,5,9),true,(234793/1000000)⟩⟩, .regular ⟨.polynomial 45,[207, 172, 198, 18, 158],⟨areaIndex (1,4,5),true,(6959/62500)⟩⟩,
   .regular ⟨.polynomial 46,[20, 34, 30, 171, 18],⟨areaIndex (0,4,8),true,(80681/500000)⟩⟩, .regular ⟨.polynomial 11,[20, 164, 14, 172, 142],⟨areaIndex (1,4,8),true,(157973/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[36, 211, 186, 22, 0, 203, 30],⟨areaIndex (1,4,7),true,(16369/100000)⟩⟩, .regular ⟨.polynomial 47,[11, 93, 16, 204, 5, 33, 153],⟨areaIndex (0,7,9),true,(12179/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(12179/100000)⟩, ⟨areaIndex (1,4,7),true,(16369/100000)⟩, ⟨areaIndex (1,4,8),true,(157973/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(80681/500000)⟩, ⟨areaIndex (1,4,5),true,(6959/62500)⟩, ⟨areaIndex (3,5,9),true,(234793/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(39021/250000)⟩, ⟨areaIndex (3,8,9),true,(146709/1000000)⟩, ⟨areaIndex (0,3,9),true,(44233/200000)⟩,
   ⟨areaIndex (2,3,8),true,(156133/1000000)⟩, ⟨areaIndex (1,3,7),true,(67643/500000)⟩, ⟨areaIndex (1,2,3),true,(65891/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[177, 94, 203, 10, 21, 1, 163],⟨areaIndex (1,5,7),true,(30469/250000)⟩⟩, .regular ⟨.polynomial 49,[209, 189, 59, 30, 206, 19, 28],⟨areaIndex (0,2,7),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 37, 14, 0, 10, 184, 161],⟨areaIndex (2,3,7),true,(81639/500000)⟩⟩, .regular ⟨.polynomial 51,[8, 185, 16, 43, 187, 39, 118],⟨areaIndex (4,7,9),true,(37403/200000)⟩⟩,
   .regular ⟨.polynomial 56,[189, 171, 17, 179, 188, 173, 53],⟨areaIndex (2,4,8),true,(93591/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 171, 17, 38, 13, 41, 164],⟨areaIndex (3,5,7),true,(1999/12500)⟩⟩,
   .regular ⟨.polynomial 18,[219, 44, 30, 194, 218, 45, 160],⟨areaIndex (0,7,8),true,(105113/1000000)⟩⟩, .regular ⟨.polynomial 21,[212, 40, 1],⟨areaIndex (0,3,5),true,(397081/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[213, 1, 47],⟨areaIndex (0,3,8),true,(160569/500000)⟩⟩, .regular ⟨.polynomial 52,[42, 9, 175],⟨areaIndex (0,5,9),true,(358951/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[51, 11, 192],⟨areaIndex (1,2,4),true,(97213/250000)⟩⟩, .regular ⟨.polynomial 25,[21, 199, 50],⟨areaIndex (1,3,8),true,(351311/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(351311/1000000)⟩, ⟨areaIndex (1,2,4),true,(97213/250000)⟩, ⟨areaIndex (0,5,9),true,(358951/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(160569/500000)⟩, ⟨areaIndex (0,3,5),true,(397081/1000000)⟩, ⟨areaIndex (0,7,8),true,(105113/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1999/12500)⟩, ⟨areaIndex (2,4,8),true,(93591/1000000)⟩, ⟨areaIndex (4,7,9),true,(37403/200000)⟩,
   ⟨areaIndex (2,3,7),true,(81639/500000)⟩, ⟨areaIndex (0,2,7),true,(14207/125000)⟩, ⟨areaIndex (1,5,7),true,(30469/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[13, 56, 8],⟨areaIndex (1,4,9),true,(494113/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 8, 188],⟨areaIndex (2,3,4),true,(85681/250000)⟩⟩,
   .regular ⟨.polynomial 54,[129, 161, 27],⟨areaIndex (3,5,9),false,(809427/1000000)⟩⟩, .regular ⟨.polynomial 27,[190, 22, 182],⟨areaIndex (3,4,9),true,(332709/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,5),false,(164319/250000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(172037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[181, 58, 52, 223, 227, 24, 5],⟨areaIndex (1,7,9),true,(151987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[182, 194, 22, 10, 227, 5],⟨areaIndex (2,3,8),true,(3973/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[183, 195, 23, 11, 28, 4],⟨areaIndex (3,8,9),true,(150103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[53, 60, 14, 226, 235, 32, 39],⟨areaIndex (1,2,7),true,(34413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[180, 188, 22, 55, 46, 199, 6],⟨areaIndex (3,4,7),true,(166643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[181, 189, 23, 56, 14, 196, 2],⟨areaIndex (3,7,8),true,(126459/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(126459/1000000)⟩, ⟨areaIndex (3,4,7),true,(166643/500000)⟩, ⟨areaIndex (1,2,7),true,(34413/250000)⟩,
   ⟨areaIndex (3,8,9),true,(150103/1000000)⟩, ⟨areaIndex (2,3,8),true,(3973/25000)⟩, ⟨areaIndex (1,7,9),true,(151987/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(172037/250000)⟩, ⟨areaIndex (2,4,5),false,(164319/250000)⟩, ⟨areaIndex (3,4,9),true,(332709/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(809427/1000000)⟩, ⟨areaIndex (2,3,4),true,(85681/250000)⟩, ⟨areaIndex (1,4,9),true,(494113/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[182, 190, 24, 57, 27, 193, 191],⟨areaIndex (4,7,8),true,(100223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[181, 207, 26, 3, 41, 55, 192],⟨areaIndex (7,8,9),true,(135533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 52, 214, 4, 30, 40, 195],⟨areaIndex (4,5,7),true,(126721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[181, 202, 29, 15, 16, 9],⟨areaIndex (2,4,8),false,(9557/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[181, 22, 27, 38, 223, 212, 41],⟨areaIndex (2,7,9),true,(122293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[56, 5, 217, 39, 241, 53, 32],⟨areaIndex (0,4,7),true,(102907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 6, 218, 40, 241, 22, 58],⟨areaIndex (0,5,7),true,(37969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[13, 206, 26, 11, 239, 194],⟨areaIndex (0,3,8),false,(291293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[14, 207, 27, 12, 189, 188],⟨areaIndex (1,2,8),false,(659889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[179, 202, 206, 208, 217, 58, 46],⟨areaIndex (2,8,9),true,(18001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[56, 9, 10, 209, 247, 246, 128],⟨areaIndex (0,1,8),true,(110861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[180, 202, 14, 210, 27, 238, 25],⟨areaIndex (0,5,8),true,(169387/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(169387/1000000)⟩, ⟨areaIndex (0,1,8),true,(110861/1000000)⟩, ⟨areaIndex (2,8,9),true,(18001/125000)⟩,
   ⟨areaIndex (1,2,8),false,(659889/1000000)⟩, ⟨areaIndex (0,3,8),false,(291293/500000)⟩, ⟨areaIndex (0,5,7),true,(37969/250000)⟩,
   ⟨areaIndex (0,4,7),true,(102907/500000)⟩, ⟨areaIndex (2,7,9),true,(122293/1000000)⟩, ⟨areaIndex (2,4,8),false,(9557/31250)⟩,
   ⟨areaIndex (4,5,7),true,(126721/1000000)⟩, ⟨areaIndex (7,8,9),true,(135533/1000000)⟩, ⟨areaIndex (4,7,8),true,(100223/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[181, 203, 15, 211, 190, 42],⟨areaIndex (1,3,8),false,(126741/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[182, 204, 16, 212, 34, 219, 8],⟨areaIndex (2,7,8),true,(106343/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [51, 21] ⟨areaIndex (2,4,9),true,(49541/250000)⟩, .regular ⟨.polynomial 31,[32, 14],⟨areaIndex (0,3,4),true,(356093/500000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 15],⟨areaIndex (1,3,4),true,(700073/1000000)⟩⟩, .regular ⟨.polynomial 33,[204, 246, 11],⟨areaIndex (3,4,7),false,(550027/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[247, 11, 36],⟨areaIndex (0,3,5),true,(101199/250000)⟩⟩, .regular ⟨.polynomial 35,[248, 36, 19],⟨areaIndex (0,3,8),true,(81143/250000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 45, 226],⟨areaIndex (1,2,4),true,(197171/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 233, 7],⟨areaIndex (1,2,8),true,(67399/200000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 27, 42],⟨areaIndex (1,4,9),true,(125673/250000)⟩⟩, .regular ⟨.polynomial 39,[235, 28, 21],⟨areaIndex (1,8,9),true,(9513/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(9513/25000)⟩, ⟨areaIndex (1,4,9),true,(125673/250000)⟩, ⟨areaIndex (1,2,8),true,(67399/200000)⟩,
   ⟨areaIndex (1,2,4),true,(197171/500000)⟩, ⟨areaIndex (0,3,8),true,(81143/250000)⟩, ⟨areaIndex (0,3,5),true,(101199/250000)⟩,
   ⟨areaIndex (3,4,7),false,(550027/1000000)⟩, ⟨areaIndex (1,3,4),true,(700073/1000000)⟩, ⟨areaIndex (0,3,4),true,(356093/500000)⟩,
   ⟨areaIndex (2,4,9),true,(49541/250000)⟩, ⟨areaIndex (2,7,8),true,(106343/1000000)⟩, ⟨areaIndex (1,3,8),false,(126741/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[28, 43, 223],⟨areaIndex (2,3,4),true,(345511/1000000)⟩⟩, .regular ⟨.polynomial 41,[231, 229, 22],⟨areaIndex (2,4,5),true,(312721/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[230, 21, 216],⟨areaIndex (2,5,9),true,(308293/1000000)⟩⟩, .regular ⟨.polynomial 2,[226, 30, 218],⟨areaIndex (3,4,9),true,(336103/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 58, 247, 11, 203],⟨areaIndex (1,2,3),true,(70813/500000)⟩⟩, .regular ⟨.polynomial 4,[266, 30, 258, 12, 216],⟨areaIndex (1,3,7),true,(136051/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[262, 229, 10, 5, 217],⟨areaIndex (2,3,8),true,(161373/1000000)⟩⟩, .regular ⟨.polynomial 6,[263, 3, 15, 239, 37],⟨areaIndex (0,3,9),true,(113343/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 4, 0, 231, 219],⟨areaIndex (3,8,9),true,(19169/125000)⟩⟩, .regular ⟨.polynomial 8,[4, 5, 16, 241, 39],⟨areaIndex (1,3,9),true,(20473/125000)⟩⟩,
   .regular ⟨.polynomial 44,[243, 6, 242, 235, 40],⟨areaIndex (3,5,9),true,(48469/200000)⟩⟩, .regular ⟨.polynomial 45,[271, 236, 262, 18, 222],⟨areaIndex (1,4,5),true,(111441/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(111441/1000000)⟩, ⟨areaIndex (3,5,9),true,(48469/200000)⟩, ⟨areaIndex (1,3,9),true,(20473/125000)⟩,
   ⟨areaIndex (3,8,9),true,(19169/125000)⟩, ⟨areaIndex (0,3,9),true,(113343/500000)⟩, ⟨areaIndex (2,3,8),true,(161373/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(136051/1000000)⟩, ⟨areaIndex (1,2,3),true,(70813/500000)⟩, ⟨areaIndex (3,4,9),true,(336103/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308293/1000000)⟩, ⟨areaIndex (2,4,5),true,(312721/1000000)⟩, ⟨areaIndex (2,3,4),true,(345511/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[20, 35, 30, 235, 18],⟨areaIndex (0,4,8),true,(16457/100000)⟩⟩, .regular ⟨.polynomial 11,[20, 228, 14, 236, 206],⟨areaIndex (1,4,8),true,(161177/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 275, 250, 22, 0, 267, 30],⟨areaIndex (1,4,7),true,(165421/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 157, 16, 268, 5, 33, 217],⟨areaIndex (0,7,9),true,(127739/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[241, 158, 267, 10, 21, 1, 227],⟨areaIndex (1,5,7),true,(5073/40000)⟩⟩, .regular ⟨.polynomial 49,[273, 253, 62, 30, 270, 19, 28],⟨areaIndex (0,2,7),true,(117213/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 37, 14, 0, 10, 248, 225],⟨areaIndex (2,3,7),true,(16767/100000)⟩⟩, .regular ⟨.polynomial 51,[8, 249, 16, 44, 251, 40, 182],⟨areaIndex (4,7,9),true,(95057/500000)⟩⟩,
   .regular ⟨.polynomial 56,[253, 235, 17, 243, 252, 237, 40],⟨areaIndex (3,5,9),true,(62361/250000)⟩⟩, .regular ⟨.polynomial 56,[254, 236, 18, 244, 253, 238, 54],⟨areaIndex (2,4,8),true,(47123/500000)⟩⟩,
   .regular ⟨.polynomial 17,[30, 236, 18, 39, 14, 43, 229],⟨areaIndex (3,5,7),true,(165889/1000000)⟩⟩, .regular ⟨.polynomial 18,[284, 46, 31, 259, 283, 47, 225],⟨areaIndex (0,7,8),true,(105947/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(105947/1000000)⟩, ⟨areaIndex (3,5,7),true,(165889/1000000)⟩, ⟨areaIndex (2,4,8),true,(47123/500000)⟩,
   ⟨areaIndex (3,5,9),true,(62361/250000)⟩, ⟨areaIndex (4,7,9),true,(95057/500000)⟩, ⟨areaIndex (2,3,7),true,(16767/100000)⟩,
   ⟨areaIndex (0,2,7),true,(117213/1000000)⟩, ⟨areaIndex (1,5,7),true,(5073/40000)⟩, ⟨areaIndex (0,7,9),true,(127739/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(165421/1000000)⟩, ⟨areaIndex (1,4,8),true,(161177/1000000)⟩, ⟨areaIndex (0,4,8),true,(16457/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[277, 41, 1],⟨areaIndex (0,3,5),true,(82153/200000)⟩⟩, .regular ⟨.polynomial 22,[278, 1, 49],⟨areaIndex (0,3,8),true,(162703/500000)⟩⟩,
   .regular ⟨.polynomial 52,[43, 10, 240],⟨areaIndex (0,5,9),true,(74523/200000)⟩⟩, .regular ⟨.polynomial 57,[53, 12, 257],⟨areaIndex (1,2,4),true,(396073/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 264, 52],⟨areaIndex (1,3,8),true,(35551/100000)⟩⟩, .regular ⟨.polynomial 53,[14, 58, 9],⟨areaIndex (1,4,9),true,(253761/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 8, 253],⟨areaIndex (2,3,4),true,(348619/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 259, 8],⟨areaIndex (2,3,5),true,(426559/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[195, 227, 29],⟨areaIndex (3,5,9),false,(404269/500000)⟩⟩, .regular ⟨.polynomial 27,[256, 24, 248],⟨areaIndex (3,4,9),true,(42419/125000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(573441/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(651381/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(651381/1000000)⟩, ⟨areaIndex (3,4,5),false,(573441/1000000)⟩, ⟨areaIndex (3,4,9),true,(42419/125000)⟩,
   ⟨areaIndex (3,5,9),false,(404269/500000)⟩, ⟨areaIndex (2,3,5),true,(426559/1000000)⟩, ⟨areaIndex (2,3,4),true,(348619/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(253761/500000)⟩, ⟨areaIndex (1,3,8),true,(35551/100000)⟩, ⟨areaIndex (1,2,4),true,(396073/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(74523/200000)⟩, ⟨areaIndex (0,3,8),true,(162703/500000)⟩, ⟨areaIndex (0,3,5),true,(82153/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[34],⟨areaIndex (2,3,4),false,(687279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[248, 62, 55, 290, 294, 27, 7],⟨areaIndex (1,7,9),true,(77789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[249, 261, 25, 12, 298, 240],⟨areaIndex (1,4,8),false,(441909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[250, 262, 26, 13, 295, 8],⟨areaIndex (2,3,8),true,(20363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[251, 263, 27, 14, 32, 6],⟨areaIndex (3,8,9),true,(154927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[57, 65, 17, 294, 303, 36, 43],⟨areaIndex (1,2,7),true,(17599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[248, 256, 26, 59, 50, 267, 8],⟨areaIndex (3,4,7),true,(335187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[249, 257, 27, 60, 17, 264, 2],⟨areaIndex (3,7,8),true,(128243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[250, 258, 28, 61, 31, 261, 259],⟨areaIndex (4,7,8),true,(50281/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[249, 275, 30, 3, 45, 59, 260],⟨areaIndex (7,8,9),true,(69169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[61, 56, 282, 4, 34, 44, 263],⟨areaIndex (4,5,7),true,(126937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[249, 270, 33, 18, 19, 10],⟨areaIndex (2,4,8),false,(301409/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(301409/1000000)⟩, ⟨areaIndex (4,5,7),true,(126937/1000000)⟩, ⟨areaIndex (7,8,9),true,(69169/500000)⟩,
   ⟨areaIndex (4,7,8),true,(50281/500000)⟩, ⟨areaIndex (3,7,8),true,(128243/1000000)⟩, ⟨areaIndex (3,4,7),true,(335187/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17599/125000)⟩, ⟨areaIndex (3,8,9),true,(154927/1000000)⟩, ⟨areaIndex (2,3,8),true,(20363/125000)⟩,
   ⟨areaIndex (1,4,8),false,(441909/1000000)⟩, ⟨areaIndex (1,7,9),true,(77789/500000)⟩, ⟨areaIndex (2,3,4),false,(687279/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[249, 25, 31, 42, 291, 280, 45],⟨areaIndex (2,7,9),true,(122581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[60, 5, 285, 43, 309, 57, 36],⟨areaIndex (0,4,7),true,(207341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 6, 286, 44, 309, 25, 62],⟨areaIndex (0,5,7),true,(156033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 274, 29, 11, 307, 262],⟨areaIndex (0,3,8),false,(1817/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 275, 30, 12, 47, 254],⟨areaIndex (1,3,8),false,(157873/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[18, 270, 274, 276, 285, 62, 50],⟨areaIndex (2,8,9),true,(144971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[60, 9, 10, 277, 315, 314, 196],⟨areaIndex (0,1,8),true,(110973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[248, 270, 14, 278, 30, 306, 28],⟨areaIndex (0,5,8),true,(43263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[249, 271, 15, 279, 37, 286, 7],⟨areaIndex (2,7,8),true,(10697/100000)⟩⟩, .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [54, 21] ⟨areaIndex (2,4,9),true,(4993/25000)⟩,
   .regular ⟨.polynomial 31,[34, 13],⟨areaIndex (0,3,4),true,(713359/1000000)⟩⟩, .regular ⟨.polynomial 32,[295, 14],⟨areaIndex (1,3,4),true,(175103/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(175103/250000)⟩, ⟨areaIndex (0,3,4),true,(713359/1000000)⟩, ⟨areaIndex (2,4,9),true,(4993/25000)⟩,
   ⟨areaIndex (2,7,8),true,(10697/100000)⟩, ⟨areaIndex (0,5,8),true,(43263/250000)⟩, ⟨areaIndex (0,1,8),true,(110973/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(144971/1000000)⟩, ⟨areaIndex (1,3,8),false,(157873/250000)⟩, ⟨areaIndex (0,3,8),false,(1817/3125)⟩,
   ⟨areaIndex (0,5,7),true,(156033/1000000)⟩, ⟨areaIndex (0,4,7),true,(207341/1000000)⟩, ⟨areaIndex (2,7,9),true,(122581/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[271, 313, 10],⟨areaIndex (3,4,7),false,(1097/2000)⟩⟩, .regular ⟨.polynomial 34,[314, 10, 38],⟨areaIndex (0,3,5),true,(207461/500000)⟩⟩,
   .regular ⟨.polynomial 35,[315, 38, 18],⟨areaIndex (0,3,8),true,(32719/100000)⟩⟩, .regular ⟨.polynomial 59,[13, 47, 43],⟨areaIndex (0,4,9),true,(262597/500000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 49, 294],⟨areaIndex (1,2,4),true,(399213/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 301, 8],⟨areaIndex (1,2,8),true,(170381/500000)⟩⟩,
   .regular ⟨.polynomial 60,[60, 302, 22],⟨areaIndex (1,3,8),true,(178647/500000)⟩⟩, .regular ⟨.polynomial 38,[52, 29, 47],⟨areaIndex (1,4,9),true,(511113/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[304, 30, 22],⟨areaIndex (1,8,9),true,(96729/250000)⟩⟩, .regular ⟨.polynomial 40,[29, 47, 292],⟨areaIndex (2,3,4),true,(7003/20000)⟩⟩,
   .regular ⟨.polynomial 41,[300, 298, 23],⟨areaIndex (2,4,5),true,(312937/1000000)⟩⟩, .regular ⟨.polynomial 42,[299, 22, 285],⟨areaIndex (2,5,9),true,(308581/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(308581/1000000)⟩, ⟨areaIndex (2,4,5),true,(312937/1000000)⟩, ⟨areaIndex (2,3,4),true,(7003/20000)⟩,
   ⟨areaIndex (1,8,9),true,(96729/250000)⟩, ⟨areaIndex (1,4,9),true,(511113/1000000)⟩, ⟨areaIndex (1,3,8),true,(178647/500000)⟩,
   ⟨areaIndex (1,2,8),true,(170381/500000)⟩, ⟨areaIndex (1,2,4),true,(399213/1000000)⟩, ⟨areaIndex (0,4,9),true,(262597/500000)⟩,
   ⟨areaIndex (0,3,8),true,(32719/100000)⟩, ⟨areaIndex (0,3,5),true,(207461/500000)⟩, ⟨areaIndex (3,4,7),false,(1097/2000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 2,[295, 31, 287],⟨areaIndex (3,4,9),true,(340927/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 63, 316, 13, 272],⟨areaIndex (1,2,3),true,(145949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[335, 31, 327, 14, 285],⟨areaIndex (1,3,7),true,(136427/1000000)⟩⟩, .regular ⟨.polynomial 5,[331, 298, 12, 5, 286],⟨areaIndex (2,3,8),true,(82113/500000)⟩⟩,
   .regular ⟨.polynomial 6,[332, 3, 17, 308, 39],⟨areaIndex (0,3,9),true,(114503/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 4, 17, 309, 40],⟨areaIndex (1,3,9),true,(6687/40000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 293, 14, 301, 271],⟨areaIndex (0,4,8),true,(165973/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 294, 11, 302, 272],⟨areaIndex (1,4,8),true,(162351/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 295, 11, 303, 41],⟨areaIndex (3,8,9),true,(156619/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 342, 317, 22, 1, 334, 29],⟨areaIndex (1,4,7),true,(166211/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 224, 14, 335, 4, 32, 284],⟨areaIndex (0,7,9),true,(130223/1000000)⟩⟩, .regular ⟨.polynomial 48,[308, 225, 334, 8, 21, 1, 294],⟨areaIndex (1,5,7),true,(5169/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5169/40000)⟩, ⟨areaIndex (0,7,9),true,(130223/1000000)⟩, ⟨areaIndex (1,4,7),true,(166211/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156619/1000000)⟩, ⟨areaIndex (1,4,8),true,(162351/1000000)⟩, ⟨areaIndex (0,4,8),true,(165973/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(6687/40000)⟩, ⟨areaIndex (0,3,9),true,(114503/500000)⟩, ⟨areaIndex (2,3,8),true,(82113/500000)⟩,
   ⟨areaIndex (1,3,7),true,(136427/1000000)⟩, ⟨areaIndex (1,2,3),true,(145949/1000000)⟩, ⟨areaIndex (3,4,9),true,(340927/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[340, 320, 65, 29, 337, 18, 31],⟨areaIndex (0,2,7),true,(118979/1000000)⟩⟩, .regular ⟨.polynomial 50,[26, 36, 12, 0, 8, 315, 292],⟨areaIndex (2,3,7),true,(84819/500000)⟩⟩,
   .regular ⟨.polynomial 51,[65, 316, 14, 43, 318, 39, 249],⟨areaIndex (4,7,9),true,(38401/200000)⟩⟩, .regular ⟨.polynomial 56,[55, 302, 15, 310, 319, 304, 39],⟨areaIndex (3,5,9),true,(255523/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[56, 303, 16, 311, 320, 305, 55],⟨areaIndex (2,4,8),true,(47627/500000)⟩⟩, .regular ⟨.polynomial 17,[30, 303, 16, 38, 12, 42, 296],⟨areaIndex (3,5,7),true,(33769/200000)⟩⟩,
   .regular ⟨.polynomial 18,[351, 45, 31, 326, 350, 46, 292],⟨areaIndex (0,7,8),true,(106337/1000000)⟩⟩, .regular ⟨.polynomial 21,[344, 40, 1],⟨areaIndex (0,3,5),true,(208939/500000)⟩⟩,
   .regular ⟨.polynomial 22,[345, 1, 48],⟨areaIndex (0,3,8),true,(16379/50000)⟩⟩, .regular ⟨.polynomial 52,[42, 10, 307],⟨areaIndex (0,5,9),true,(47407/125000)⟩⟩,
   .regular ⟨.polynomial 57,[52, 12, 324],⟨areaIndex (1,2,4),true,(400003/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 331, 51],⟨areaIndex (1,3,8),true,(35767/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(35767/100000)⟩, ⟨areaIndex (1,2,4),true,(400003/1000000)⟩, ⟨areaIndex (0,5,9),true,(47407/125000)⟩,
   ⟨areaIndex (0,3,8),true,(16379/50000)⟩, ⟨areaIndex (0,3,5),true,(208939/500000)⟩, ⟨areaIndex (0,7,8),true,(106337/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(33769/200000)⟩, ⟨areaIndex (2,4,8),true,(47627/500000)⟩, ⟨areaIndex (3,5,9),true,(255523/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(38401/200000)⟩, ⟨areaIndex (2,3,7),true,(84819/500000)⟩, ⟨areaIndex (0,2,7),true,(118979/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[14, 58, 9],⟨areaIndex (1,4,9),true,(256897/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 8, 320],⟨areaIndex (2,3,4),true,(2203/6250)⟩⟩,
   .regular ⟨.polynomial 58,[12, 326, 8],⟨areaIndex (2,3,5),true,(431483/1000000)⟩⟩, .regular ⟨.polynomial 54,[262, 294, 27],⟨areaIndex (3,5,9),false,(3233/4000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 19, 315],⟨areaIndex (3,4,9),true,(342619/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(568517/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(4047/6250)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(687063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[315, 61, 54, 357, 361, 26, 7],⟨areaIndex (1,7,9),true,(7861/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[316, 328, 26, 12, 365, 307],⟨areaIndex (1,4,8),false,(439619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[317, 329, 27, 13, 362, 8],⟨areaIndex (2,3,8),true,(82643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[318, 330, 28, 14, 30, 6],⟨areaIndex (3,8,9),true,(157311/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(157311/1000000)⟩, ⟨areaIndex (2,3,8),true,(82643/500000)⟩, ⟨areaIndex (1,4,8),false,(439619/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7861/50000)⟩, ⟨areaIndex (2,3,4),false,(687063/1000000)⟩, ⟨areaIndex (2,4,5),false,(4047/6250)⟩,
   ⟨areaIndex (3,4,5),false,(568517/1000000)⟩, ⟨areaIndex (3,4,9),true,(342619/1000000)⟩, ⟨areaIndex (3,5,9),false,(3233/4000)⟩,
   ⟨areaIndex (2,3,5),true,(431483/1000000)⟩, ⟨areaIndex (2,3,4),true,(2203/6250)⟩, ⟨areaIndex (1,4,9),true,(256897/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[56, 64, 17, 361, 370, 34, 42],⟨areaIndex (1,2,7),true,(17789/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[57, 65, 18, 362, 360, 334, 326],⟨areaIndex (4,5,7),true,(15877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[316, 324, 27, 59, 51, 335, 9],⟨areaIndex (3,4,7),true,(13447/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[317, 325, 28, 60, 18, 332, 3],⟨areaIndex (3,7,8),true,(32297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[318, 326, 29, 61, 33, 329, 327],⟨areaIndex (4,7,8),true,(10071/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[317, 343, 31, 4, 44, 59, 328],⟨areaIndex (7,8,9),true,(139363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[316, 337, 34, 18, 19, 10],⟨areaIndex (2,4,8),false,(299233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[316, 25, 31, 40, 358, 347, 43],⟨areaIndex (2,7,9),true,(122703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[63, 4, 352, 41, 376, 57, 37],⟨areaIndex (0,4,7),true,(13013/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 5, 353, 42, 376, 25, 61],⟨areaIndex (0,5,7),true,(158139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 341, 29, 11, 374, 329],⟨areaIndex (0,3,8),false,(580111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 342, 30, 12, 45, 321],⟨areaIndex (1,3,8),false,(78689/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(78689/125000)⟩, ⟨areaIndex (0,3,8),false,(580111/1000000)⟩, ⟨areaIndex (0,5,7),true,(158139/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(13013/62500)⟩, ⟨areaIndex (2,7,9),true,(122703/1000000)⟩, ⟨areaIndex (2,4,8),false,(299233/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(139363/1000000)⟩, ⟨areaIndex (4,7,8),true,(10071/100000)⟩, ⟨areaIndex (3,7,8),true,(32297/250000)⟩,
   ⟨areaIndex (3,4,7),true,(13447/40000)⟩, ⟨areaIndex (4,5,7),true,(15877/125000)⟩, ⟨areaIndex (1,2,7),true,(17789/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[18, 337, 341, 343, 352, 62, 48],⟨areaIndex (2,8,9),true,(145723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[60, 8, 9, 344, 382, 381, 263],⟨areaIndex (0,1,8),true,(4441/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[315, 337, 14, 345, 30, 373, 28],⟨areaIndex (0,5,8),true,(34979/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[316, 338, 15, 346, 37, 353, 7],⟨areaIndex (2,7,8),true,(429/4000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [52, 21] ⟨areaIndex (2,4,9),true,(4011/20000)⟩, .regular ⟨.polynomial 31,[34, 12],⟨areaIndex (0,3,4),true,(713897/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[362, 13],⟨areaIndex (1,3,4),true,(8757/12500)⟩⟩, .regular ⟨.polynomial 33,[338, 380, 10],⟨areaIndex (3,4,7),false,(547633/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[381, 10, 38],⟨areaIndex (0,3,5),true,(26249/62500)⟩⟩, .regular ⟨.polynomial 35,[382, 38, 17],⟨areaIndex (0,3,8),true,(13141/40000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 47, 43],⟨areaIndex (0,4,9),true,(132609/250000)⟩⟩, .regular ⟨.polynomial 36,[22, 49, 361],⟨areaIndex (1,2,4),true,(401523/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(401523/1000000)⟩, ⟨areaIndex (0,4,9),true,(132609/250000)⟩, ⟨areaIndex (0,3,8),true,(13141/40000)⟩,
   ⟨areaIndex (0,3,5),true,(26249/62500)⟩, ⟨areaIndex (3,4,7),false,(547633/1000000)⟩, ⟨areaIndex (1,3,4),true,(8757/12500)⟩,
   ⟨areaIndex (0,3,4),true,(713897/1000000)⟩, ⟨areaIndex (2,4,9),true,(4011/20000)⟩, ⟨areaIndex (2,7,8),true,(429/4000)⟩,
   ⟨areaIndex (0,5,8),true,(34979/200000)⟩, ⟨areaIndex (0,1,8),true,(4441/40000)⟩, ⟨areaIndex (2,8,9),true,(145723/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 37,[23, 368, 8],⟨areaIndex (1,2,8),true,(171281/500000)⟩⟩, .regular ⟨.polynomial 60,[58, 369, 21],⟨areaIndex (1,3,8),true,(71723/200000)⟩⟩,
   .regular ⟨.polynomial 38,[52, 29, 47],⟨areaIndex (1,4,9),true,(128859/250000)⟩⟩, .regular ⟨.polynomial 39,[371, 30, 21],⟨areaIndex (1,8,9),true,(389583/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 47, 359],⟨areaIndex (2,3,4),true,(17677/50000)⟩⟩, .regular ⟨.polynomial 41,[367, 365, 27],⟨areaIndex (2,4,5),true,(39127/125000)⟩⟩,
   .regular ⟨.polynomial 42,[366, 22, 352],⟨areaIndex (2,5,9),true,(308703/1000000)⟩⟩, .regular ⟨.polynomial 2,[362, 31, 354],⟨areaIndex (3,4,9),true,(343311/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 62, 383, 13, 339],⟨areaIndex (1,2,3),true,(14791/100000)⟩⟩, .regular ⟨.polynomial 4,[402, 30, 394, 14, 352],⟨areaIndex (1,3,7),true,(136619/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[398, 365, 12, 5, 353],⟨areaIndex (2,3,8),true,(166089/1000000)⟩⟩, .regular ⟨.polynomial 6,[399, 3, 17, 375, 39],⟨areaIndex (0,3,9),true,(115039/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(115039/500000)⟩, ⟨areaIndex (2,3,8),true,(166089/1000000)⟩, ⟨areaIndex (1,3,7),true,(136619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14791/100000)⟩, ⟨areaIndex (3,4,9),true,(343311/1000000)⟩, ⟨areaIndex (2,5,9),true,(308703/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(39127/125000)⟩, ⟨areaIndex (2,3,4),true,(17677/50000)⟩, ⟨areaIndex (1,8,9),true,(389583/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(128859/250000)⟩, ⟨areaIndex (1,3,8),true,(71723/200000)⟩, ⟨areaIndex (1,2,8),true,(171281/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[3, 4, 17, 376, 40],⟨areaIndex (1,3,9),true,(84367/500000)⟩⟩, .regular ⟨.polynomial 10,[19, 360, 14, 368, 338],⟨areaIndex (0,4,8),true,(166747/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 361, 11, 369, 339],⟨areaIndex (1,4,8),true,(3259/20000)⟩⟩, .regular ⟨.polynomial 61,[13, 362, 11, 370, 41],⟨areaIndex (3,8,9),true,(79139/500000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 409, 384, 22, 1, 401, 29],⟨areaIndex (1,4,7),true,(41703/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 291, 14, 402, 4, 32, 351],⟨areaIndex (0,7,9),true,(26293/200000)⟩⟩,
   .regular ⟨.polynomial 48,[375, 292, 401, 8, 21, 1, 361],⟨areaIndex (1,5,7),true,(26107/200000)⟩⟩, .regular ⟨.polynomial 49,[407, 387, 65, 29, 404, 18, 31],⟨areaIndex (0,2,7),true,(5999/50000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 36, 12, 0, 8, 382, 359],⟨areaIndex (2,3,7),true,(85319/500000)⟩⟩, .regular ⟨.polynomial 51,[65, 383, 14, 42, 385, 43, 316],⟨areaIndex (4,7,9),true,(193279/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 369, 15, 377, 386, 371, 39],⟨areaIndex (3,5,9),true,(258949/1000000)⟩⟩, .regular ⟨.polynomial 56,[56, 370, 16, 378, 387, 372, 55],⟨areaIndex (2,4,8),true,(95869/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(95869/1000000)⟩, ⟨areaIndex (3,5,9),true,(258949/1000000)⟩, ⟨areaIndex (4,7,9),true,(193279/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(85319/500000)⟩, ⟨areaIndex (0,2,7),true,(5999/50000)⟩, ⟨areaIndex (1,5,7),true,(26107/200000)⟩,
   ⟨areaIndex (0,7,9),true,(26293/200000)⟩, ⟨areaIndex (1,4,7),true,(41703/250000)⟩, ⟨areaIndex (3,8,9),true,(79139/500000)⟩,
   ⟨areaIndex (1,4,8),true,(3259/20000)⟩, ⟨areaIndex (0,4,8),true,(166747/1000000)⟩, ⟨areaIndex (1,3,9),true,(84367/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[30, 370, 16, 38, 12, 46, 363],⟨areaIndex (3,5,7),true,(85161/500000)⟩⟩, .regular ⟨.polynomial 18,[418, 44, 31, 393, 417, 45, 359],⟨areaIndex (0,7,8),true,(106529/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[411, 40, 1],⟨areaIndex (0,3,5),true,(421461/1000000)⟩⟩, .regular ⟨.polynomial 22,[412, 1, 47],⟨areaIndex (0,3,8),true,(328717/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[42, 10, 374],⟨areaIndex (0,5,9),true,(95651/250000)⟩⟩, .regular ⟨.polynomial 57,[52, 12, 391],⟨areaIndex (1,2,4),true,(100531/250000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 398, 50],⟨areaIndex (1,3,8),true,(358807/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 58, 9],⟨areaIndex (1,4,9),true,(517311/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 8, 387],⟨areaIndex (2,3,4),true,(177479/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 393, 8],⟨areaIndex (2,3,5),true,(10849/25000)⟩⟩,
   .regular ⟨.polynomial 54,[329, 361, 27],⟨areaIndex (3,5,9),false,(12627/15625)⟩⟩, .regular ⟨.polynomial 27,[390, 19, 382],⟨areaIndex (3,4,9),true,(172139/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(172139/500000)⟩, ⟨areaIndex (3,5,9),false,(12627/15625)⟩, ⟨areaIndex (2,3,5),true,(10849/25000)⟩,
   ⟨areaIndex (2,3,4),true,(177479/500000)⟩, ⟨areaIndex (1,4,9),true,(517311/1000000)⟩, ⟨areaIndex (1,3,8),true,(358807/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(100531/250000)⟩, ⟨areaIndex (0,5,9),true,(95651/250000)⟩, ⟨areaIndex (0,3,8),true,(328717/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(421461/1000000)⟩, ⟨areaIndex (0,7,8),true,(106529/1000000)⟩, ⟨areaIndex (3,5,7),true,(85161/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(14151/25000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(322521/500000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(85873/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[382, 60, 54, 424, 428, 26, 7],⟨areaIndex (1,7,9),true,(9879/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[383, 395, 26, 12, 432, 374],⟨areaIndex (1,4,8),false,(438421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[384, 396, 27, 13, 429, 8],⟨areaIndex (2,3,8),true,(83359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[385, 397, 28, 14, 30, 6],⟨areaIndex (3,8,9),true,(15853/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[56, 63, 17, 428, 437, 34, 42],⟨areaIndex (1,2,7),true,(143091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[57, 64, 18, 429, 427, 401, 393],⟨areaIndex (4,5,7),true,(31789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[383, 391, 27, 59, 51, 402, 9],⟨areaIndex (3,4,7),true,(168341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[384, 392, 28, 60, 18, 399, 3],⟨areaIndex (3,7,8),true,(129681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[385, 393, 29, 61, 33, 396, 394],⟨areaIndex (4,7,8),true,(12599/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12599/125000)⟩, ⟨areaIndex (3,7,8),true,(129681/1000000)⟩, ⟨areaIndex (3,4,7),true,(168341/500000)⟩,
   ⟨areaIndex (4,5,7),true,(31789/250000)⟩, ⟨areaIndex (1,2,7),true,(143091/1000000)⟩, ⟨areaIndex (3,8,9),true,(15853/100000)⟩,
   ⟨areaIndex (2,3,8),true,(83359/500000)⟩, ⟨areaIndex (1,4,8),false,(438421/1000000)⟩, ⟨areaIndex (1,7,9),true,(9879/62500)⟩,
   ⟨areaIndex (2,3,4),false,(85873/125000)⟩, ⟨areaIndex (2,4,5),false,(322521/500000)⟩, ⟨areaIndex (3,4,5),false,(14151/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[384, 410, 31, 4, 44, 59, 395],⟨areaIndex (7,8,9),true,(34971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[383, 404, 34, 18, 19, 10],⟨areaIndex (2,4,8),false,(2981/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[383, 25, 31, 40, 425, 414, 43],⟨areaIndex (2,7,9),true,(122761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[63, 4, 419, 41, 443, 57, 37],⟨areaIndex (0,4,7),true,(52199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 5, 420, 42, 443, 25, 61],⟨areaIndex (0,5,7),true,(159297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 408, 29, 11, 441, 396],⟨areaIndex (0,3,8),false,(14483/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 409, 30, 12, 45, 388],⟨areaIndex (1,3,8),false,(9819/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[18, 404, 408, 410, 419, 62, 48],⟨areaIndex (2,8,9),true,(14611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[60, 8, 9, 411, 449, 448, 330],⟨areaIndex (0,1,8),true,(55527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[382, 404, 14, 412, 30, 440, 28],⟨areaIndex (0,5,8),true,(10989/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[383, 405, 15, 413, 37, 420, 7],⟨areaIndex (2,7,8),true,(1678/15625)⟩⟩, .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [52, 21] ⟨areaIndex (2,4,9),true,(201043/1000000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(201043/1000000)⟩, ⟨areaIndex (2,7,8),true,(1678/15625)⟩, ⟨areaIndex (0,5,8),true,(10989/62500)⟩,
   ⟨areaIndex (0,1,8),true,(55527/500000)⟩, ⟨areaIndex (2,8,9),true,(14611/100000)⟩, ⟨areaIndex (1,3,8),false,(9819/15625)⟩,
   ⟨areaIndex (0,3,8),false,(14483/25000)⟩, ⟨areaIndex (0,5,7),true,(159297/1000000)⟩, ⟨areaIndex (0,4,7),true,(52199/250000)⟩,
   ⟨areaIndex (2,7,9),true,(122761/1000000)⟩, ⟨areaIndex (2,4,8),false,(2981/10000)⟩, ⟨areaIndex (7,8,9),true,(34971/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[34, 12],⟨areaIndex (0,3,4),true,(714171/1000000)⟩⟩, .regular ⟨.polynomial 32,[429, 13],⟨areaIndex (1,3,4),true,(350321/500000)⟩⟩,
   .regular ⟨.polynomial 33,[405, 447, 10],⟨areaIndex (3,4,7),false,(109409/200000)⟩⟩, .regular ⟨.polynomial 34,[448, 10, 38],⟨areaIndex (0,3,5),true,(422619/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[449, 38, 17],⟨areaIndex (0,3,8),true,(32921/100000)⟩⟩, .regular ⟨.polynomial 59,[13, 47, 43],⟨areaIndex (0,4,9),true,(26677/50000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 49, 428],⟨areaIndex (1,2,4),true,(402903/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 435, 8],⟨areaIndex (1,2,8),true,(343483/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[58, 436, 21],⟨areaIndex (1,3,8),true,(3593/10000)⟩⟩, .regular ⟨.polynomial 38,[52, 29, 47],⟨areaIndex (1,4,9),true,(103631/200000)⟩⟩,
   .regular ⟨.polynomial 39,[438, 30, 21],⟨areaIndex (1,8,9),true,(97737/250000)⟩⟩, .regular ⟨.polynomial 40,[29, 47, 426],⟨areaIndex (2,3,4),true,(355587/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(355587/1000000)⟩, ⟨areaIndex (1,8,9),true,(97737/250000)⟩, ⟨areaIndex (1,4,9),true,(103631/200000)⟩,
   ⟨areaIndex (1,3,8),true,(3593/10000)⟩, ⟨areaIndex (1,2,8),true,(343483/1000000)⟩, ⟨areaIndex (1,2,4),true,(402903/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(26677/50000)⟩, ⟨areaIndex (0,3,8),true,(32921/100000)⟩, ⟨areaIndex (0,3,5),true,(422619/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(109409/200000)⟩, ⟨areaIndex (1,3,4),true,(350321/500000)⟩, ⟨areaIndex (0,3,4),true,(714171/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 41,[434, 432, 27],⟨areaIndex (2,4,5),true,(78289/250000)⟩⟩, .regular ⟨.polynomial 42,[433, 22, 419],⟨areaIndex (2,5,9),true,(308761/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[429, 31, 421],⟨areaIndex (3,4,9),true,(34453/100000)⟩⟩, .regular ⟨.polynomial 3,[8, 62, 450, 13, 406],⟨areaIndex (1,2,3),true,(74439/500000)⟩⟩,
   .regular ⟨.polynomial 4,[469, 30, 461, 14, 419],⟨areaIndex (1,3,7),true,(68359/500000)⟩⟩, .regular ⟨.polynomial 5,[465, 432, 12, 5, 420],⟨areaIndex (2,3,8),true,(2612/15625)⟩⟩,
   .regular ⟨.polynomial 6,[466, 3, 17, 442, 39],⟨areaIndex (0,3,9),true,(46123/200000)⟩⟩, .regular ⟨.polynomial 8,[3, 4, 17, 443, 40],⟨areaIndex (1,3,9),true,(21189/125000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 427, 14, 435, 405],⟨areaIndex (0,4,8),true,(209/1250)⟩⟩, .regular ⟨.polynomial 11,[19, 428, 11, 436, 406],⟨areaIndex (1,4,8),true,(6533/40000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 429, 11, 437, 41],⟨areaIndex (3,8,9),true,(79573/500000)⟩⟩, .regular ⟨.polynomial 15,[35, 476, 451, 22, 1, 468, 29],⟨areaIndex (1,4,7),true,(83583/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(83583/500000)⟩, ⟨areaIndex (3,8,9),true,(79573/500000)⟩, ⟨areaIndex (1,4,8),true,(6533/40000)⟩,
   ⟨areaIndex (0,4,8),true,(209/1250)⟩, ⟨areaIndex (1,3,9),true,(21189/125000)⟩, ⟨areaIndex (0,3,9),true,(46123/200000)⟩,
   ⟨areaIndex (2,3,8),true,(2612/15625)⟩, ⟨areaIndex (1,3,7),true,(68359/500000)⟩, ⟨areaIndex (1,2,3),true,(74439/500000)⟩,
   ⟨areaIndex (3,4,9),true,(34453/100000)⟩, ⟨areaIndex (2,5,9),true,(308761/1000000)⟩, ⟨areaIndex (2,4,5),true,(78289/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[9, 358, 14, 469, 4, 32, 418],⟨areaIndex (0,7,9),true,(66089/500000)⟩⟩, .regular ⟨.polynomial 48,[442, 359, 468, 8, 21, 1, 428],⟨areaIndex (1,5,7),true,(3281/25000)⟩⟩,
   .regular ⟨.polynomial 49,[474, 454, 65, 29, 471, 18, 31],⟨areaIndex (0,2,7),true,(12051/100000)⟩⟩, .regular ⟨.polynomial 50,[26, 36, 12, 0, 8, 449, 426],⟨areaIndex (2,3,7),true,(171153/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[65, 450, 14, 42, 452, 43, 383],⟨areaIndex (4,7,9),true,(193983/1000000)⟩⟩, .regular ⟨.polynomial 56,[55, 436, 15, 444, 453, 438, 39],⟨areaIndex (3,5,9),true,(65181/250000)⟩⟩,
   .regular ⟨.polynomial 56,[56, 437, 16, 445, 454, 439, 55],⟨areaIndex (2,4,8),true,(3847/40000)⟩⟩, .regular ⟨.polynomial 17,[30, 437, 16, 38, 12, 46, 430],⟨areaIndex (3,5,7),true,(171137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[485, 44, 31, 460, 484, 45, 426],⟨areaIndex (0,7,8),true,(10663/100000)⟩⟩, .regular ⟨.polynomial 21,[478, 40, 1],⟨areaIndex (0,3,5),true,(211717/500000)⟩⟩,
   .regular ⟨.polynomial 22,[479, 1, 47],⟨areaIndex (0,3,8),true,(329311/1000000)⟩⟩, .regular ⟨.polynomial 52,[42, 10, 441],⟨areaIndex (0,5,9),true,(15379/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(15379/40000)⟩, ⟨areaIndex (0,3,8),true,(329311/1000000)⟩, ⟨areaIndex (0,3,5),true,(211717/500000)⟩,
   ⟨areaIndex (0,7,8),true,(10663/100000)⟩, ⟨areaIndex (3,5,7),true,(171137/1000000)⟩, ⟨areaIndex (2,4,8),true,(3847/40000)⟩,
   ⟨areaIndex (3,5,9),true,(65181/250000)⟩, ⟨areaIndex (4,7,9),true,(193983/1000000)⟩, ⟨areaIndex (2,3,7),true,(171153/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12051/100000)⟩, ⟨areaIndex (1,5,7),true,(3281/25000)⟩, ⟨areaIndex (0,7,9),true,(66089/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 57,[52, 12, 458],⟨areaIndex (1,2,4),true,(403257/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 465, 50],⟨areaIndex (1,3,8),true,(359399/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 58, 9],⟨areaIndex (1,4,9),true,(519213/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 8, 454],⟨areaIndex (2,3,4),true,(356343/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 460, 8],⟨areaIndex (2,3,5),true,(43529/100000)⟩⟩, .regular ⟨.polynomial 54,[396, 428, 27],⟨areaIndex (3,5,9),false,(80807/100000)⟩⟩,
   .regular ⟨.polynomial 27,[457, 19, 449],⟨areaIndex (3,4,9),true,(172573/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(56471/100000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(643657/1000000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(171711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[449, 60, 54, 491, 495, 26, 7],⟨areaIndex (1,7,9),true,(39629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[450, 462, 26, 12, 499, 441],⟨areaIndex (1,4,8),false,(87559/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(87559/200000)⟩, ⟨areaIndex (1,7,9),true,(39629/250000)⟩, ⟨areaIndex (2,3,4),false,(171711/250000)⟩,
   ⟨areaIndex (2,4,5),false,(643657/1000000)⟩, ⟨areaIndex (3,4,5),false,(56471/100000)⟩, ⟨areaIndex (3,4,9),true,(172573/500000)⟩,
   ⟨areaIndex (3,5,9),false,(80807/100000)⟩, ⟨areaIndex (2,3,5),true,(43529/100000)⟩, ⟨areaIndex (2,3,4),true,(356343/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(519213/1000000)⟩, ⟨areaIndex (1,3,8),true,(359399/1000000)⟩, ⟨areaIndex (1,2,4),true,(403257/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[451, 463, 27, 13, 496, 8],⟨areaIndex (2,3,8),true,(10469/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[452, 464, 28, 14, 30, 6],⟨areaIndex (3,8,9),true,(159167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[56, 63, 17, 495, 504, 34, 42],⟨areaIndex (1,2,7),true,(28699/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[57, 64, 18, 496, 494, 468, 460],⟨areaIndex (4,5,7),true,(25447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[450, 458, 27, 59, 51, 469, 9],⟨areaIndex (3,4,7),true,(168477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[451, 459, 28, 60, 18, 466, 3],⟨areaIndex (3,7,8),true,(25989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[452, 460, 29, 61, 33, 463, 461],⟨areaIndex (4,7,8),true,(2521/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[451, 477, 31, 4, 44, 59, 462],⟨areaIndex (7,8,9),true,(28031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[450, 471, 34, 18, 19, 10],⟨areaIndex (2,4,8),false,(148729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[450, 25, 31, 40, 492, 481, 43],⟨areaIndex (2,7,9),true,(122791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[63, 4, 486, 41, 510, 57, 37],⟨areaIndex (0,4,7),true,(1673/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 5, 487, 42, 510, 25, 61],⟨areaIndex (0,5,7),true,(1999/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1999/12500)⟩, ⟨areaIndex (0,4,7),true,(1673/8000)⟩, ⟨areaIndex (2,7,9),true,(122791/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(148729/500000)⟩, ⟨areaIndex (7,8,9),true,(28031/200000)⟩, ⟨areaIndex (4,7,8),true,(2521/25000)⟩,
   ⟨areaIndex (3,7,8),true,(25989/200000)⟩, ⟨areaIndex (3,4,7),true,(168477/500000)⟩, ⟨areaIndex (4,5,7),true,(25447/200000)⟩,
   ⟨areaIndex (1,2,7),true,(28699/200000)⟩, ⟨areaIndex (3,8,9),true,(159167/1000000)⟩, ⟨areaIndex (2,3,8),true,(10469/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 475, 29, 11, 508, 463],⟨areaIndex (0,3,8),false,(578887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 476, 30, 12, 45, 455],⟨areaIndex (1,3,8),false,(78479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[18, 471, 475, 477, 486, 62, 48],⟨areaIndex (2,8,9),true,(73163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[60, 8, 9, 478, 516, 515, 397],⟨areaIndex (0,1,8),true,(3471/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[449, 471, 14, 479, 30, 507, 28],⟨areaIndex (0,5,8),true,(176339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[450, 472, 15, 480, 37, 487, 7],⟨areaIndex (2,7,8),true,(21493/200000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [52, 21] ⟨areaIndex (2,4,9),true,(6291/31250)⟩, .regular ⟨.polynomial 31,[34, 12],⟨areaIndex (0,3,4),true,(8929/12500)⟩⟩,
   .regular ⟨.polynomial 32,[496, 13],⟨areaIndex (1,3,4),true,(70069/100000)⟩⟩, .regular ⟨.polynomial 33,[472, 514, 10],⟨areaIndex (3,4,7),false,(136679/250000)⟩⟩,
   .regular ⟨.polynomial 34,[515, 10, 38],⟨areaIndex (0,3,5),true,(424057/1000000)⟩⟩, .regular ⟨.polynomial 35,[516, 38, 17],⟨areaIndex (0,3,8),true,(13183/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(13183/40000)⟩, ⟨areaIndex (0,3,5),true,(424057/1000000)⟩, ⟨areaIndex (3,4,7),false,(136679/250000)⟩,
   ⟨areaIndex (1,3,4),true,(70069/100000)⟩, ⟨areaIndex (0,3,4),true,(8929/12500)⟩, ⟨areaIndex (2,4,9),true,(6291/31250)⟩,
   ⟨areaIndex (2,7,8),true,(21493/200000)⟩, ⟨areaIndex (0,5,8),true,(176339/1000000)⟩, ⟨areaIndex (0,1,8),true,(3471/31250)⟩,
   ⟨areaIndex (2,8,9),true,(73163/500000)⟩, ⟨areaIndex (1,3,8),false,(78479/125000)⟩, ⟨areaIndex (0,3,8),false,(578887/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 59,[13, 47, 43],⟨areaIndex (0,4,9),true,(267643/500000)⟩⟩, .regular ⟨.polynomial 36,[22, 49, 495],⟨areaIndex (1,2,4),true,(403661/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 502, 8],⟨areaIndex (1,2,8),true,(8599/25000)⟩⟩, .regular ⟨.polynomial 60,[58, 503, 21],⟨areaIndex (1,3,8),true,(359663/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[52, 29, 47],⟨areaIndex (1,4,9),true,(103933/200000)⟩⟩, .regular ⟨.polynomial 39,[505, 30, 21],⟨areaIndex (1,8,9),true,(391671/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 47, 493],⟨areaIndex (2,3,4),true,(356679/1000000)⟩⟩, .regular ⟨.polynomial 41,[501, 499, 27],⟨areaIndex (2,4,5),true,(62647/200000)⟩⟩,
   .regular ⟨.polynomial 42,[500, 22, 486],⟨areaIndex (2,5,9),true,(308791/1000000)⟩⟩, .regular ⟨.polynomial 2,[496, 31, 488],⟨areaIndex (3,4,9),true,(345167/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 62, 517, 13, 473],⟨areaIndex (1,2,3),true,(74689/500000)⟩⟩, .regular ⟨.polynomial 4,[536, 30, 528, 14, 486],⟨areaIndex (1,3,7),true,(34193/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(34193/250000)⟩, ⟨areaIndex (1,2,3),true,(74689/500000)⟩, ⟨areaIndex (3,4,9),true,(345167/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308791/1000000)⟩, ⟨areaIndex (2,4,5),true,(62647/200000)⟩, ⟨areaIndex (2,3,4),true,(356679/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(391671/1000000)⟩, ⟨areaIndex (1,4,9),true,(103933/200000)⟩, ⟨areaIndex (1,3,8),true,(359663/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8599/25000)⟩, ⟨areaIndex (1,2,4),true,(403661/1000000)⟩, ⟨areaIndex (0,4,9),true,(267643/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 5,[532, 499, 12, 5, 487],⟨areaIndex (2,3,8),true,(33549/200000)⟩⟩, .regular ⟨.polynomial 6,[533, 3, 17, 509, 39],⟨areaIndex (0,3,9),true,(23093/100000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 4, 17, 510, 40],⟨areaIndex (1,3,9),true,(169943/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 494, 14, 502, 472],⟨areaIndex (0,4,8),true,(83727/500000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 495, 11, 503, 473],⟨areaIndex (1,4,8),true,(81767/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 496, 11, 504, 41],⟨areaIndex (3,8,9),true,(39901/250000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 543, 518, 22, 1, 535, 29],⟨areaIndex (1,4,7),true,(167361/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 425, 14, 536, 4, 32, 485],⟨areaIndex (0,7,9),true,(132569/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[509, 426, 535, 8, 21, 1, 495],⟨areaIndex (1,5,7),true,(65813/500000)⟩⟩, .regular ⟨.polynomial 49,[541, 521, 65, 29, 538, 18, 31],⟨areaIndex (0,2,7),true,(120789/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 36, 12, 0, 8, 516, 493],⟨areaIndex (2,3,7),true,(42857/250000)⟩⟩, .regular ⟨.polynomial 51,[65, 517, 14, 42, 519, 43, 450],⟨areaIndex (4,7,9),true,(194353/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(194353/1000000)⟩, ⟨areaIndex (2,3,7),true,(42857/250000)⟩, ⟨areaIndex (0,2,7),true,(120789/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65813/500000)⟩, ⟨areaIndex (0,7,9),true,(132569/1000000)⟩, ⟨areaIndex (1,4,7),true,(167361/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(39901/250000)⟩, ⟨areaIndex (1,4,8),true,(81767/500000)⟩, ⟨areaIndex (0,4,8),true,(83727/500000)⟩,
   ⟨areaIndex (1,3,9),true,(169943/1000000)⟩, ⟨areaIndex (0,3,9),true,(23093/100000)⟩, ⟨areaIndex (2,3,8),true,(33549/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 56,[55, 503, 15, 511, 520, 505, 39],⟨areaIndex (3,5,9),true,(16357/62500)⟩⟩, .regular ⟨.polynomial 56,[56, 504, 16, 512, 521, 506, 55],⟨areaIndex (2,4,8),true,(48169/500000)⟩⟩,
   .regular ⟨.polynomial 17,[30, 504, 16, 38, 12, 46, 497],⟨areaIndex (3,5,7),true,(171579/1000000)⟩⟩, .regular ⟨.polynomial 18,[552, 44, 31, 527, 551, 45, 493],⟨areaIndex (0,7,8),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 21,[545, 40, 1],⟨areaIndex (0,3,5),true,(424499/1000000)⟩⟩, .regular ⟨.polynomial 22,[546, 1, 47],⟨areaIndex (0,3,8),true,(32963/100000)⟩⟩,
   .regular ⟨.polynomial 52,[42, 10, 508],⟨areaIndex (0,5,9),true,(385489/1000000)⟩⟩, .regular ⟨.polynomial 57,[52, 12, 525],⟨areaIndex (1,2,4),true,(25241/62500)⟩⟩,
   .regular ⟨.polynomial 25,[20, 532, 50],⟨areaIndex (1,3,8),true,(359717/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 58, 9],⟨areaIndex (1,4,9),true,(52023/100000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 8, 521],⟨areaIndex (2,3,4),true,(357083/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 527, 8],⟨areaIndex (2,3,5),true,(436007/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(436007/1000000)⟩, ⟨areaIndex (2,3,4),true,(357083/1000000)⟩, ⟨areaIndex (1,4,9),true,(52023/100000)⟩,
   ⟨areaIndex (1,3,8),true,(359717/1000000)⟩, ⟨areaIndex (1,2,4),true,(25241/62500)⟩, ⟨areaIndex (0,5,9),true,(385489/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32963/100000)⟩, ⟨areaIndex (0,3,5),true,(424499/1000000)⟩, ⟨areaIndex (0,7,8),true,(21337/200000)⟩,
   ⟨areaIndex (3,5,7),true,(171579/1000000)⟩, ⟨areaIndex (2,4,8),true,(48169/500000)⟩, ⟨areaIndex (3,5,9),true,(16357/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 54,[463, 495, 27],⟨areaIndex (3,5,9),false,(20201/25000)⟩⟩, .regular ⟨.polynomial 27,[524, 19, 516],⟨areaIndex (3,4,9),true,(86401/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(563993/1000000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(137353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[515, 59, 53, 557, 561, 25, 6],⟨areaIndex (1,7,9),true,(158763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[516, 528, 25, 11, 565, 507],⟨areaIndex (1,4,8),false,(437459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[517, 529, 26, 12, 562, 7],⟨areaIndex (2,3,8),true,(6717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[54, 61, 15, 560, 569, 32, 40],⟨areaIndex (1,2,7),true,(143707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[55, 62, 16, 561, 559, 533, 525],⟨areaIndex (4,5,7),true,(63639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[515, 523, 25, 57, 49, 534, 7],⟨areaIndex (3,4,7),true,(3371/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[516, 524, 26, 58, 16, 531, 28],⟨areaIndex (3,7,8),true,(26021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[517, 525, 27, 59, 31, 528, 526],⟨areaIndex (4,7,8),true,(100867/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100867/1000000)⟩, ⟨areaIndex (3,7,8),true,(26021/200000)⟩, ⟨areaIndex (3,4,7),true,(3371/10000)⟩,
   ⟨areaIndex (4,5,7),true,(63639/500000)⟩, ⟨areaIndex (1,2,7),true,(143707/1000000)⟩, ⟨areaIndex (2,3,8),true,(6717/40000)⟩,
   ⟨areaIndex (1,4,8),false,(437459/1000000)⟩, ⟨areaIndex (1,7,9),true,(158763/1000000)⟩, ⟨areaIndex (2,3,4),false,(137353/200000)⟩,
   ⟨areaIndex (3,4,5),false,(563993/1000000)⟩, ⟨areaIndex (3,4,9),true,(86401/250000)⟩, ⟨areaIndex (3,5,9),false,(20201/25000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[516, 542, 29, 4, 42, 57, 527],⟨areaIndex (7,8,9),true,(70151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[515, 536, 32, 16, 17, 9],⟨areaIndex (2,4,8),false,(37139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[515, 23, 29, 38, 557, 546, 41],⟨areaIndex (2,7,9),true,(122807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[61, 4, 551, 39, 575, 55, 35],⟨areaIndex (0,4,7),true,(209303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[62, 5, 552, 40, 575, 23, 59],⟨areaIndex (0,5,7),true,(160259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[13, 540, 27, 10, 573, 528],⟨areaIndex (0,3,8),false,(115731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 541, 28, 11, 43, 520],⟨areaIndex (1,3,8),false,(627521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[16, 536, 540, 542, 551, 60, 46],⟨areaIndex (2,8,9),true,(146443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[58, 8, 9, 543, 581, 580, 462],⟨areaIndex (0,1,8),true,(111083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[514, 536, 39, 544, 28, 572, 26],⟨areaIndex (0,5,8),true,(176617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[515, 537, 40, 545, 35, 552, 7],⟨areaIndex (2,7,8),true,(6719/62500)⟩⟩, .regular ⟨.polynomial 31,[31, 11],⟨areaIndex (0,3,4),true,(357201/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(357201/500000)⟩, ⟨areaIndex (2,7,8),true,(6719/62500)⟩, ⟨areaIndex (0,5,8),true,(176617/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(111083/1000000)⟩, ⟨areaIndex (2,8,9),true,(146443/1000000)⟩, ⟨areaIndex (1,3,8),false,(627521/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(115731/200000)⟩, ⟨areaIndex (0,5,7),true,(160259/1000000)⟩, ⟨areaIndex (0,4,7),true,(209303/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(122807/1000000)⟩, ⟨areaIndex (2,4,8),false,(37139/125000)⟩, ⟨areaIndex (7,8,9),true,(70151/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 32,[560, 12],⟨areaIndex (1,3,4),true,(700717/1000000)⟩⟩, .regular ⟨.polynomial 62,[39, 9, 555],⟨areaIndex (0,2,4),true,(105773/250000)⟩⟩,
   .regular ⟨.polynomial 33,[537, 579, 10],⟨areaIndex (3,4,7),false,(273269/500000)⟩⟩, .regular ⟨.polynomial 34,[580, 10, 36],⟨areaIndex (0,3,5),true,(212419/500000)⟩⟩,
   .regular ⟨.polynomial 35,[581, 36, 17],⟨areaIndex (0,3,8),true,(32979/100000)⟩⟩, .regular ⟨.polynomial 59,[13, 45, 41],⟨areaIndex (0,4,9),true,(21449/40000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 47, 560],⟨areaIndex (1,2,4),true,(101017/250000)⟩⟩, .regular ⟨.polynomial 37,[23, 567, 8],⟨areaIndex (1,2,8),true,(344211/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[56, 568, 21],⟨areaIndex (1,3,8),true,(359877/1000000)⟩⟩, .regular ⟨.polynomial 38,[50, 28, 45],⟨areaIndex (1,4,9),true,(520477/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[570, 29, 21],⟨areaIndex (1,8,9),true,(78413/200000)⟩⟩, .regular ⟨.polynomial 40,[28, 45, 558],⟨areaIndex (2,3,4),true,(357263/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(357263/1000000)⟩, ⟨areaIndex (1,8,9),true,(78413/200000)⟩, ⟨areaIndex (1,4,9),true,(520477/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(359877/1000000)⟩, ⟨areaIndex (1,2,8),true,(344211/1000000)⟩, ⟨areaIndex (1,2,4),true,(101017/250000)⟩,
   ⟨areaIndex (0,4,9),true,(21449/40000)⟩, ⟨areaIndex (0,3,8),true,(32979/100000)⟩, ⟨areaIndex (0,3,5),true,(212419/500000)⟩,
   ⟨areaIndex (3,4,7),false,(273269/500000)⟩, ⟨areaIndex (0,2,4),true,(105773/250000)⟩, ⟨areaIndex (1,3,4),true,(700717/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 41,[566, 564, 27],⟨areaIndex (2,4,5),true,(156639/500000)⟩⟩, .regular ⟨.polynomial 42,[565, 22, 551],⟨areaIndex (2,5,9),true,(308807/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 59, 581, 13, 537],⟨areaIndex (1,2,3),true,(37413/250000)⟩⟩, .regular ⟨.polynomial 4,[600, 29, 592, 14, 550],⟨areaIndex (1,3,7),true,(136801/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[596, 563, 11, 4, 551],⟨areaIndex (2,3,8),true,(84031/500000)⟩⟩, .regular ⟨.polynomial 6,[597, 39, 17, 573, 37],⟨areaIndex (0,3,9),true,(231137/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 40, 17, 574, 38],⟨areaIndex (1,3,9),true,(170199/1000000)⟩⟩, .regular ⟨.polynomial 63,[550, 39, 17, 41, 19],⟨areaIndex (2,4,9),false,(641411/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 559, 14, 567, 537],⟨areaIndex (0,4,8),true,(167591/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 560, 11, 568, 538],⟨areaIndex (1,4,8),true,(163647/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 561, 11, 569, 40],⟨areaIndex (3,8,9),true,(9991/62500)⟩⟩, .regular ⟨.polynomial 15,[35, 608, 583, 23, 1, 600, 29],⟨areaIndex (1,4,7),true,(83733/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(83733/500000)⟩, ⟨areaIndex (3,8,9),true,(9991/62500)⟩, ⟨areaIndex (1,4,8),true,(163647/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(167591/1000000)⟩, ⟨areaIndex (2,4,9),false,(641411/1000000)⟩, ⟨areaIndex (1,3,9),true,(170199/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(231137/1000000)⟩, ⟨areaIndex (2,3,8),true,(84031/500000)⟩, ⟨areaIndex (1,3,7),true,(136801/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(37413/250000)⟩, ⟨areaIndex (2,5,9),true,(308807/1000000)⟩, ⟨areaIndex (2,4,5),true,(156639/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 47,[46, 490, 14, 601, 5, 32, 550],⟨areaIndex (0,7,9),true,(132797/1000000)⟩⟩, .regular ⟨.polynomial 48,[574, 491, 600, 9, 21, 1, 560],⟨areaIndex (1,5,7),true,(32959/250000)⟩⟩,
   .regular ⟨.polynomial 49,[606, 586, 63, 29, 603, 18, 31],⟨areaIndex (0,2,7),true,(60469/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 36, 49, 0, 9, 581, 558],⟨areaIndex (2,3,7),true,(171593/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[63, 582, 14, 42, 584, 43, 515],⟨areaIndex (4,7,9),true,(48639/250000)⟩⟩, .regular ⟨.polynomial 56,[53, 568, 15, 576, 585, 570, 39],⟨areaIndex (3,5,9),true,(131123/500000)⟩⟩,
   .regular ⟨.polynomial 56,[54, 569, 16, 577, 586, 571, 53],⟨areaIndex (2,4,8),true,(48213/500000)⟩⟩, .regular ⟨.polynomial 17,[31, 569, 53, 38, 13, 46, 562],⟨areaIndex (3,5,7),true,(171841/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[617, 44, 32, 592, 616, 45, 558],⟨areaIndex (0,7,8),true,(106717/1000000)⟩⟩, .regular ⟨.polynomial 21,[610, 40, 1],⟨areaIndex (0,3,5),true,(4251/10000)⟩⟩,
   .regular ⟨.polynomial 22,[611, 1, 47],⟨areaIndex (0,3,8),true,(164911/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 54, 6],⟨areaIndex (1,4,9),true,(104157/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(104157/200000)⟩, ⟨areaIndex (0,3,8),true,(164911/500000)⟩, ⟨areaIndex (0,3,5),true,(4251/10000)⟩,
   ⟨areaIndex (0,7,8),true,(106717/1000000)⟩, ⟨areaIndex (3,5,7),true,(171841/1000000)⟩, ⟨areaIndex (2,4,8),true,(48213/500000)⟩,
   ⟨areaIndex (3,5,9),true,(131123/500000)⟩, ⟨areaIndex (4,7,9),true,(48639/250000)⟩, ⟨areaIndex (2,3,7),true,(171593/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(60469/500000)⟩, ⟨areaIndex (1,5,7),true,(32959/250000)⟩, ⟨areaIndex (0,7,9),true,(132797/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 26,[19, 5, 583],⟨areaIndex (2,3,4),true,(22343/62500)⟩⟩, .regular ⟨.polynomial 58,[9, 589, 5],⟨areaIndex (2,3,5),true,(218217/500000)⟩⟩,
   .regular ⟨.polynomial 54,[525, 557, 24],⟨areaIndex (3,5,9),false,(101003/125000)⟩⟩, .regular ⟨.polynomial 27,[586, 16, 578],⟨areaIndex (3,4,9),true,(5404/15625)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(40157/62500)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (2,3,4),false,(343361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[577, 56, 50, 619, 623, 23, 6],⟨areaIndex (1,7,9),true,(19863/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[578, 590, 22, 8, 627, 569],⟨areaIndex (1,4,8),false,(437257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[579, 591, 23, 9, 624, 7],⟨areaIndex (2,3,8),true,(168163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[51, 58, 12, 622, 631, 30, 37],⟨areaIndex (1,2,7),true,(143821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[52, 59, 13, 623, 621, 595, 587],⟨areaIndex (4,5,7),true,(63651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[577, 585, 22, 54, 47, 596, 7],⟨areaIndex (3,4,7),true,(16859/50000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16859/50000)⟩, ⟨areaIndex (4,5,7),true,(63651/500000)⟩, ⟨areaIndex (1,2,7),true,(143821/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(168163/1000000)⟩, ⟨areaIndex (1,4,8),false,(437257/1000000)⟩, ⟨areaIndex (1,7,9),true,(19863/125000)⟩,
   ⟨areaIndex (2,3,4),false,(343361/500000)⟩, ⟨areaIndex (2,4,5),false,(40157/62500)⟩, ⟨areaIndex (3,4,9),true,(5404/15625)⟩,
   ⟨areaIndex (3,5,9),false,(101003/125000)⟩, ⟨areaIndex (2,3,5),true,(218217/500000)⟩, ⟨areaIndex (2,3,4),true,(22343/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[578, 586, 23, 55, 13, 593, 25],⟨areaIndex (3,7,8),true,(130197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[579, 587, 24, 56, 28, 590, 588],⟨areaIndex (4,7,8),true,(100881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[578, 604, 26, 4, 39, 54, 589],⟨areaIndex (7,8,9),true,(70191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[576, 19, 25, 35, 618, 607, 37],⟨areaIndex (2,7,9),true,(24563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[57, 3, 612, 36, 636, 52, 31],⟨areaIndex (0,4,7),true,(1047/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 4, 613, 37, 636, 19, 55],⟨areaIndex (0,5,7),true,(80223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 601, 23, 9, 634, 589],⟨areaIndex (0,3,8),false,(578529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 602, 24, 10, 584, 583],⟨areaIndex (1,2,8),false,(65931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 603, 25, 11, 41, 582],⟨areaIndex (1,3,8),false,(627353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 604, 26, 12, 624, 581, 580],⟨areaIndex (1,8,9),false,(733869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,9, true⟩,[16, 605, 27, 13, 577, 38],⟨areaIndex (2,8,9),false,(104013/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[56, 9, 10, 606, 644, 643, 525],⟨areaIndex (0,1,8),true,(6943/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(6943/62500)⟩, ⟨areaIndex (2,8,9),false,(104013/200000)⟩, ⟨areaIndex (1,8,9),false,(733869/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(627353/1000000)⟩, ⟨areaIndex (1,2,8),false,(65931/100000)⟩, ⟨areaIndex (0,3,8),false,(578529/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(80223/500000)⟩, ⟨areaIndex (0,4,7),true,(1047/5000)⟩, ⟨areaIndex (2,7,9),true,(24563/200000)⟩,
   ⟨areaIndex (7,8,9),true,(70191/500000)⟩, ⟨areaIndex (4,7,8),true,(100881/1000000)⟩, ⟨areaIndex (3,7,8),true,(130197/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[577, 599, 37, 607, 22, 47, 46],⟨areaIndex (2,5,8),true,(326939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[578, 600, 38, 608, 33, 615, 9],⟨areaIndex (2,7,8),true,(107527/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [48, 21] ⟨areaIndex (2,4,9),true,(201533/1000000)⟩, .regular ⟨.polynomial 31,[30, 13],⟨areaIndex (0,3,4),true,(44653/62500)⟩⟩,
   .regular ⟨.polynomial 32,[624, 14],⟨areaIndex (1,3,4),true,(700731/1000000)⟩⟩, .regular ⟨.polynomial 62,[38, 12, 619],⟨areaIndex (0,2,4),true,(211669/500000)⟩⟩,
   .regular ⟨.polynomial 33,[601, 643, 18],⟨areaIndex (0,4,7),false,(418661/1000000)⟩⟩, .regular ⟨.polynomial 33,[602, 644, 14],⟨areaIndex (3,4,7),false,(546441/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[645, 14, 36],⟨areaIndex (0,3,5),true,(425287/1000000)⟩⟩, .regular ⟨.polynomial 35,[646, 36, 20],⟨areaIndex (0,3,8),true,(164957/500000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 45, 41],⟨areaIndex (0,4,9),true,(536753/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 47, 625],⟨areaIndex (1,2,4),true,(404287/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(404287/1000000)⟩, ⟨areaIndex (0,4,9),true,(536753/1000000)⟩, ⟨areaIndex (0,3,8),true,(164957/500000)⟩,
   ⟨areaIndex (0,3,5),true,(425287/1000000)⟩, ⟨areaIndex (3,4,7),false,(546441/1000000)⟩, ⟨areaIndex (0,4,7),false,(418661/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(211669/500000)⟩, ⟨areaIndex (1,3,4),true,(700731/1000000)⟩, ⟨areaIndex (0,3,4),true,(44653/62500)⟩,
   ⟨areaIndex (2,4,9),true,(201533/1000000)⟩, ⟨areaIndex (2,7,8),true,(107527/1000000)⟩, ⟨areaIndex (2,5,8),true,(326939/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 37,[26, 632, 10],⟨areaIndex (1,2,8),true,(86087/250000)⟩⟩, .regular ⟨.polynomial 60,[57, 633, 24],⟨areaIndex (1,3,8),true,(179999/500000)⟩⟩,
   .regular ⟨.polynomial 38,[50, 31, 45],⟨areaIndex (1,4,9),true,(260463/500000)⟩⟩, .regular ⟨.polynomial 39,[635, 32, 24],⟨areaIndex (1,8,9),true,(196143/500000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 45, 623],⟨areaIndex (2,3,4),true,(357589/1000000)⟩⟩, .regular ⟨.polynomial 41,[631, 629, 30],⟨areaIndex (2,4,5),true,(156651/500000)⟩⟩,
   .regular ⟨.polynomial 42,[630, 26, 616],⟨areaIndex (2,5,9),true,(61763/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 60, 646, 14, 602],⟨areaIndex (1,2,3),true,(149811/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[665, 32, 657, 15, 615],⟨areaIndex (1,3,7),true,(136817/1000000)⟩⟩, .regular ⟨.polynomial 5,[661, 628, 11, 4, 616],⟨areaIndex (2,3,8),true,(168241/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[662, 42, 18, 638, 40],⟨areaIndex (0,3,9),true,(28907/125000)⟩⟩, .regular ⟨.polynomial 8,[3, 43, 18, 639, 41],⟨areaIndex (1,3,9),true,(85173/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(85173/500000)⟩, ⟨areaIndex (0,3,9),true,(28907/125000)⟩, ⟨areaIndex (2,3,8),true,(168241/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(136817/1000000)⟩, ⟨areaIndex (1,2,3),true,(149811/1000000)⟩, ⟨areaIndex (2,5,9),true,(61763/200000)⟩,
   ⟨areaIndex (2,4,5),true,(156651/500000)⟩, ⟨areaIndex (2,3,4),true,(357589/1000000)⟩, ⟨areaIndex (1,8,9),true,(196143/500000)⟩,
   ⟨areaIndex (1,4,9),true,(260463/500000)⟩, ⟨areaIndex (1,3,8),true,(179999/500000)⟩, ⟨areaIndex (1,2,8),true,(86087/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 45,[668, 633, 659, 19, 619],⟨areaIndex (1,4,5),true,(111513/1000000)⟩⟩, .regular ⟨.polynomial 63,[616, 43, 19, 45, 21],⟨areaIndex (2,4,9),false,(80131/125000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 625, 15, 633, 603],⟨areaIndex (0,4,8),true,(41917/250000)⟩⟩, .regular ⟨.polynomial 11,[22, 626, 12, 634, 604],⟨areaIndex (1,4,8),true,(163709/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 48, 25, 637, 46],⟨areaIndex (4,5,9),true,(239667/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 628, 13, 636, 45],⟨areaIndex (3,8,9),true,(80001/500000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 675, 650, 26, 2, 667, 35],⟨areaIndex (1,4,7),true,(41881/250000)⟩⟩, .regular ⟨.polynomial 65,[578, 622, 61, 25, 647, 666, 27],⟨areaIndex (2,5,9),false,(90089/125000)⟩⟩,
   .regular ⟨.polynomial 47,[52, 558, 17, 669, 8, 39, 618],⟨areaIndex (0,7,9),true,(33231/250000)⟩⟩, .regular ⟨.polynomial 48,[642, 559, 668, 12, 24, 2, 628],⟨areaIndex (1,5,7),true,(26391/200000)⟩⟩,
   .regular ⟨.polynomial 49,[674, 654, 66, 34, 671, 21, 37],⟨areaIndex (0,2,7),true,(121021/1000000)⟩⟩, .regular ⟨.polynomial 50,[31, 43, 55, 0, 12, 649, 626],⟨areaIndex (2,3,7),true,(85843/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(85843/500000)⟩, ⟨areaIndex (0,2,7),true,(121021/1000000)⟩, ⟨areaIndex (1,5,7),true,(26391/200000)⟩,
   ⟨areaIndex (0,7,9),true,(33231/250000)⟩, ⟨areaIndex (2,5,9),false,(90089/125000)⟩, ⟨areaIndex (1,4,7),true,(41881/250000)⟩,
   ⟨areaIndex (3,8,9),true,(80001/500000)⟩, ⟨areaIndex (4,5,9),true,(239667/1000000)⟩, ⟨areaIndex (1,4,8),true,(163709/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(41917/250000)⟩, ⟨areaIndex (2,4,9),false,(80131/125000)⟩, ⟨areaIndex (1,4,5),true,(111513/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 51,[66, 650, 17, 48, 652, 49, 583],⟨areaIndex (4,7,9),true,(97333/500000)⟩⟩, .regular ⟨.polynomial 56,[59, 636, 18, 644, 653, 638, 58],⟨areaIndex (2,4,8),true,(48239/500000)⟩⟩,
   .regular ⟨.polynomial 17,[34, 636, 58, 44, 15, 51, 629],⟨areaIndex (3,5,7),true,(171989/1000000)⟩⟩, .regular ⟨.polynomial 66,[59, 38, 36, 644, 655, 640, 57],⟨areaIndex (5,8,9),true,(3196/15625)⟩⟩,
   .regular ⟨.polynomial 18,[685, 50, 36, 660, 684, 51, 626],⟨areaIndex (0,7,8),true,(21347/200000)⟩⟩, .regular ⟨.polynomial 67,[637, 37, 59],⟨areaIndex (0,2,3),false,(818571/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[679, 48, 3],⟨areaIndex (0,3,5),true,(85087/200000)⟩⟩, .regular ⟨.polynomial 22,[680, 2, 54],⟨areaIndex (0,3,8),true,(82483/250000)⟩⟩,
   .regular ⟨.polynomial 68,[51, 11, 7],⟨areaIndex (0,4,9),true,(53699/100000)⟩⟩, .regular ⟨.polynomial 69,[4, 12, 54],⟨areaIndex (0,8,9),true,(380041/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 666, 57],⟨areaIndex (1,3,8),true,(180007/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 64, 10],⟨areaIndex (1,4,9),true,(260547/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(260547/500000)⟩, ⟨areaIndex (1,3,8),true,(180007/500000)⟩, ⟨areaIndex (0,8,9),true,(380041/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(53699/100000)⟩, ⟨areaIndex (0,3,8),true,(82483/250000)⟩, ⟨areaIndex (0,3,5),true,(85087/200000)⟩,
   ⟨areaIndex (0,2,3),false,(818571/1000000)⟩, ⟨areaIndex (0,7,8),true,(21347/200000)⟩, ⟨areaIndex (5,8,9),true,(3196/15625)⟩,
   ⟨areaIndex (3,5,7),true,(171989/1000000)⟩, ⟨areaIndex (2,4,8),true,(48239/500000)⟩, ⟨areaIndex (4,7,9),true,(97333/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 26,[26, 10, 655],⟨areaIndex (2,3,4),true,(357719/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 661, 10],⟨areaIndex (2,3,5),true,(17467/40000)⟩⟩,
   .regular ⟨.polynomial 58,[597, 662, 11],⟨areaIndex (2,3,7),false,(456011/1000000)⟩⟩, .regular ⟨.polynomial 27,[658, 21, 650],⟨areaIndex (3,4,9),true,(173001/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,4,5),false,(22533/40000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(642281/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (2,3,4),false,(343349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[650, 67, 62, 692, 646, 3],⟨areaIndex (4,7,9),false,(481233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[651, 663, 29, 12, 651],⟨areaIndex (0,4,8),false,(425909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[652, 664, 30, 13, 701, 643],⟨areaIndex (1,4,8),false,(437141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[653, 665, 31, 14, 698, 9],⟨areaIndex (2,3,8),true,(168299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[654, 666, 32, 15, 651, 6],⟨areaIndex (4,5,8),false,(339277/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(339277/1000000)⟩, ⟨areaIndex (2,3,8),true,(168299/1000000)⟩, ⟨areaIndex (1,4,8),false,(437141/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(425909/1000000)⟩, ⟨areaIndex (4,7,9),false,(481233/1000000)⟩, ⟨areaIndex (2,3,4),false,(343349/500000)⟩,
   ⟨areaIndex (2,4,5),false,(642281/1000000)⟩, ⟨areaIndex (3,4,5),false,(22533/40000)⟩, ⟨areaIndex (3,4,9),true,(173001/500000)⟩,
   ⟨areaIndex (2,3,7),false,(456011/1000000)⟩, ⟨areaIndex (2,3,5),true,(17467/40000)⟩, ⟨areaIndex (2,3,4),true,(357719/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[65, 71, 19, 697, 706, 40, 47],⟨areaIndex (1,2,7),true,(71943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[651, 659, 28, 67, 57, 670, 9],⟨areaIndex (3,4,7),true,(168613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[652, 660, 29, 68, 18, 667, 32],⟨areaIndex (3,7,8),true,(130249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[653, 661, 30, 69, 36, 664, 662],⟨areaIndex (4,7,8),true,(100889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[68, 62, 684, 3, 651, 65],⟨areaIndex (2,7,9),false,(436283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,2, true⟩,[651, 3, 34, 44, 711, 23, 661],⟨areaIndex (0,2,7),false,(7608/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[651, 27, 32, 45, 693, 682, 47],⟨areaIndex (2,7,9),true,(6141/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[70, 4, 687, 46, 711, 63, 40],⟨areaIndex (0,4,7),true,(209453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,8,9, false⟩,[71, 5, 688, 47, 70, 38],⟨areaIndex (7,8,9),false,(220657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 676, 31, 10, 708, 662, 660],⟨areaIndex (0,8,9),false,(735279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 677, 32, 11, 50, 656],⟨areaIndex (1,3,8),false,(313627/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[18, 672, 676, 678, 618, 17],⟨areaIndex (2,5,8),false,(294487/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(294487/500000)⟩, ⟨areaIndex (1,3,8),false,(313627/500000)⟩, ⟨areaIndex (0,8,9),false,(735279/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(220657/500000)⟩, ⟨areaIndex (0,4,7),true,(209453/1000000)⟩, ⟨areaIndex (2,7,9),true,(6141/50000)⟩,
   ⟨areaIndex (0,2,7),false,(7608/15625)⟩, ⟨areaIndex (2,7,9),false,(436283/1000000)⟩, ⟨areaIndex (4,7,8),true,(100889/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(130249/1000000)⟩, ⟨areaIndex (3,4,7),true,(168613/500000)⟩, ⟨areaIndex (1,2,7),true,(71943/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[64, 8, 9, 679, 717, 716, 598],⟨areaIndex (0,1,8),true,(27773/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[650, 672, 43, 680, 69, 28],⟨areaIndex (0,4,8),true,(167699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[651, 673, 44, 681, 69, 26],⟨areaIndex (1,4,8),true,(163731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[652, 674, 45, 682, 20, 691],⟨areaIndex (2,3,8),false,(490193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[653, 675, 46, 683, 40, 690, 9],⟨areaIndex (2,7,8),true,(5377/50000)⟩⟩, .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [58, 23] ⟨areaIndex (2,4,9),true,(201577/1000000)⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(201577/1000000)⟩, ⟨areaIndex (2,7,8),true,(5377/50000)⟩, ⟨areaIndex (2,3,8),false,(490193/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(163731/1000000)⟩, ⟨areaIndex (0,4,8),true,(167699/1000000)⟩, ⟨areaIndex (0,1,8),true,(27773/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,3),false,(295471007627/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (0,1,8),true,(27773/250000)⟩,
   ⟨areaIndex (0,2,3),true,(66765750713/250000000000)⟩, ⟨areaIndex (0,2,7),true,(121021/1000000)⟩, ⟨areaIndex (0,2,7),false,(7608/15625)⟩,
   ⟨areaIndex (0,3,4),true,(44653/62500)⟩, ⟨areaIndex (0,3,5),true,(85087/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(28907/125000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,4,7),true,(209453/1000000)⟩, ⟨areaIndex (0,4,7),false,(418661/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(167699/1000000)⟩, ⟨areaIndex (0,4,8),false,(425909/1000000)⟩, ⟨areaIndex (0,4,9),true,(53699/100000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(21347/200000)⟩, ⟨areaIndex (0,8,9),true,(380041/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(735279/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(700731/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,7),true,(136817/1000000)⟩, ⟨areaIndex (1,3,8),true,(180007/500000)⟩,
   ⟨areaIndex (1,3,8),false,(313627/500000)⟩, ⟨areaIndex (1,3,9),true,(85173/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(111513/1000000)⟩, ⟨areaIndex (1,4,8),true,(163731/1000000)⟩, ⟨areaIndex (1,4,8),false,(437141/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(260547/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(357719/1000000)⟩, ⟨areaIndex (2,3,4),false,(343349/500000)⟩, ⟨areaIndex (2,3,5),true,(17467/40000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(85843/500000)⟩, ⟨areaIndex (2,3,7),false,(456011/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(168299/1000000)⟩, ⟨areaIndex (2,3,8),false,(490193/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(156651/500000)⟩, ⟨areaIndex (2,4,5),false,(642281/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(201577/1000000)⟩, ⟨areaIndex (2,4,9),false,(80131/125000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(294487/500000)⟩, ⟨areaIndex (2,5,9),true,(61763/200000)⟩, ⟨areaIndex (2,5,9),false,(90089/125000)⟩,
   ⟨areaIndex (2,7,8),true,(5377/50000)⟩, ⟨areaIndex (2,7,9),true,(6141/50000)⟩, ⟨areaIndex (2,7,9),false,(436283/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(168613/500000)⟩, ⟨areaIndex (3,4,7),false,(546441/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(173001/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(130249/1000000)⟩, ⟨areaIndex (3,8,9),false,(127/250)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(339277/1000000)⟩, ⟨areaIndex (4,5,9),true,(239667/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100889/1000000)⟩, ⟨areaIndex (4,7,9),true,(97333/500000)⟩, ⟨areaIndex (4,7,9),false,(481233/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(3196/15625)⟩,
   ⟨areaIndex (7,8,9),false,(220657/500000)⟩]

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
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmpStage0
