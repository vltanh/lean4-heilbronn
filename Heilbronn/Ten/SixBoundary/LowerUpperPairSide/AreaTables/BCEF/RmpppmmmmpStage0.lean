module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(12926/15625)), ((21139/200000),(538391/1000000)), ((448881/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49603/200000),(181481/250000)), ((212863/1000000),(661329/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(580327/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,5),false,(958254067/1000000000)⟩, ⟨areaIndex (2,3,4),false,(431194351/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(191128532453/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(112194677959/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189479336569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958254067/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (431194351/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191128532453/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (112194677959/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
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
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,4,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 0 3 4 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 7 0 1 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 8 0 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 8 2 4 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 0 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,7)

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

def relation56 : Relation := .fan (3,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 7 0 3 4 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 7 2 3 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (3,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,8) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 42, 24],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[11, 45, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[52, 45, 49, 48, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 2,[49, 42, 48, 45, 2],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 27, 50, 38, 9],⟨areaIndex (1,3,9),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 4,[41, 27, 40, 29, 8],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 5,[41, 29, 40, 32, 11],⟨areaIndex (3,5,9),true,(8233/50000)⟩⟩, .regular ⟨.polynomial 6,[73, 33, 64, 53, 22],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 27, 49, 32, 10],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 8,[66, 2, 63, 35, 9],⟨areaIndex (0,3,5),true,(30727/250000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 3, 39, 36, 14],⟨areaIndex (4,5,9),true,(129173/1000000)⟩⟩, .regular ⟨.polynomial 10,[55, 30, 48, 35, 9],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(129173/1000000)⟩, ⟨areaIndex (0,3,5),true,(30727/250000)⟩,
   ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(8233/50000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,9),true,(4303/40000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[46, 1, 41, 35, 13],⟨areaIndex (2,4,9),true,(110371/1000000)⟩⟩, .regular ⟨.polynomial 12,[59, 68, 39, 77, 5, 73, 22],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 42, 37, 63, 9, 46, 21],⟨areaIndex (2,3,7),true,(11237/100000)⟩⟩, .regular ⟨.polynomial 14,[8, 47, 44, 40, 49, 36, 19],⟨areaIndex (4,7,9),true,(53119/500000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 7, 40],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 55, 1],⟨areaIndex (1,4,9),true,(30257/100000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 49, 42],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 18,[43, 7, 38],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 19,[81],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[88],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[68],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(297391/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(297391/500000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,4,9),true,(30257/100000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (4,7,9),true,(53119/500000)⟩,
   ⟨areaIndex (2,3,7),true,(11237/100000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (2,4,9),true,(110371/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[50],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 23 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [50, 28] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 25,[61],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[46, 14, 89, 92, 86, 62, 55],⟨areaIndex (4,5,7),true,(16443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[46, 62, 16, 93, 88, 64, 10],⟨areaIndex (3,7,9),true,(134577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[47, 63, 17, 94, 82, 58, 50],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[10, 56, 88, 91, 46, 45],⟨areaIndex (0,8,9),false,(150923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[11, 57, 89, 92, 95, 67, 20],⟨areaIndex (2,8,9),true,(2381/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[46, 52, 86, 89, 93, 56, 22],⟨areaIndex (3,7,8),true,(93671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 3, 87, 88, 103, 83, 82],⟨areaIndex (1,2,7),true,(57961/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57961/500000)⟩, ⟨areaIndex (3,7,8),true,(93671/1000000)⟩, ⟨areaIndex (2,8,9),true,(2381/25000)⟩,
   ⟨areaIndex (0,8,9),false,(150923/200000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩, ⟨areaIndex (3,7,9),true,(134577/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(16443/125000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[47, 68, 32, 0, 73, 2, 55],⟨areaIndex (7,8,9),true,(14449/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[47, 61, 28, 81, 32, 17],⟨areaIndex (3,8,9),true,(10021/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[47, 12, 78, 83, 85, 72, 67],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[22, 4, 78, 84, 105, 100, 95],⟨areaIndex (0,4,7),true,(24111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[23, 5, 79, 85, 86, 31],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[48, 25, 79, 0, 106, 98, 95],⟨areaIndex (0,5,7),true,(58383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[48, 60, 80, 82, 88, 68, 22],⟨areaIndex (3,4,7),true,(80001/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[49, 61, 81, 83, 87, 65, 5],⟨areaIndex (3,7,8),true,(55901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[50, 62, 82, 84, 35, 64, 63],⟨areaIndex (4,7,8),true,(48319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[16, 69, 76, 39, 107, 59, 58],⟨areaIndex (0,8,9),false,(742619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 70, 77, 40, 93, 54, 53],⟨areaIndex (1,8,9),false,(742401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 21, 77, 32, 115, 114, 112],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (1,8,9),false,(742401/1000000)⟩, ⟨areaIndex (0,8,9),false,(742619/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48319/500000)⟩, ⟨areaIndex (3,7,8),true,(55901/500000)⟩, ⟨areaIndex (3,4,7),true,(80001/250000)⟩,
   ⟨areaIndex (0,5,7),true,(58383/500000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,4,7),true,(24111/200000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(10021/100000)⟩, ⟨areaIndex (7,8,9),true,(14449/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[51, 68, 70, 72, 108, 8, 6],⟨areaIndex (0,7,8),true,(25293/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[52, 69, 71, 73, 83, 36, 78],⟨areaIndex (2,8,9),true,(15673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[52, 69, 12, 74, 40, 107, 104],⟨areaIndex (0,5,8),true,(30483/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[53, 70, 13, 75, 61, 46],⟨areaIndex (1,3,8),false,(320103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[54, 71, 14, 76, 98, 34],⟨areaIndex (1,4,8),true,(66773/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[55, 72, 15, 77, 38, 85, 14],⟨areaIndex (2,7,8),true,(6121/62500)⟩⟩,
   .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [100, 33] ⟨areaIndex (0,3,4),true,(153131/500000)⟩, .support 27 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [101, 57] ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [85, 28] ⟨areaIndex (2,4,9),true,(86453/500000)⟩, .regular ⟨.polynomial 29,[96, 12],⟨areaIndex (1,3,4),true,(87061/125000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 118, 103],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 31,[122, 19, 91],⟨areaIndex (0,2,4),true,(61311/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(61311/200000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (1,3,4),true,(87061/125000)⟩,
   ⟨areaIndex (2,4,9),true,(86453/500000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (0,3,4),true,(153131/500000)⟩,
   ⟨areaIndex (2,7,8),true,(6121/62500)⟩, ⟨areaIndex (1,4,8),true,(66773/500000)⟩, ⟨areaIndex (1,3,8),false,(320103/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30483/250000)⟩, ⟨areaIndex (2,8,9),true,(15673/125000)⟩, ⟨areaIndex (0,7,8),true,(25293/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[120, 112, 29],⟨areaIndex (0,3,9),true,(320577/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 113, 45],⟨areaIndex (0,4,9),true,(319793/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 114, 80],⟨areaIndex (0,5,9),true,(151383/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 115, 26],⟨areaIndex (0,8,9),true,(77441/250000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 96],⟨areaIndex (1,2,4),true,(64639/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 104, 11],⟨areaIndex (1,2,8),true,(153429/500000)⟩⟩,
   .regular ⟨.polynomial 38,[111, 105, 22],⟨areaIndex (1,3,8),true,(148901/500000)⟩⟩, .regular ⟨.polynomial 39,[106, 105, 30],⟨areaIndex (1,8,9),true,(37699/125000)⟩⟩,
   .regular ⟨.polynomial 40,[100, 98, 38],⟨areaIndex (2,4,5),true,(39693/125000)⟩⟩, .regular ⟨.polynomial 41,[99, 30, 87],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 32, 89],⟨areaIndex (3,4,9),true,(28621/100000)⟩⟩, .regular ⟨.polynomial 43,[139, 128, 136, 11, 48],⟨areaIndex (0,2,5),true,(121433/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(121433/1000000)⟩, ⟨areaIndex (3,4,9),true,(28621/100000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(39693/125000)⟩, ⟨areaIndex (1,8,9),true,(37699/125000)⟩, ⟨areaIndex (1,3,8),true,(148901/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153429/500000)⟩, ⟨areaIndex (1,2,4),true,(64639/200000)⟩, ⟨areaIndex (0,8,9),true,(77441/250000)⟩,
   ⟨areaIndex (0,5,9),true,(151383/500000)⟩, ⟨areaIndex (0,4,9),true,(319793/1000000)⟩, ⟨areaIndex (0,3,9),true,(320577/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[13, 129, 137, 17, 49],⟨areaIndex (0,3,5),true,(37033/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 68, 120, 15, 80],⟨areaIndex (1,2,3),true,(22261/200000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 113, 119, 21, 22],⟨areaIndex (1,4,7),true,(4823/40000)⟩⟩, .regular ⟨.polynomial 3,[1, 4, 17, 109, 46],⟨areaIndex (1,3,9),true,(67011/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 0, 100, 86],⟨areaIndex (3,8,9),true,(27311/250000)⟩⟩, .regular ⟨.polynomial 5,[112, 6, 111, 103, 48],⟨areaIndex (3,5,9),true,(20111/100000)⟩⟩,
   .regular ⟨.polynomial 6,[144, 104, 135, 20, 56],⟨areaIndex (1,4,5),true,(65369/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 98, 23, 103, 81],⟨areaIndex (1,4,8),true,(426/3125)⟩⟩,
   .regular ⟨.polynomial 9,[11, 2, 10, 106, 53],⟨areaIndex (4,5,9),true,(40659/200000)⟩⟩, .regular ⟨.polynomial 46,[26, 111, 38, 9, 141, 12, 54],⟨areaIndex (0,4,7),true,(134359/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 43, 11, 46, 6, 114, 89],⟨areaIndex (2,3,7),true,(13707/100000)⟩⟩, .regular ⟨.polynomial 47,[4, 143, 140, 128, 148, 40, 60],⟨areaIndex (3,5,7),true,(82627/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(82627/500000)⟩, ⟨areaIndex (2,3,7),true,(13707/100000)⟩, ⟨areaIndex (0,4,7),true,(134359/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(40659/200000)⟩, ⟨areaIndex (1,4,8),true,(426/3125)⟩, ⟨areaIndex (1,4,5),true,(65369/500000)⟩,
   ⟨areaIndex (3,5,9),true,(20111/100000)⟩, ⟨areaIndex (3,8,9),true,(27311/250000)⟩, ⟨areaIndex (1,3,9),true,(67011/500000)⟩,
   ⟨areaIndex (1,4,7),true,(4823/40000)⟩, ⟨areaIndex (1,2,3),true,(22261/200000)⟩, ⟨areaIndex (0,3,5),true,(37033/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[141, 7, 21, 108, 22, 106, 60],⟨areaIndex (0,3,8),true,(14303/125000)⟩⟩, .regular ⟨.polynomial 49,[16, 8, 15, 109, 28, 107, 61],⟨areaIndex (2,3,8),true,(65857/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 118, 16, 43, 120, 56, 59],⟨areaIndex (4,7,9),true,(174491/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 106, 24, 111, 26, 107, 62],⟨areaIndex (0,4,8),true,(125081/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[123, 107, 18, 112, 122, 108, 63],⟨areaIndex (2,4,8),true,(62303/500000)⟩⟩, .regular ⟨.polynomial 52,[4, 1, 113],⟨areaIndex (0,3,4),true,(66501/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 142, 3],⟨areaIndex (0,4,9),true,(8037/20000)⟩⟩, .regular ⟨.polynomial 54,[55, 16, 123],⟨areaIndex (1,2,4),true,(329497/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 116],⟨areaIndex (2,3,4),true,(8733/25000)⟩⟩, .regular ⟨.polynomial 18,[117, 16, 112],⟨areaIndex (3,4,9),true,(73811/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,1,3),false,(133499/200000)⟩⟩, .regular ⟨.polynomial 19,[36],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,1,3),false,(133499/200000)⟩, ⟨areaIndex (3,4,9),true,(73811/250000)⟩,
   ⟨areaIndex (2,3,4),true,(8733/25000)⟩, ⟨areaIndex (1,2,4),true,(329497/1000000)⟩, ⟨areaIndex (0,4,9),true,(8037/20000)⟩,
   ⟨areaIndex (0,3,4),true,(66501/200000)⟩, ⟨areaIndex (2,4,8),true,(62303/500000)⟩, ⟨areaIndex (0,4,8),true,(125081/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(174491/1000000)⟩, ⟨areaIndex (2,3,8),true,(65857/500000)⟩, ⟨areaIndex (0,3,8),true,(14303/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,4),false,(37939/125000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(338421/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(584893/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [33, 47] ⟨areaIndex (1,2,3),true,(57411/500000)⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(16267/25000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(85307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[119, 19, 162, 165, 159, 33, 128],⟨areaIndex (4,5,7),true,(67769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[119, 135, 21, 166, 42, 137, 9],⟨areaIndex (3,7,9),true,(140233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[120, 136, 22, 167, 40, 54, 123],⟨areaIndex (7,8,9),true,(121961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[59, 0, 157, 56, 173, 39, 152],⟨areaIndex (1,2,7),true,(119781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[117, 138, 31, 0, 38, 56, 125],⟨areaIndex (7,8,9),true,(24607/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[117, 131, 27, 40, 31, 13],⟨areaIndex (3,8,9),true,(28063/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(28063/250000)⟩, ⟨areaIndex (7,8,9),true,(24607/200000)⟩, ⟨areaIndex (1,2,7),true,(119781/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(121961/1000000)⟩, ⟨areaIndex (3,7,9),true,(140233/1000000)⟩, ⟨areaIndex (4,5,7),true,(67769/500000)⟩,
   ⟨areaIndex (2,3,4),false,(85307/125000)⟩, ⟨areaIndex (2,4,5),false,(16267/25000)⟩, ⟨areaIndex (1,2,3),true,(57411/500000)⟩,
   ⟨areaIndex (4,5,9),false,(584893/1000000)⟩, ⟨areaIndex (3,4,9),false,(338421/500000)⟩, ⟨areaIndex (0,1,4),false,(37939/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 24, 148, 153, 155, 142, 38],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 65, 148, 154, 51, 29],⟨areaIndex (1,4,7),true,(60489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[116, 128, 148, 150, 52, 136, 16],⟨areaIndex (3,4,7),true,(321209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[117, 129, 149, 151, 44, 133, 3],⟨areaIndex (3,7,8),true,(28701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[118, 130, 150, 152, 32, 132, 131],⟨areaIndex (4,7,8),true,(19443/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[66, 6, 151, 152, 179, 25, 22],⟨areaIndex (0,4,7),true,(72611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[67, 7, 152, 153, 179, 63, 51],⟨areaIndex (0,5,7),true,(122901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 139, 26, 29, 177, 129, 128],⟨areaIndex (0,8,9),false,(146109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 140, 27, 30, 16, 126],⟨areaIndex (1,3,8),false,(593503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 141, 28, 31, 25, 59],⟨areaIndex (1,4,8),true,(172069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 142, 29, 32, 165, 126, 125],⟨areaIndex (1,8,9),false,(145001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 143, 30, 33, 50, 145],⟨areaIndex (4,5,8),true,(94213/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94213/1000000)⟩, ⟨areaIndex (1,8,9),false,(145001/200000)⟩, ⟨areaIndex (1,4,8),true,(172069/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(593503/1000000)⟩, ⟨areaIndex (0,8,9),false,(146109/200000)⟩, ⟨areaIndex (0,5,7),true,(122901/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(72611/500000)⟩, ⟨areaIndex (4,7,8),true,(19443/200000)⟩, ⟨areaIndex (3,7,8),true,(28701/250000)⟩,
   ⟨areaIndex (3,4,7),true,(321209/1000000)⟩, ⟨areaIndex (1,4,7),true,(60489/500000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 36, 150, 37, 188, 61, 185],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 18, 151, 153, 94, 147],⟨areaIndex (3,5,7),false,(237511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[125, 2, 144, 146, 182, 8, 7],⟨areaIndex (0,7,8),true,(106077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[126, 3, 145, 147, 157, 66, 53],⟨areaIndex (2,8,9),true,(138123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[26, 143, 16, 148, 51, 181, 61],⟨areaIndex (0,5,8),true,(67243/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[27, 144, 17, 149, 160, 56, 55],⟨areaIndex (2,5,8),true,(316383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[28, 145, 18, 150, 43, 158, 17],⟨areaIndex (2,7,8),true,(101681/1000000)⟩⟩, .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [69, 32] ⟨areaIndex (0,3,4),true,(336237/1000000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [58, 27] ⟨areaIndex (2,4,9),true,(48043/250000)⟩, .regular ⟨.polynomial 29,[168, 16],⟨areaIndex (1,3,4),true,(139413/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 190, 175],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 31,[194, 17, 163],⟨areaIndex (0,2,4),true,(165611/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(165611/500000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (1,3,4),true,(139413/200000)⟩,
   ⟨areaIndex (2,4,9),true,(48043/250000)⟩, ⟨areaIndex (0,3,4),true,(336237/1000000)⟩, ⟨areaIndex (2,7,8),true,(101681/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(316383/1000000)⟩, ⟨areaIndex (0,5,8),true,(67243/500000)⟩, ⟨areaIndex (2,8,9),true,(138123/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(106077/1000000)⟩, ⟨areaIndex (3,5,7),false,(237511/500000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[192, 184, 28],⟨areaIndex (0,3,9),true,(326233/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 185, 46],⟨areaIndex (0,4,9),true,(412713/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 186, 152],⟨areaIndex (0,5,9),true,(308901/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 187, 28],⟨areaIndex (0,8,9),true,(5033/15625)⟩⟩,
   .regular ⟨.polynomial 36,[30, 26, 168],⟨areaIndex (1,2,4),true,(333759/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 176, 10],⟨areaIndex (1,2,8),true,(157231/500000)⟩⟩,
   .regular ⟨.polynomial 38,[183, 177, 26],⟨areaIndex (1,3,8),true,(75201/250000)⟩⟩, .regular ⟨.polynomial 40,[171, 169, 36],⟨areaIndex (2,4,5),true,(160769/500000)⟩⟩,
   .regular ⟨.polynomial 41,[170, 31, 158],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 56,[165, 163, 21],⟨areaIndex (3,4,5),true,(280213/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[166, 34, 161],⟨areaIndex (3,4,9),true,(74563/250000)⟩⟩, .regular ⟨.polynomial 43,[211, 200, 208, 11, 46],⟨areaIndex (0,2,5),true,(129987/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(129987/1000000)⟩, ⟨areaIndex (3,4,9),true,(74563/250000)⟩, ⟨areaIndex (3,4,5),true,(280213/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(160769/500000)⟩, ⟨areaIndex (1,3,8),true,(75201/250000)⟩,
   ⟨areaIndex (1,2,8),true,(157231/500000)⟩, ⟨areaIndex (1,2,4),true,(333759/1000000)⟩, ⟨areaIndex (0,8,9),true,(5033/15625)⟩,
   ⟨areaIndex (0,5,9),true,(308901/1000000)⟩, ⟨areaIndex (0,4,9),true,(412713/1000000)⟩, ⟨areaIndex (0,3,9),true,(326233/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[13, 201, 209, 16, 47],⟨areaIndex (0,3,5),true,(12301/62500)⟩⟩, .regular ⟨.polynomial 57,[14, 66, 210, 15, 154],⟨areaIndex (0,1,4),true,(26471/250000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 70, 193, 16, 153],⟨areaIndex (1,2,3),true,(61253/500000)⟩⟩, .regular ⟨.polynomial 2,[17, 186, 192, 29, 30],⟨areaIndex (1,4,7),true,(13619/100000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 5, 18, 182, 46],⟨areaIndex (1,3,9),true,(148529/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 6, 0, 173, 159],⟨areaIndex (3,8,9),true,(28941/250000)⟩⟩,
   .regular ⟨.polynomial 5,[185, 7, 184, 8, 48],⟨areaIndex (3,5,9),true,(219973/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 9, 208, 21, 55],⟨areaIndex (1,4,5),true,(5423/40000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 176, 22, 63, 50],⟨areaIndex (1,4,8),true,(34551/200000)⟩⟩, .regular ⟨.polynomial 59,[13, 177, 64, 11, 51],⟨areaIndex (4,5,8),true,(94979/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 11, 25, 12, 52],⟨areaIndex (4,5,9),true,(8777/40000)⟩⟩, .regular ⟨.polynomial 61,[13, 34, 212, 200, 10, 7, 59],⟨areaIndex (1,5,7),true,(49571/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(49571/500000)⟩, ⟨areaIndex (4,5,9),true,(8777/40000)⟩, ⟨areaIndex (4,5,8),true,(94979/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(34551/200000)⟩, ⟨areaIndex (1,4,5),true,(5423/40000)⟩, ⟨areaIndex (3,5,9),true,(219973/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28941/250000)⟩, ⟨areaIndex (1,3,9),true,(148529/1000000)⟩, ⟨areaIndex (1,4,7),true,(13619/100000)⟩,
   ⟨areaIndex (1,2,3),true,(61253/500000)⟩, ⟨areaIndex (0,1,4),true,(26471/250000)⟩, ⟨areaIndex (0,3,5),true,(12301/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[13, 50, 27, 201, 190, 8, 54],⟨areaIndex (1,7,9),true,(48547/500000)⟩⟩, .regular ⟨.polynomial 13,[27, 48, 14, 51, 8, 189, 164],⟨areaIndex (2,3,7),true,(17847/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 218, 215, 203, 223, 47, 36],⟨areaIndex (0,1,4),true,(26909/250000)⟩⟩, .regular ⟨.polynomial 47,[7, 219, 216, 204, 224, 48, 62],⟨areaIndex (3,5,7),true,(8423/50000)⟩⟩,
   .regular ⟨.polynomial 48,[217, 10, 25, 184, 26, 182, 61],⟨areaIndex (0,3,8),true,(26629/200000)⟩⟩, .regular ⟨.polynomial 49,[21, 11, 20, 185, 32, 183, 62],⟨areaIndex (2,3,8),true,(35399/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 194, 21, 51, 196, 59, 135],⟨areaIndex (4,7,9),true,(35733/200000)⟩⟩, .regular ⟨.polynomial 50,[18, 182, 28, 187, 30, 9, 138],⟨areaIndex (0,4,8),true,(64891/500000)⟩⟩,
   .regular ⟨.polynomial 51,[199, 183, 23, 188, 198, 10, 139],⟨areaIndex (2,4,8),true,(62583/500000)⟩⟩, .regular ⟨.polynomial 52,[4, 1, 189],⟨areaIndex (0,3,4),true,(355927/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 218, 3],⟨areaIndex (0,4,9),true,(416887/1000000)⟩⟩, .regular ⟨.polynomial 54,[61, 19, 199],⟨areaIndex (1,2,4),true,(348971/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(348971/1000000)⟩, ⟨areaIndex (0,4,9),true,(416887/1000000)⟩, ⟨areaIndex (0,3,4),true,(355927/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(62583/500000)⟩, ⟨areaIndex (0,4,8),true,(64891/500000)⟩, ⟨areaIndex (4,7,9),true,(35733/200000)⟩,
   ⟨areaIndex (2,3,8),true,(35399/250000)⟩, ⟨areaIndex (0,3,8),true,(26629/200000)⟩, ⟨areaIndex (3,5,7),true,(8423/50000)⟩,
   ⟨areaIndex (0,1,4),true,(26909/250000)⟩, ⟨areaIndex (2,3,7),true,(17847/125000)⟩, ⟨areaIndex (1,7,9),true,(48547/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 63,[207, 11, 61],⟨areaIndex (1,8,9),true,(313129/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 4, 193],⟨areaIndex (2,3,4),true,(179881/500000)⟩⟩,
   .regular ⟨.polynomial 64,[194, 192, 16],⟨areaIndex (3,4,5),true,(280979/1000000)⟩⟩, .regular ⟨.polynomial 18,[195, 21, 190],⟨areaIndex (3,4,9),true,(75441/250000)⟩⟩,
   .regular ⟨.polynomial 19,[41],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (0,1,4),false,(60587/200000)⟩⟩,
   .regular ⟨.polynomial 20,[15],⟨areaIndex (1,3,4),false,(223091/250000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,9),false,(82589/125000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(578373/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(299579/500000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [40, 61] ⟨areaIndex (1,2,3),true,(132023/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(719021/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(719021/1000000)⟩, ⟨areaIndex (1,2,3),true,(132023/1000000)⟩, ⟨areaIndex (3,5,9),false,(299579/500000)⟩,
   ⟨areaIndex (4,5,9),false,(578373/1000000)⟩, ⟨areaIndex (3,4,9),false,(82589/125000)⟩, ⟨areaIndex (1,3,4),false,(223091/250000)⟩,
   ⟨areaIndex (0,1,4),false,(60587/200000)⟩, ⟨areaIndex (0,3,4),false,(346957/500000)⟩, ⟨areaIndex (3,4,9),true,(75441/250000)⟩,
   ⟨areaIndex (3,4,5),true,(280979/1000000)⟩, ⟨areaIndex (2,3,4),true,(179881/500000)⟩, ⟨areaIndex (1,8,9),true,(313129/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(320119/500000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (2,3,4),false,(339231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[199, 24, 242, 245, 239, 42, 11],⟨areaIndex (4,5,7),true,(136157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[200, 25, 243, 246, 58, 57, 205],⟨areaIndex (5,7,8),true,(15343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[200, 216, 70, 247, 48, 60, 203],⟨areaIndex (7,8,9),true,(787/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 209, 21, 24, 41, 5, 4],⟨areaIndex (2,5,8),false,(590119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 1, 238, 63, 254, 48, 233],⟨areaIndex (1,2,7),true,(15149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[198, 219, 39, 0, 18, 63, 206],⟨areaIndex (7,8,9),true,(25461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 212, 35, 49, 39, 16],⟨areaIndex (3,8,9),true,(117199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[198, 29, 33, 234, 236, 223, 48],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[73, 78, 229, 235, 60, 37],⟨areaIndex (1,4,7),true,(136297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[197, 209, 34, 35, 61, 20, 19],⟨areaIndex (3,4,7),true,(323627/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(323627/1000000)⟩, ⟨areaIndex (1,4,7),true,(136297/1000000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩,
   ⟨areaIndex (3,8,9),true,(117199/1000000)⟩, ⟨areaIndex (7,8,9),true,(25461/200000)⟩, ⟨areaIndex (1,2,7),true,(15149/125000)⟩,
   ⟨areaIndex (2,5,8),false,(590119/1000000)⟩, ⟨areaIndex (7,8,9),true,(787/6250)⟩, ⟨areaIndex (5,7,8),true,(15343/125000)⟩,
   ⟨areaIndex (4,5,7),true,(136157/1000000)⟩, ⟨areaIndex (2,3,4),false,(339231/500000)⟩, ⟨areaIndex (2,4,5),false,(320119/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[198, 210, 35, 36, 53, 214, 3],⟨areaIndex (3,7,8),true,(115733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[199, 211, 36, 37, 40, 39, 212],⟨areaIndex (4,7,8),true,(50481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[75, 6, 37, 233, 35, 30, 27],⟨areaIndex (0,4,7),true,(15027/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[76, 7, 38, 234, 260, 70, 60],⟨areaIndex (0,5,7),true,(101/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 220, 31, 34, 258, 210, 209],⟨areaIndex (0,8,9),false,(182397/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 221, 32, 35, 18, 22],⟨areaIndex (1,3,8),false,(587319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 222, 33, 36, 30, 68],⟨areaIndex (1,4,8),true,(176433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 223, 34, 37, 246, 207, 206],⟨areaIndex (1,8,9),false,(180963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 224, 35, 38, 60, 29],⟨areaIndex (4,5,8),true,(95911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 41, 231, 43, 269, 70, 266],⟨areaIndex (0,1,7),true,(120561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 232, 234, 236, 30, 51],⟨areaIndex (3,7,9),true,(17721/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 76, 233, 23, 225],⟨areaIndex (3,5,7),false,(467159/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(467159/1000000)⟩, ⟨areaIndex (3,7,9),true,(17721/125000)⟩, ⟨areaIndex (0,1,7),true,(120561/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95911/1000000)⟩, ⟨areaIndex (1,8,9),false,(180963/250000)⟩, ⟨areaIndex (1,4,8),true,(176433/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(587319/1000000)⟩, ⟨areaIndex (0,8,9),false,(182397/250000)⟩, ⟨areaIndex (0,5,7),true,(101/800)⟩,
   ⟨areaIndex (0,4,7),true,(15027/100000)⟩, ⟨areaIndex (4,7,8),true,(50481/500000)⟩, ⟨areaIndex (3,7,8),true,(115733/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[207, 3, 226, 228, 264, 9, 8],⟨areaIndex (0,7,8),true,(53707/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[208, 4, 227, 229, 72, 38, 70],⟨areaIndex (0,8,9),true,(164471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[209, 5, 228, 230, 240, 77, 65],⟨areaIndex (2,8,9),true,(35363/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[31, 226, 18, 231, 62, 264, 72],⟨areaIndex (0,5,8),true,(69001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[32, 227, 19, 232, 243, 68, 67],⟨areaIndex (2,5,8),true,(159427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 228, 20, 233, 51, 241, 19],⟨areaIndex (2,7,8),true,(102717/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [69, 29] ⟨areaIndex (2,4,9),true,(194919/1000000)⟩, .regular ⟨.polynomial 29,[250, 17],⟨areaIndex (1,3,4),true,(175203/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 272, 257],⟨areaIndex (0,1,3),true,(306561/1000000)⟩⟩, .regular ⟨.polynomial 31,[276, 18, 245],⟨areaIndex (0,2,4),true,(33627/100000)⟩⟩,
   .regular ⟨.polynomial 32,[274, 266, 11],⟨areaIndex (0,3,9),true,(40971/125000)⟩⟩, .regular ⟨.polynomial 33,[20, 267, 52],⟨areaIndex (0,4,9),true,(84387/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(84387/200000)⟩, ⟨areaIndex (0,3,9),true,(40971/125000)⟩, ⟨areaIndex (0,2,4),true,(33627/100000)⟩,
   ⟨areaIndex (0,1,3),true,(306561/1000000)⟩, ⟨areaIndex (1,3,4),true,(175203/250000)⟩, ⟨areaIndex (2,4,9),true,(194919/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(102717/1000000)⟩, ⟨areaIndex (2,5,8),true,(159427/500000)⟩, ⟨areaIndex (0,5,8),true,(69001/500000)⟩,
   ⟨areaIndex (2,8,9),true,(35363/250000)⟩, ⟨areaIndex (0,8,9),true,(164471/500000)⟩, ⟨areaIndex (0,7,8),true,(53707/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[20, 268, 234],⟨areaIndex (0,5,9),true,(1249/4000)⟩⟩, .regular ⟨.polynomial 36,[30, 26, 249],⟨areaIndex (1,2,4),true,(350489/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 257, 8],⟨areaIndex (1,2,8),true,(316909/1000000)⟩⟩, .regular ⟨.polynomial 38,[264, 258, 26],⟨areaIndex (1,3,8),true,(301733/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[252, 250, 37],⟨areaIndex (2,4,5),true,(322157/1000000)⟩⟩, .regular ⟨.polynomial 41,[251, 31, 239],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 56,[246, 244, 21],⟨areaIndex (3,4,5),true,(281911/1000000)⟩⟩, .regular ⟨.polynomial 42,[247, 34, 242],⟨areaIndex (3,4,9),true,(303199/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[292, 281, 289, 10, 50],⟨areaIndex (0,2,5),true,(16473/125000)⟩⟩, .regular ⟨.polynomial 44,[12, 282, 290, 59, 51],⟨areaIndex (0,3,5),true,(203381/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 74, 291, 14, 235],⟨areaIndex (0,1,4),true,(107797/1000000)⟩⟩, .regular ⟨.polynomial 2,[15, 266, 272, 28, 29],⟨areaIndex (1,4,7),true,(34727/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34727/250000)⟩, ⟨areaIndex (0,1,4),true,(107797/1000000)⟩, ⟨areaIndex (0,3,5),true,(203381/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(16473/125000)⟩, ⟨areaIndex (3,4,9),true,(303199/1000000)⟩, ⟨areaIndex (3,4,5),true,(281911/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,4,5),true,(322157/1000000)⟩, ⟨areaIndex (1,3,8),true,(301733/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(316909/1000000)⟩, ⟨areaIndex (1,2,4),true,(350489/1000000)⟩, ⟨areaIndex (0,5,9),true,(1249/4000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[49, 4, 16, 262, 46],⟨areaIndex (1,3,9),true,(155063/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 253, 54],⟨areaIndex (3,8,9),true,(2967/25000)⟩⟩,
   .regular ⟨.polynomial 5,[265, 6, 264, 7, 48],⟨areaIndex (3,5,9),true,(112267/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 8, 288, 19, 58],⟨areaIndex (1,4,5),true,(68859/500000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 256, 20, 67, 50],⟨areaIndex (1,4,8),true,(44333/250000)⟩⟩, .regular ⟨.polynomial 59,[12, 257, 68, 10, 51],⟨areaIndex (4,5,8),true,(96167/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 10, 23, 11, 52],⟨areaIndex (4,5,9),true,(224961/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 33, 292, 280, 9, 7, 62],⟨areaIndex (1,5,7),true,(25539/250000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 49, 25, 281, 270, 8, 54],⟨areaIndex (1,7,9),true,(49959/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 47, 13, 50, 8, 269, 244],⟨areaIndex (2,3,7),true,(145187/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 298, 295, 283, 303, 46, 34],⟨areaIndex (0,1,4),true,(27589/250000)⟩⟩, .regular ⟨.polynomial 47,[7, 299, 296, 284, 304, 47, 65],⟨areaIndex (3,5,7),true,(85091/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(85091/500000)⟩, ⟨areaIndex (0,1,4),true,(27589/250000)⟩, ⟨areaIndex (2,3,7),true,(145187/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(49959/500000)⟩, ⟨areaIndex (1,5,7),true,(25539/250000)⟩, ⟨areaIndex (4,5,9),true,(224961/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96167/1000000)⟩, ⟨areaIndex (1,4,8),true,(44333/250000)⟩, ⟨areaIndex (1,4,5),true,(68859/500000)⟩,
   ⟨areaIndex (3,5,9),true,(112267/500000)⟩, ⟨areaIndex (3,8,9),true,(2967/25000)⟩, ⟨areaIndex (1,3,9),true,(155063/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[297, 10, 23, 264, 24, 262, 63],⟨areaIndex (0,3,8),true,(137137/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 11, 19, 265, 30, 263, 64],⟨areaIndex (2,3,8),true,(145407/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 274, 20, 50, 276, 59, 62],⟨areaIndex (4,7,9),true,(180899/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 262, 26, 267, 28, 9, 65],⟨areaIndex (0,4,8),true,(132643/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[279, 263, 22, 268, 278, 10, 66],⟨areaIndex (2,4,8),true,(125787/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 1, 269],⟨areaIndex (0,3,4),true,(18139/50000)⟩⟩,
   .regular ⟨.polynomial 54,[59, 18, 278],⟨areaIndex (1,2,4),true,(3531/10000)⟩⟩, .regular ⟨.polynomial 63,[286, 10, 59],⟨areaIndex (1,8,9),true,(320223/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 272],⟨areaIndex (2,3,4),true,(182097/500000)⟩⟩, .regular ⟨.polynomial 64,[273, 271, 15],⟨areaIndex (3,4,5),true,(282167/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[274, 20, 269],⟨areaIndex (3,4,9),true,(7617/25000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(693439/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(693439/1000000)⟩, ⟨areaIndex (3,4,9),true,(7617/25000)⟩, ⟨areaIndex (3,4,5),true,(282167/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(182097/500000)⟩, ⟨areaIndex (1,8,9),true,(320223/1000000)⟩, ⟨areaIndex (1,2,4),true,(3531/10000)⟩,
   ⟨areaIndex (0,3,4),true,(18139/50000)⟩, ⟨areaIndex (2,4,8),true,(125787/1000000)⟩, ⟨areaIndex (0,4,8),true,(132643/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(180899/1000000)⟩, ⟨areaIndex (2,3,8),true,(145407/1000000)⟩, ⟨areaIndex (0,3,8),true,(137137/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(74797/250000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(222411/250000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(81897/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(575457/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(59797/100000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 59] ⟨areaIndex (1,2,3),true,(67483/500000)⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(717833/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(317903/500000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(677843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[278, 23, 321, 324, 318, 40, 11],⟨areaIndex (4,5,7),true,(17043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[279, 24, 322, 325, 54, 53, 284],⟨areaIndex (5,7,8),true,(123681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[279, 295, 68, 326, 57, 56, 282],⟨areaIndex (7,8,9),true,(127531/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(127531/1000000)⟩, ⟨areaIndex (5,7,8),true,(123681/1000000)⟩, ⟨areaIndex (4,5,7),true,(17043/125000)⟩,
   ⟨areaIndex (2,3,4),false,(677843/1000000)⟩, ⟨areaIndex (2,4,5),false,(317903/500000)⟩, ⟨areaIndex (2,3,5),false,(717833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(67483/500000)⟩, ⟨areaIndex (3,5,9),false,(59797/100000)⟩, ⟨areaIndex (4,5,9),false,(575457/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(81897/125000)⟩, ⟨areaIndex (1,3,4),false,(222411/250000)⟩, ⟨areaIndex (0,1,4),false,(74797/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 288, 20, 23, 39, 5, 4],⟨areaIndex (2,5,8),false,(293833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[68, 1, 317, 60, 333, 46, 312],⟨areaIndex (1,2,7),true,(121541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[277, 298, 38, 0, 18, 59, 285],⟨areaIndex (7,8,9),true,(12891/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 291, 34, 47, 38, 16],⟨areaIndex (3,8,9),true,(23909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[277, 28, 32, 313, 315, 302, 46],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[71, 76, 308, 314, 30, 23, 25],⟨areaIndex (0,4,7),true,(30771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[72, 77, 309, 315, 58, 37],⟨areaIndex (1,4,7),true,(139051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[277, 289, 34, 35, 59, 21, 20],⟨areaIndex (3,4,7),true,(162657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[278, 290, 35, 36, 52, 294, 4],⟨areaIndex (3,7,8),true,(2323/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[279, 291, 36, 37, 40, 39, 292],⟨areaIndex (4,7,8),true,(50769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[74, 7, 37, 313, 339, 66, 57],⟨areaIndex (0,5,7),true,(127381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 299, 30, 33, 337, 289, 288],⟨areaIndex (0,8,9),false,(145873/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(145873/200000)⟩, ⟨areaIndex (0,5,7),true,(127381/1000000)⟩, ⟨areaIndex (4,7,8),true,(50769/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2323/20000)⟩, ⟨areaIndex (3,4,7),true,(162657/500000)⟩, ⟨areaIndex (1,4,7),true,(139051/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30771/200000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,8,9),true,(23909/200000)⟩,
   ⟨areaIndex (7,8,9),true,(12891/100000)⟩, ⟨areaIndex (1,2,7),true,(121541/1000000)⟩, ⟨areaIndex (2,5,8),false,(293833/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 300, 31, 34, 18, 22],⟨areaIndex (1,3,8),false,(583977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 301, 32, 35, 30, 65],⟨areaIndex (1,4,8),true,(89247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 302, 33, 36, 325, 286, 285],⟨areaIndex (1,8,9),false,(361761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 303, 34, 37, 58, 29],⟨areaIndex (4,5,8),true,(96561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 40, 310, 42, 348, 67, 345],⟨areaIndex (0,1,7),true,(30167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 311, 313, 315, 30, 50],⟨areaIndex (3,7,9),true,(71601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 72, 312, 23, 304],⟨areaIndex (3,5,7),false,(29003/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[286, 3, 305, 307, 343, 13, 8],⟨areaIndex (0,7,8),true,(21633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[287, 4, 306, 308, 318, 73, 62],⟨areaIndex (2,8,9),true,(70957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[30, 304, 17, 309, 59, 342, 68],⟨areaIndex (0,5,8),true,(139789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 305, 18, 310, 48, 318, 17],⟨areaIndex (2,7,8),true,(12893/125000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [65, 27] ⟨areaIndex (2,4,9),true,(97867/500000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(97867/500000)⟩, ⟨areaIndex (2,7,8),true,(12893/125000)⟩, ⟨areaIndex (0,5,8),true,(139789/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(70957/500000)⟩, ⟨areaIndex (0,7,8),true,(21633/200000)⟩, ⟨areaIndex (3,5,7),false,(29003/62500)⟩,
   ⟨areaIndex (3,7,9),true,(71601/500000)⟩, ⟨areaIndex (0,1,7),true,(30167/250000)⟩, ⟨areaIndex (4,5,8),true,(96561/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(361761/500000)⟩, ⟨areaIndex (1,4,8),true,(89247/500000)⟩, ⟨areaIndex (1,3,8),false,(583977/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[327, 14],⟨areaIndex (1,3,4),true,(175347/250000)⟩⟩, .regular ⟨.polynomial 30,[8, 349, 334],⟨areaIndex (0,1,3),true,(76667/250000)⟩⟩,
   .regular ⟨.polynomial 31,[353, 20, 322],⟨areaIndex (0,2,4),true,(67971/200000)⟩⟩, .regular ⟨.polynomial 32,[351, 343, 9],⟨areaIndex (0,3,9),true,(164601/500000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 344, 49],⟨areaIndex (0,4,9),true,(213877/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 345, 311],⟨areaIndex (0,5,9),true,(313381/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 326],⟨areaIndex (1,2,4),true,(44199/125000)⟩⟩, .regular ⟨.polynomial 37,[29, 334, 8],⟨areaIndex (1,2,8),true,(63537/200000)⟩⟩,
   .regular ⟨.polynomial 38,[341, 335, 23],⟨areaIndex (1,3,8),true,(6043/20000)⟩⟩, .regular ⟨.polynomial 40,[329, 327, 35],⟨areaIndex (2,4,5),true,(40293/125000)⟩⟩,
   .regular ⟨.polynomial 65,[328, 11, 35],⟨areaIndex (2,5,8),true,(12793/40000)⟩⟩, .regular ⟨.polynomial 41,[329, 30, 317],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(12793/40000)⟩, ⟨areaIndex (2,4,5),true,(40293/125000)⟩,
   ⟨areaIndex (1,3,8),true,(6043/20000)⟩, ⟨areaIndex (1,2,8),true,(63537/200000)⟩, ⟨areaIndex (1,2,4),true,(44199/125000)⟩,
   ⟨areaIndex (0,5,9),true,(313381/1000000)⟩, ⟨areaIndex (0,4,9),true,(213877/500000)⟩, ⟨areaIndex (0,3,9),true,(164601/500000)⟩,
   ⟨areaIndex (0,2,4),true,(67971/200000)⟩, ⟨areaIndex (0,1,3),true,(76667/250000)⟩, ⟨areaIndex (1,3,4),true,(175347/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[324, 322, 20],⟨areaIndex (3,4,5),true,(282561/1000000)⟩⟩, .regular ⟨.polynomial 42,[325, 33, 320],⟨areaIndex (3,4,9),true,(61109/200000)⟩⟩,
   .regular ⟨.polynomial 43,[370, 359, 367, 11, 49],⟨areaIndex (0,2,5),true,(134549/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 360, 368, 57, 50],⟨areaIndex (0,3,5),true,(52023/250000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 343, 349, 26, 27],⟨areaIndex (1,4,7),true,(140123/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 3, 16, 339, 44],⟨areaIndex (1,3,9),true,(157067/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 0, 330, 52],⟨areaIndex (3,8,9),true,(120191/1000000)⟩⟩, .regular ⟨.polynomial 5,[342, 5, 341, 6, 46],⟨areaIndex (3,5,9),true,(56567/250000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 7, 365, 19, 56],⟨areaIndex (1,4,5),true,(139033/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 333, 20, 64, 48],⟨areaIndex (1,4,8),true,(178669/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 334, 65, 9, 49],⟨areaIndex (4,5,8),true,(4833/50000)⟩⟩, .regular ⟨.polynomial 60,[13, 9, 23, 10, 50],⟨areaIndex (4,5,9),true,(56723/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(56723/250000)⟩, ⟨areaIndex (4,5,8),true,(4833/50000)⟩, ⟨areaIndex (1,4,8),true,(178669/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(139033/1000000)⟩, ⟨areaIndex (3,5,9),true,(56567/250000)⟩, ⟨areaIndex (3,8,9),true,(120191/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(157067/1000000)⟩, ⟨areaIndex (1,4,7),true,(140123/1000000)⟩, ⟨areaIndex (0,3,5),true,(52023/250000)⟩,
   ⟨areaIndex (0,2,5),true,(134549/1000000)⟩, ⟨areaIndex (3,4,9),true,(61109/200000)⟩, ⟨areaIndex (3,4,5),true,(282561/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[11, 31, 369, 357, 8, 7, 60],⟨areaIndex (1,5,7),true,(103691/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 47, 25, 358, 347, 8, 52],⟨areaIndex (1,7,9),true,(20173/200000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 8, 346, 321],⟨areaIndex (2,3,7),true,(145917/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 375, 372, 360, 380, 43, 32],⟨areaIndex (0,1,4),true,(55849/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 376, 373, 361, 381, 44, 63],⟨areaIndex (3,5,7),true,(86623/500000)⟩⟩, .regular ⟨.polynomial 48,[374, 10, 23, 341, 24, 339, 61],⟨areaIndex (0,3,8),true,(139199/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 11, 18, 342, 30, 340, 62],⟨areaIndex (2,3,8),true,(147163/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 351, 19, 47, 353, 57, 60],⟨areaIndex (4,7,9),true,(36431/200000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 339, 26, 344, 28, 9, 63],⟨areaIndex (0,4,8),true,(134317/1000000)⟩⟩, .regular ⟨.polynomial 51,[356, 340, 21, 345, 355, 10, 64],⟨areaIndex (2,4,8),true,(31529/250000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 1, 346],⟨areaIndex (0,3,4),true,(91629/250000)⟩⟩, .regular ⟨.polynomial 54,[57, 18, 355],⟨areaIndex (1,2,4),true,(44333/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(44333/125000)⟩, ⟨areaIndex (0,3,4),true,(91629/250000)⟩, ⟨areaIndex (2,4,8),true,(31529/250000)⟩,
   ⟨areaIndex (0,4,8),true,(134317/1000000)⟩, ⟨areaIndex (4,7,9),true,(36431/200000)⟩, ⟨areaIndex (2,3,8),true,(147163/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(139199/1000000)⟩, ⟨areaIndex (3,5,7),true,(86623/500000)⟩, ⟨areaIndex (0,1,4),true,(55849/500000)⟩,
   ⟨areaIndex (2,3,7),true,(145917/1000000)⟩, ⟨areaIndex (1,7,9),true,(20173/200000)⟩, ⟨areaIndex (1,5,7),true,(103691/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[363, 10, 57],⟨areaIndex (1,8,9),true,(12911/40000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 349],⟨areaIndex (2,3,4),true,(366279/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[350, 348, 15],⟨areaIndex (3,4,5),true,(14133/50000)⟩⟩, .regular ⟨.polynomial 18,[351, 20, 346],⟨areaIndex (3,4,9),true,(306191/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(173333/250000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(74653/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(444151/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(130649/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(286973/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(597477/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(27267/200000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(35867/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(35867/50000)⟩, ⟨areaIndex (1,2,3),true,(27267/200000)⟩, ⟨areaIndex (3,5,9),false,(597477/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(286973/500000)⟩, ⟨areaIndex (3,4,9),false,(130649/200000)⟩, ⟨areaIndex (1,3,4),false,(444151/500000)⟩,
   ⟨areaIndex (0,1,4),false,(74653/250000)⟩, ⟨areaIndex (0,3,4),false,(173333/250000)⟩, ⟨areaIndex (3,4,9),true,(306191/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14133/50000)⟩, ⟨areaIndex (2,3,4),true,(366279/1000000)⟩, ⟨areaIndex (1,8,9),true,(12911/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(633721/1000000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(84707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[355, 23, 398, 401, 395, 40, 11],⟨areaIndex (4,5,7),true,(68207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[356, 24, 399, 402, 53, 40, 361],⟨areaIndex (5,7,8),true,(31027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 364, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(146571/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 393, 57, 409, 45, 388],⟨areaIndex (1,2,7),true,(121649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[353, 374, 37, 0, 17, 57, 361],⟨areaIndex (7,8,9),true,(207/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 367, 33, 46, 37, 15],⟨areaIndex (3,8,9),true,(7537/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[353, 27, 31, 389, 391, 378, 44],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 72, 384, 390, 29, 22, 24],⟨areaIndex (0,4,7),true,(3897/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[69, 73, 385, 391, 57, 36],⟨areaIndex (1,4,7),true,(140151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[353, 365, 33, 34, 58, 20, 19],⟨areaIndex (3,4,7),true,(162981/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(162981/500000)⟩, ⟨areaIndex (1,4,7),true,(140151/1000000)⟩, ⟨areaIndex (0,4,7),true,(3897/25000)⟩,
   ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,8,9),true,(7537/62500)⟩, ⟨areaIndex (7,8,9),true,(207/1600)⟩,
   ⟨areaIndex (1,2,7),true,(121649/1000000)⟩, ⟨areaIndex (2,5,8),false,(146571/250000)⟩, ⟨areaIndex (5,7,8),true,(31027/250000)⟩,
   ⟨areaIndex (4,5,7),true,(68207/500000)⟩, ⟨areaIndex (2,3,4),false,(84707/125000)⟩, ⟨areaIndex (2,4,5),false,(633721/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[354, 366, 34, 35, 51, 370, 4],⟨areaIndex (3,7,8),true,(116347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[355, 367, 35, 36, 39, 38, 368],⟨areaIndex (4,7,8),true,(101723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[71, 7, 36, 389, 415, 64, 56],⟨areaIndex (0,5,7),true,(2557/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 375, 29, 32, 413, 365, 364],⟨areaIndex (0,8,9),false,(364639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 376, 30, 33, 17, 21],⟨areaIndex (1,3,8),false,(116473/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 377, 31, 34, 29, 64],⟨areaIndex (1,4,8),true,(35841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 378, 32, 35, 401, 362, 361],⟨areaIndex (1,8,9),false,(361691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 379, 33, 36, 57, 28],⟨areaIndex (4,5,8),true,(48421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 39, 386, 41, 424, 66, 421],⟨areaIndex (0,1,7),true,(120701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 18, 387, 389, 391, 29, 49],⟨areaIndex (3,7,9),true,(143843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 18, 71, 388, 22, 380],⟨areaIndex (3,5,7),false,(462599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[362, 3, 381, 383, 419, 13, 8],⟨areaIndex (0,7,8),true,(54281/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(54281/500000)⟩, ⟨areaIndex (3,5,7),false,(462599/1000000)⟩, ⟨areaIndex (3,7,9),true,(143843/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120701/1000000)⟩, ⟨areaIndex (4,5,8),true,(48421/500000)⟩, ⟨areaIndex (1,8,9),false,(361691/500000)⟩,
   ⟨areaIndex (1,4,8),true,(35841/200000)⟩, ⟨areaIndex (1,3,8),false,(116473/200000)⟩, ⟨areaIndex (0,8,9),false,(364639/500000)⟩,
   ⟨areaIndex (0,5,7),true,(2557/20000)⟩, ⟨areaIndex (4,7,8),true,(101723/1000000)⟩, ⟨areaIndex (3,7,8),true,(116347/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[363, 4, 382, 384, 394, 72, 60],⟨areaIndex (2,8,9),true,(142047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[29, 380, 17, 385, 57, 418, 67],⟨areaIndex (0,5,8),true,(3519/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[30, 381, 18, 386, 47, 394, 17],⟨areaIndex (2,7,8),true,(51639/500000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [63, 26] ⟨areaIndex (2,4,9),true,(2451/12500)⟩,
   .regular ⟨.polynomial 29,[403, 14],⟨areaIndex (1,3,4),true,(701573/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 425, 410],⟨areaIndex (0,1,3),true,(306701/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[429, 20, 398],⟨areaIndex (0,2,4),true,(8547/25000)⟩⟩, .regular ⟨.polynomial 32,[427, 419, 9],⟨areaIndex (0,3,9),true,(329843/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 420, 48],⟨areaIndex (0,4,9),true,(86207/200000)⟩⟩, .regular ⟨.polynomial 34,[18, 421, 387],⟨areaIndex (0,5,9),true,(6277/20000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 402],⟨areaIndex (1,2,4),true,(887/2500)⟩⟩, .regular ⟨.polynomial 37,[29, 410, 8],⟨areaIndex (1,2,8),true,(317927/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(317927/1000000)⟩, ⟨areaIndex (1,2,4),true,(887/2500)⟩, ⟨areaIndex (0,5,9),true,(6277/20000)⟩,
   ⟨areaIndex (0,4,9),true,(86207/200000)⟩, ⟨areaIndex (0,3,9),true,(329843/1000000)⟩, ⟨areaIndex (0,2,4),true,(8547/25000)⟩,
   ⟨areaIndex (0,1,3),true,(306701/1000000)⟩, ⟨areaIndex (1,3,4),true,(701573/1000000)⟩, ⟨areaIndex (2,4,9),true,(2451/12500)⟩,
   ⟨areaIndex (2,7,8),true,(51639/500000)⟩, ⟨areaIndex (0,5,8),true,(3519/25000)⟩, ⟨areaIndex (2,8,9),true,(142047/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[417, 411, 23],⟨areaIndex (1,3,8),true,(302347/1000000)⟩⟩, .regular ⟨.polynomial 40,[405, 403, 34],⟨areaIndex (2,4,5),true,(161207/500000)⟩⟩,
   .regular ⟨.polynomial 65,[404, 11, 34],⟨areaIndex (2,5,8),true,(160193/500000)⟩⟩, .regular ⟨.polynomial 41,[405, 30, 393],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩,
   .regular ⟨.polynomial 56,[400, 398, 20],⟨areaIndex (3,4,5),true,(141421/500000)⟩⟩, .regular ⟨.polynomial 42,[401, 33, 396],⟨areaIndex (3,4,9),true,(9581/31250)⟩⟩,
   .regular ⟨.polynomial 43,[446, 435, 443, 11, 48],⟨areaIndex (0,2,5),true,(135439/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 436, 444, 56, 49],⟨areaIndex (0,3,5),true,(209667/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 419, 425, 26, 27],⟨areaIndex (1,4,7),true,(70327/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 3, 13, 4, 52],⟨areaIndex (3,5,9),true,(227273/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 4, 17, 416, 44],⟨areaIndex (1,3,9),true,(39491/250000)⟩⟩, .regular ⟨.polynomial 45,[10, 5, 0, 407, 52],⟨areaIndex (3,8,9),true,(120891/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(120891/1000000)⟩, ⟨areaIndex (1,3,9),true,(39491/250000)⟩, ⟨areaIndex (3,5,9),true,(227273/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(70327/500000)⟩, ⟨areaIndex (0,3,5),true,(209667/1000000)⟩, ⟨areaIndex (0,2,5),true,(135439/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(9581/31250)⟩, ⟨areaIndex (3,4,5),true,(141421/500000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,8),true,(160193/500000)⟩, ⟨areaIndex (2,4,5),true,(161207/500000)⟩, ⟨areaIndex (1,3,8),true,(302347/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 6,[68, 7, 441, 19, 55],⟨areaIndex (1,4,5),true,(17459/125000)⟩⟩, .regular ⟨.polynomial 58,[14, 409, 20, 63, 47],⟨areaIndex (1,4,8),true,(179259/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 410, 64, 9, 48],⟨areaIndex (4,5,8),true,(48443/500000)⟩⟩, .regular ⟨.polynomial 60,[13, 9, 23, 10, 49],⟨areaIndex (4,5,9),true,(22771/100000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 31, 445, 433, 8, 7, 59],⟨areaIndex (1,5,7),true,(13031/125000)⟩⟩, .regular ⟨.polynomial 62,[11, 47, 25, 434, 423, 8, 51],⟨areaIndex (1,7,9),true,(81/800)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 7, 422, 397],⟨areaIndex (2,3,7),true,(146213/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 451, 448, 436, 456, 43, 32],⟨areaIndex (0,1,4),true,(56153/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 452, 449, 437, 457, 44, 62],⟨areaIndex (3,5,7),true,(173981/1000000)⟩⟩, .regular ⟨.polynomial 48,[450, 9, 23, 417, 24, 415, 60],⟨areaIndex (0,3,8),true,(140287/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 10, 18, 418, 30, 416, 61],⟨areaIndex (2,3,8),true,(74007/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 427, 19, 47, 429, 56, 59],⟨areaIndex (4,7,9),true,(182689/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(182689/1000000)⟩, ⟨areaIndex (2,3,8),true,(74007/500000)⟩, ⟨areaIndex (0,3,8),true,(140287/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173981/1000000)⟩, ⟨areaIndex (0,1,4),true,(56153/500000)⟩, ⟨areaIndex (2,3,7),true,(146213/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(81/800)⟩, ⟨areaIndex (1,5,7),true,(13031/125000)⟩, ⟨areaIndex (4,5,9),true,(22771/100000)⟩,
   ⟨areaIndex (4,5,8),true,(48443/500000)⟩, ⟨areaIndex (1,4,8),true,(179259/1000000)⟩, ⟨areaIndex (1,4,5),true,(17459/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[16, 415, 26, 420, 28, 9, 62],⟨areaIndex (0,4,8),true,(67487/500000)⟩⟩, .regular ⟨.polynomial 51,[432, 416, 21, 421, 431, 10, 63],⟨areaIndex (2,4,8),true,(7891/62500)⟩⟩,
   .regular ⟨.polynomial 52,[4, 1, 422],⟨areaIndex (0,3,4),true,(368261/1000000)⟩⟩, .regular ⟨.polynomial 54,[57, 18, 431],⟨areaIndex (1,2,4),true,(355303/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[439, 10, 57],⟨areaIndex (1,8,9),true,(2589/8000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 425],⟨areaIndex (2,3,4),true,(36727/100000)⟩⟩,
   .regular ⟨.polynomial 64,[426, 424, 15],⟨areaIndex (3,4,5),true,(141443/500000)⟩⟩, .regular ⟨.polynomial 18,[427, 19, 422],⟨areaIndex (3,4,9),true,(306891/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(693299/1000000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(298427/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(443847/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(652427/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(652427/1000000)⟩, ⟨areaIndex (1,3,4),false,(443847/500000)⟩, ⟨areaIndex (0,1,4),false,(298427/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(693299/1000000)⟩, ⟨areaIndex (3,4,9),true,(306891/1000000)⟩, ⟨areaIndex (3,4,5),true,(141443/500000)⟩,
   ⟨areaIndex (2,3,4),true,(36727/100000)⟩, ⟨areaIndex (1,8,9),true,(2589/8000)⟩, ⟨areaIndex (1,2,4),true,(355303/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(368261/1000000)⟩, ⟨areaIndex (2,4,8),true,(7891/62500)⟩, ⟨areaIndex (0,4,8),true,(67487/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(286623/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(597251/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(6847/50000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(358557/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(63273/100000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(338793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[431, 23, 474, 477, 471, 40, 11],⟨areaIndex (4,5,7),true,(27289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[432, 24, 475, 478, 53, 40, 437],⟨areaIndex (5,7,8),true,(6217/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 440, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(585677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 469, 57, 485, 45, 464],⟨areaIndex (1,2,7),true,(121683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[429, 450, 37, 0, 17, 57, 437],⟨areaIndex (7,8,9),true,(64767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 443, 33, 46, 36, 15],⟨areaIndex (3,8,9),true,(4843/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4843/40000)⟩, ⟨areaIndex (7,8,9),true,(64767/500000)⟩, ⟨areaIndex (1,2,7),true,(121683/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(585677/1000000)⟩, ⟨areaIndex (5,7,8),true,(6217/50000)⟩, ⟨areaIndex (4,5,7),true,(27289/200000)⟩,
   ⟨areaIndex (2,3,4),false,(338793/500000)⟩, ⟨areaIndex (2,4,5),false,(63273/100000)⟩, ⟨areaIndex (2,3,5),false,(358557/500000)⟩,
   ⟨areaIndex (1,2,3),true,(6847/50000)⟩, ⟨areaIndex (3,5,9),false,(597251/1000000)⟩, ⟨areaIndex (4,5,9),false,(286623/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[67, 71, 459, 465, 28, 21, 23],⟨areaIndex (0,4,7),true,(98/625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[68, 72, 460, 466, 56, 35],⟨areaIndex (1,4,7),true,(140663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[428, 440, 32, 33, 57, 19, 18],⟨areaIndex (3,4,7),true,(326249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[429, 441, 33, 34, 50, 445, 3],⟨areaIndex (3,7,8),true,(23287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[430, 442, 34, 35, 38, 37, 443],⟨areaIndex (4,7,8),true,(50903/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[70, 6, 35, 464, 490, 63, 55],⟨areaIndex (0,5,7),true,(128077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 450, 28, 31, 488, 440, 439],⟨areaIndex (0,8,9),false,(182311/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 451, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(72707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 452, 30, 33, 28, 63],⟨areaIndex (1,4,8),true,(179491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 453, 31, 34, 476, 437, 436],⟨areaIndex (1,8,9),false,(28933/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 454, 32, 35, 56, 27],⟨areaIndex (4,5,8),true,(48481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 461, 40, 499, 65, 496],⟨areaIndex (0,1,7),true,(60357/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(60357/500000)⟩, ⟨areaIndex (4,5,8),true,(48481/500000)⟩, ⟨areaIndex (1,8,9),false,(28933/40000)⟩,
   ⟨areaIndex (1,4,8),true,(179491/1000000)⟩, ⟨areaIndex (1,3,8),false,(72707/125000)⟩, ⟨areaIndex (0,8,9),false,(182311/250000)⟩,
   ⟨areaIndex (0,5,7),true,(128077/1000000)⟩, ⟨areaIndex (4,7,8),true,(50903/500000)⟩, ⟨areaIndex (3,7,8),true,(23287/200000)⟩,
   ⟨areaIndex (3,4,7),true,(326249/1000000)⟩, ⟨areaIndex (1,4,7),true,(140663/1000000)⟩, ⟨areaIndex (0,4,7),true,(98/625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 462, 464, 466, 28, 50],⟨areaIndex (3,7,9),true,(144173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 70, 463, 21, 455],⟨areaIndex (3,5,7),false,(23101/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[437, 3, 456, 458, 494, 13, 8],⟨areaIndex (0,7,8),true,(13593/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[438, 4, 457, 459, 469, 71, 59],⟨areaIndex (2,8,9),true,(71051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 455, 16, 460, 56, 493, 66],⟨areaIndex (0,5,8),true,(141111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 456, 17, 461, 46, 469, 92],⟨areaIndex (2,7,8),true,(103333/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [62, 25] ⟨areaIndex (2,4,9),true,(196241/1000000)⟩, .regular ⟨.polynomial 29,[478, 14],⟨areaIndex (1,3,4),true,(87707/125000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 500, 485],⟨areaIndex (0,1,3),true,(153357/500000)⟩⟩, .regular ⟨.polynomial 31,[504, 20, 473],⟨areaIndex (0,2,4),true,(857/2500)⟩⟩,
   .regular ⟨.polynomial 32,[502, 494, 9],⟨areaIndex (0,3,9),true,(330173/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 495, 47],⟨areaIndex (0,4,9),true,(432489/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(432489/1000000)⟩, ⟨areaIndex (0,3,9),true,(330173/1000000)⟩, ⟨areaIndex (0,2,4),true,(857/2500)⟩,
   ⟨areaIndex (0,1,3),true,(153357/500000)⟩, ⟨areaIndex (1,3,4),true,(87707/125000)⟩, ⟨areaIndex (2,4,9),true,(196241/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(103333/1000000)⟩, ⟨areaIndex (0,5,8),true,(141111/1000000)⟩, ⟨areaIndex (2,8,9),true,(71051/500000)⟩,
   ⟨areaIndex (0,7,8),true,(13593/125000)⟩, ⟨areaIndex (3,5,7),false,(23101/50000)⟩, ⟨areaIndex (3,7,9),true,(144173/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[18, 496, 462],⟨areaIndex (0,5,9),true,(314077/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 477],⟨areaIndex (1,2,4),true,(177673/500000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 485, 8],⟨areaIndex (1,2,8),true,(4969/15625)⟩⟩, .regular ⟨.polynomial 38,[492, 486, 23],⟨areaIndex (1,3,8),true,(60487/200000)⟩⟩,
   .regular ⟨.polynomial 40,[480, 478, 33],⟨areaIndex (2,4,5),true,(64489/200000)⟩⟩, .regular ⟨.polynomial 65,[479, 11, 33],⟨areaIndex (2,5,8),true,(320673/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[474, 472, 19],⟨areaIndex (3,4,5),true,(141481/500000)⟩⟩, .regular ⟨.polynomial 42,[475, 31, 470],⟨areaIndex (3,4,9),true,(12283/40000)⟩⟩,
   .regular ⟨.polynomial 43,[520, 509, 517, 10, 46],⟨areaIndex (0,2,5),true,(13581/100000)⟩⟩, .regular ⟨.polynomial 44,[12, 510, 518, 54, 47],⟨areaIndex (0,3,5),true,(42069/200000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 493, 499, 25, 26],⟨areaIndex (1,4,7),true,(28177/200000)⟩⟩, .regular ⟨.polynomial 66,[1, 3, 12, 4, 50],⟨areaIndex (3,5,9),true,(113961/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(113961/500000)⟩, ⟨areaIndex (1,4,7),true,(28177/200000)⟩, ⟨areaIndex (0,3,5),true,(42069/200000)⟩,
   ⟨areaIndex (0,2,5),true,(13581/100000)⟩, ⟨areaIndex (3,4,9),true,(12283/40000)⟩, ⟨areaIndex (3,4,5),true,(141481/500000)⟩,
   ⟨areaIndex (2,5,8),true,(320673/1000000)⟩, ⟨areaIndex (2,4,5),true,(64489/200000)⟩, ⟨areaIndex (1,3,8),true,(60487/200000)⟩,
   ⟨areaIndex (1,2,8),true,(4969/15625)⟩, ⟨areaIndex (1,2,4),true,(177673/500000)⟩, ⟨areaIndex (0,5,9),true,(314077/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 3,[45, 4, 16, 490, 42],⟨areaIndex (1,3,9),true,(158363/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 481, 50],⟨areaIndex (3,8,9),true,(12121/100000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 515, 18, 53],⟨areaIndex (1,4,5),true,(139957/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 483, 19, 61, 45],⟨areaIndex (1,4,8),true,(22439/125000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 484, 62, 9, 46],⟨areaIndex (4,5,8),true,(96981/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(228079/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 30, 519, 507, 8, 7, 57],⟨areaIndex (1,5,7),true,(104487/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 45, 24, 508, 497, 8, 49],⟨areaIndex (1,7,9),true,(12677/125000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 119, 12, 46, 7, 496, 471],⟨areaIndex (2,3,7),true,(146343/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 525, 522, 510, 530, 42, 31],⟨areaIndex (0,1,4),true,(56281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 526, 523, 511, 531, 43, 60],⟨areaIndex (3,5,7),true,(174267/1000000)⟩⟩, .regular ⟨.polynomial 48,[524, 9, 22, 491, 23, 489, 58],⟨areaIndex (0,3,8),true,(70391/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(70391/500000)⟩, ⟨areaIndex (3,5,7),true,(174267/1000000)⟩, ⟨areaIndex (0,1,4),true,(56281/500000)⟩,
   ⟨areaIndex (2,3,7),true,(146343/1000000)⟩, ⟨areaIndex (1,7,9),true,(12677/125000)⟩, ⟨areaIndex (1,5,7),true,(104487/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(228079/1000000)⟩, ⟨areaIndex (4,5,8),true,(96981/1000000)⟩, ⟨areaIndex (1,4,8),true,(22439/125000)⟩,
   ⟨areaIndex (1,4,5),true,(139957/1000000)⟩, ⟨areaIndex (3,8,9),true,(12121/100000)⟩, ⟨areaIndex (1,3,9),true,(158363/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 49,[19, 10, 92, 492, 29, 490, 59],⟨areaIndex (2,3,8),true,(148407/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 501, 93, 46, 503, 54, 57],⟨areaIndex (4,7,9),true,(36591/200000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 489, 25, 494, 27, 9, 60],⟨areaIndex (0,4,8),true,(16909/125000)⟩⟩, .regular ⟨.polynomial 51,[506, 490, 95, 495, 505, 10, 61],⟨areaIndex (2,4,8),true,(63159/500000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 1, 496],⟨areaIndex (0,3,4),true,(184527/500000)⟩⟩, .regular ⟨.polynomial 54,[55, 18, 505],⟨areaIndex (1,2,4),true,(22223/62500)⟩⟩,
   .regular ⟨.polynomial 63,[513, 10, 55],⟨areaIndex (1,8,9),true,(6479/20000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 499],⟨areaIndex (2,3,4),true,(14709/40000)⟩⟩,
   .regular ⟨.polynomial 64,[500, 498, 15],⟨areaIndex (3,4,5),true,(282981/1000000)⟩⟩, .regular ⟨.polynomial 18,[501, 19, 496],⟨areaIndex (3,4,9),true,(30721/100000)⟩⟩,
   .regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(346643/500000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(37293/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(37293/125000)⟩, ⟨areaIndex (0,3,4),false,(346643/500000)⟩, ⟨areaIndex (3,4,9),true,(30721/100000)⟩,
   ⟨areaIndex (3,4,5),true,(282981/1000000)⟩, ⟨areaIndex (2,3,4),true,(14709/40000)⟩, ⟨areaIndex (1,8,9),true,(6479/20000)⟩,
   ⟨areaIndex (1,2,4),true,(22223/62500)⟩, ⟨areaIndex (0,3,4),true,(184527/500000)⟩, ⟨areaIndex (2,4,8),true,(63159/500000)⟩,
   ⟨areaIndex (0,4,8),true,(16909/125000)⟩, ⟨areaIndex (4,7,9),true,(36591/200000)⟩, ⟨areaIndex (2,3,8),true,(148407/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(443719/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(326029/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(572927/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(149289/250000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(68599/500000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(717019/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(25291/40000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(135511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[505, 23, 548, 551, 545, 39, 11],⟨areaIndex (4,5,7),true,(68229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[506, 24, 549, 552, 52, 39, 511],⟨areaIndex (5,7,8),true,(62217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 514, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(585409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 543, 56, 559, 44, 538],⟨areaIndex (1,2,7),true,(3803/31250)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3803/31250)⟩, ⟨areaIndex (2,5,8),false,(585409/1000000)⟩, ⟨areaIndex (5,7,8),true,(62217/500000)⟩,
   ⟨areaIndex (4,5,7),true,(68229/500000)⟩, ⟨areaIndex (2,3,4),false,(135511/200000)⟩, ⟨areaIndex (2,4,5),false,(25291/40000)⟩,
   ⟨areaIndex (2,3,5),false,(717019/1000000)⟩, ⟨areaIndex (1,2,3),true,(68599/500000)⟩, ⟨areaIndex (3,5,9),false,(149289/250000)⟩,
   ⟨areaIndex (4,5,9),false,(572927/1000000)⟩, ⟨areaIndex (3,4,9),false,(326029/500000)⟩, ⟨areaIndex (1,3,4),false,(443719/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[503, 524, 37, 0, 17, 56, 511],⟨areaIndex (7,8,9),true,(64799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 517, 33, 45, 36, 15],⟨areaIndex (3,8,9),true,(121291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 533, 539, 28, 21, 23],⟨areaIndex (0,4,7),true,(157203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 534, 540, 55, 35],⟨areaIndex (1,4,7),true,(17611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[502, 514, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(163187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[503, 515, 33, 34, 49, 519, 3],⟨areaIndex (3,7,8),true,(58237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[504, 516, 34, 35, 38, 37, 517],⟨areaIndex (4,7,8),true,(101841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 538, 564, 62, 54],⟨areaIndex (0,5,7),true,(12817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 524, 28, 31, 562, 514, 513],⟨areaIndex (0,8,9),false,(182307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 525, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(72669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 526, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(35923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 527, 31, 34, 550, 511, 510],⟨areaIndex (1,8,9),false,(7233/10000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(7233/10000)⟩, ⟨areaIndex (1,4,8),true,(35923/200000)⟩, ⟨areaIndex (1,3,8),false,(72669/125000)⟩,
   ⟨areaIndex (0,8,9),false,(182307/250000)⟩, ⟨areaIndex (0,5,7),true,(12817/100000)⟩, ⟨areaIndex (4,7,8),true,(101841/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58237/500000)⟩, ⟨areaIndex (3,4,7),true,(163187/500000)⟩, ⟨areaIndex (1,4,7),true,(17611/125000)⟩,
   ⟨areaIndex (0,4,7),true,(157203/1000000)⟩, ⟨areaIndex (3,8,9),true,(121291/1000000)⟩, ⟨areaIndex (7,8,9),true,(64799/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 528, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(48507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 535, 40, 573, 64, 570],⟨areaIndex (0,1,7),true,(120719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 536, 538, 540, 28, 50],⟨areaIndex (3,7,9),true,(144353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 537, 21, 529],⟨areaIndex (3,5,7),false,(461773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[511, 3, 530, 532, 568, 13, 8],⟨areaIndex (0,7,8),true,(108823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[512, 4, 531, 533, 543, 70, 133],⟨areaIndex (2,8,9),true,(142127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 529, 16, 534, 56, 567, 65],⟨areaIndex (0,5,8),true,(141267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 530, 17, 535, 46, 543, 166],⟨areaIndex (2,7,8),true,(103357/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [136, 25] ⟨areaIndex (2,4,9),true,(98157/500000)⟩, .regular ⟨.polynomial 29,[552, 14],⟨areaIndex (1,3,4),true,(701691/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 574, 559],⟨areaIndex (0,1,3),true,(306719/1000000)⟩⟩, .regular ⟨.polynomial 31,[578, 20, 547],⟨areaIndex (0,2,4),true,(343203/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(343203/1000000)⟩, ⟨areaIndex (0,1,3),true,(306719/1000000)⟩, ⟨areaIndex (1,3,4),true,(701691/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(98157/500000)⟩, ⟨areaIndex (2,7,8),true,(103357/1000000)⟩, ⟨areaIndex (0,5,8),true,(141267/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(142127/1000000)⟩, ⟨areaIndex (0,7,8),true,(108823/1000000)⟩, ⟨areaIndex (3,5,7),false,(461773/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(144353/1000000)⟩, ⟨areaIndex (0,1,7),true,(120719/1000000)⟩, ⟨areaIndex (4,5,8),true,(48507/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 32,[576, 568, 9],⟨areaIndex (0,3,9),true,(330353/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 569, 47],⟨areaIndex (0,4,9),true,(216579/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 570, 536],⟨areaIndex (0,5,9),true,(31417/100000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 551],⟨areaIndex (1,2,4),true,(5556/15625)⟩⟩,
   .regular ⟨.polynomial 37,[28, 559, 8],⟨areaIndex (1,2,8),true,(318053/1000000)⟩⟩, .regular ⟨.polynomial 38,[566, 560, 23],⟨areaIndex (1,3,8),true,(151237/500000)⟩⟩,
   .regular ⟨.polynomial 40,[554, 552, 33],⟨areaIndex (2,4,5),true,(161229/500000)⟩⟩, .regular ⟨.polynomial 65,[553, 11, 33],⟨areaIndex (2,5,8),true,(320791/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[548, 546, 19],⟨areaIndex (3,4,5),true,(141507/500000)⟩⟩, .regular ⟨.polynomial 42,[549, 31, 544],⟨areaIndex (3,4,9),true,(307291/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[594, 583, 591, 10, 46],⟨areaIndex (0,2,5),true,(135973/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 584, 592, 54, 47],⟨areaIndex (0,3,5),true,(52663/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(52663/250000)⟩, ⟨areaIndex (0,2,5),true,(135973/1000000)⟩, ⟨areaIndex (3,4,9),true,(307291/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(141507/500000)⟩, ⟨areaIndex (2,5,8),true,(320791/1000000)⟩, ⟨areaIndex (2,4,5),true,(161229/500000)⟩,
   ⟨areaIndex (1,3,8),true,(151237/500000)⟩, ⟨areaIndex (1,2,8),true,(318053/1000000)⟩, ⟨areaIndex (1,2,4),true,(5556/15625)⟩,
   ⟨areaIndex (0,5,9),true,(31417/100000)⟩, ⟨areaIndex (0,4,9),true,(216579/500000)⟩, ⟨areaIndex (0,3,9),true,(330353/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[14, 567, 573, 25, 26],⟨areaIndex (1,4,7),true,(17623/125000)⟩⟩, .regular ⟨.polynomial 66,[1, 3, 12, 4, 50],⟨areaIndex (3,5,9),true,(114113/500000)⟩⟩,
   .regular ⟨.polynomial 3,[45, 4, 16, 564, 42],⟨areaIndex (1,3,9),true,(19817/125000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 555, 50],⟨areaIndex (3,8,9),true,(2427/20000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 589, 18, 53],⟨areaIndex (1,4,5),true,(140077/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 557, 19, 61, 45],⟨areaIndex (1,4,8),true,(22453/125000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 558, 62, 9, 46],⟨areaIndex (4,5,8),true,(48511/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(57061/250000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 30, 593, 581, 8, 7, 57],⟨areaIndex (1,5,7),true,(6537/62500)⟩⟩, .regular ⟨.polynomial 62,[11, 45, 24, 582, 571, 8, 49],⟨areaIndex (1,7,9),true,(101489/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 193, 12, 46, 7, 570, 545],⟨areaIndex (2,3,7),true,(146399/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 599, 596, 584, 604, 42, 31],⟨areaIndex (0,1,4),true,(3521/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(3521/31250)⟩, ⟨areaIndex (2,3,7),true,(146399/1000000)⟩, ⟨areaIndex (1,7,9),true,(101489/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6537/62500)⟩, ⟨areaIndex (4,5,9),true,(57061/250000)⟩, ⟨areaIndex (4,5,8),true,(48511/500000)⟩,
   ⟨areaIndex (1,4,8),true,(22453/125000)⟩, ⟨areaIndex (1,4,5),true,(140077/1000000)⟩, ⟨areaIndex (3,8,9),true,(2427/20000)⟩,
   ⟨areaIndex (1,3,9),true,(19817/125000)⟩, ⟨areaIndex (3,5,9),true,(114113/500000)⟩, ⟨areaIndex (1,4,7),true,(17623/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 47,[7, 600, 597, 585, 605, 43, 60],⟨areaIndex (3,5,7),true,(21799/125000)⟩⟩, .regular ⟨.polynomial 48,[598, 9, 22, 565, 23, 563, 58],⟨areaIndex (0,3,8),true,(141007/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 10, 166, 566, 29, 564, 59],⟨areaIndex (2,3,8),true,(148583/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 575, 167, 46, 577, 54, 57],⟨areaIndex (4,7,9),true,(5721/31250)⟩⟩,
   .regular ⟨.polynomial 50,[16, 563, 25, 568, 27, 9, 60],⟨areaIndex (0,4,8),true,(8463/62500)⟩⟩, .regular ⟨.polynomial 51,[580, 564, 169, 569, 579, 10, 61],⟨areaIndex (2,4,8),true,(25269/200000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 1, 570],⟨areaIndex (0,3,4),true,(73883/200000)⟩⟩, .regular ⟨.polynomial 54,[55, 18, 579],⟨areaIndex (1,2,4),true,(2223/6250)⟩⟩,
   .regular ⟨.polynomial 63,[587, 10, 55],⟨areaIndex (1,8,9),true,(324087/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 573],⟨areaIndex (2,3,4),true,(45991/125000)⟩⟩,
   .regular ⟨.polynomial 64,[574, 572, 15],⟨areaIndex (3,4,5),true,(141511/500000)⟩⟩, .regular ⟨.polynomial 18,[575, 19, 570],⟨areaIndex (3,4,9),true,(6147/20000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(6147/20000)⟩, ⟨areaIndex (3,4,5),true,(141511/500000)⟩, ⟨areaIndex (2,3,4),true,(45991/125000)⟩,
   ⟨areaIndex (1,8,9),true,(324087/1000000)⟩, ⟨areaIndex (1,2,4),true,(2223/6250)⟩, ⟨areaIndex (0,3,4),true,(73883/200000)⟩,
   ⟨areaIndex (2,4,8),true,(25269/200000)⟩, ⟨areaIndex (0,4,8),true,(8463/62500)⟩, ⟨areaIndex (4,7,9),true,(5721/31250)⟩,
   ⟨areaIndex (2,3,8),true,(148583/1000000)⟩, ⟨areaIndex (0,3,8),true,(141007/1000000)⟩, ⟨areaIndex (3,5,7),true,(21799/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693281/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(298309/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(27729/31250)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(651893/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(572787/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(119423/200000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(137309/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(358489/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(79009/125000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(338771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[579, 23, 622, 625, 619, 39, 11],⟨areaIndex (4,5,7),true,(8529/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[580, 24, 623, 626, 52, 39, 585],⟨areaIndex (5,7,8),true,(4979/40000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4979/40000)⟩, ⟨areaIndex (4,5,7),true,(8529/62500)⟩, ⟨areaIndex (2,3,4),false,(338771/500000)⟩,
   ⟨areaIndex (2,4,5),false,(79009/125000)⟩, ⟨areaIndex (2,3,5),false,(358489/500000)⟩, ⟨areaIndex (1,2,3),true,(137309/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(119423/200000)⟩, ⟨areaIndex (4,5,9),false,(572787/1000000)⟩, ⟨areaIndex (3,4,9),false,(651893/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(27729/31250)⟩, ⟨areaIndex (0,1,4),false,(298309/1000000)⟩, ⟨areaIndex (0,3,4),false,(693281/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 588, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(585291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 617, 56, 633, 44, 612],⟨areaIndex (1,2,7),true,(121701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[577, 598, 37, 0, 17, 56, 585],⟨areaIndex (7,8,9),true,(1037/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 591, 33, 45, 36, 15],⟨areaIndex (3,8,9),true,(60693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 607, 613, 28, 21, 23],⟨areaIndex (0,4,7),true,(7869/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 608, 614, 55, 35],⟨areaIndex (1,4,7),true,(28197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[576, 588, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(81607/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[577, 589, 33, 34, 49, 593, 3],⟨areaIndex (3,7,8),true,(29123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[578, 590, 34, 35, 38, 37, 591],⟨areaIndex (4,7,8),true,(101857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 612, 638, 62, 54],⟨areaIndex (0,5,7),true,(128209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 598, 28, 31, 636, 588, 587],⟨areaIndex (0,8,9),false,(364611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 599, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(581221/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(581221/1000000)⟩, ⟨areaIndex (0,8,9),false,(364611/500000)⟩, ⟨areaIndex (0,5,7),true,(128209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101857/1000000)⟩, ⟨areaIndex (3,7,8),true,(29123/250000)⟩, ⟨areaIndex (3,4,7),true,(81607/250000)⟩,
   ⟨areaIndex (1,4,7),true,(28197/200000)⟩, ⟨areaIndex (0,4,7),true,(7869/50000)⟩, ⟨areaIndex (3,8,9),true,(60693/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1037/8000)⟩, ⟨areaIndex (1,2,7),true,(121701/1000000)⟩, ⟨areaIndex (2,5,8),false,(585291/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 600, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(179669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 601, 31, 34, 624, 585, 584],⟨areaIndex (1,8,9),false,(723289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 602, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(97037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 609, 40, 647, 64, 644],⟨areaIndex (0,1,7),true,(120721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 610, 612, 614, 28, 50],⟨areaIndex (3,7,9),true,(72217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 611, 21, 603],⟨areaIndex (3,5,7),false,(92333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[585, 3, 604, 606, 642, 13, 8],⟨areaIndex (0,7,8),true,(54429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[586, 4, 605, 607, 617, 70, 207],⟨areaIndex (2,8,9),true,(142139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 603, 16, 608, 56, 641, 65],⟨areaIndex (0,5,8),true,(17667/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 604, 17, 609, 46, 617, 240],⟨areaIndex (2,7,8),true,(12921/125000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [210, 25] ⟨areaIndex (2,4,9),true,(196347/1000000)⟩, .regular ⟨.polynomial 29,[626, 14],⟨areaIndex (1,3,4),true,(701707/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(701707/1000000)⟩, ⟨areaIndex (2,4,9),true,(196347/1000000)⟩, ⟨areaIndex (2,7,8),true,(12921/125000)⟩,
   ⟨areaIndex (0,5,8),true,(17667/125000)⟩, ⟨areaIndex (2,8,9),true,(142139/1000000)⟩, ⟨areaIndex (0,7,8),true,(54429/500000)⟩,
   ⟨areaIndex (3,5,7),false,(92333/200000)⟩, ⟨areaIndex (3,7,9),true,(72217/500000)⟩, ⟨areaIndex (0,1,7),true,(120721/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97037/1000000)⟩, ⟨areaIndex (1,8,9),false,(723289/1000000)⟩, ⟨areaIndex (1,4,8),true,(179669/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 30,[8, 648, 633],⟨areaIndex (0,1,3),true,(306721/1000000)⟩⟩, .regular ⟨.polynomial 31,[652, 20, 621],⟨areaIndex (0,2,4),true,(17169/50000)⟩⟩,
   .regular ⟨.polynomial 32,[650, 642, 9],⟨areaIndex (0,3,9),true,(165217/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 643, 47],⟨areaIndex (0,4,9),true,(108363/250000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 644, 610],⟨areaIndex (0,5,9),true,(314209/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 625],⟨areaIndex (1,2,4),true,(177843/500000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 633, 8],⟨areaIndex (1,2,8),true,(318069/1000000)⟩⟩, .regular ⟨.polynomial 38,[640, 634, 23],⟨areaIndex (1,3,8),true,(75623/250000)⟩⟩,
   .regular ⟨.polynomial 40,[628, 626, 33],⟨areaIndex (2,4,5),true,(10077/31250)⟩⟩, .regular ⟨.polynomial 65,[627, 11, 33],⟨areaIndex (2,5,8),true,(320843/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[622, 620, 19],⟨areaIndex (3,4,5),true,(283037/1000000)⟩⟩, .regular ⟨.polynomial 42,[623, 31, 618],⟨areaIndex (3,4,9),true,(153693/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(153693/500000)⟩, ⟨areaIndex (3,4,5),true,(283037/1000000)⟩, ⟨areaIndex (2,5,8),true,(320843/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(10077/31250)⟩, ⟨areaIndex (1,3,8),true,(75623/250000)⟩, ⟨areaIndex (1,2,8),true,(318069/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(177843/500000)⟩, ⟨areaIndex (0,5,9),true,(314209/1000000)⟩, ⟨areaIndex (0,4,9),true,(108363/250000)⟩,
   ⟨areaIndex (0,3,9),true,(165217/500000)⟩, ⟨areaIndex (0,2,4),true,(17169/50000)⟩, ⟨areaIndex (0,1,3),true,(306721/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 43,[668, 657, 665, 10, 46],⟨areaIndex (0,2,5),true,(34011/250000)⟩⟩, .regular ⟨.polynomial 44,[12, 658, 666, 54, 47],⟨areaIndex (0,3,5),true,(21079/100000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 641, 647, 25, 26],⟨areaIndex (1,4,7),true,(141027/1000000)⟩⟩, .regular ⟨.polynomial 66,[1, 3, 12, 4, 50],⟨areaIndex (3,5,9),true,(228361/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[45, 4, 16, 638, 42],⟨areaIndex (1,3,9),true,(158611/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 629, 50],⟨areaIndex (3,8,9),true,(30353/250000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 663, 18, 53],⟨areaIndex (1,4,5),true,(140129/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 631, 19, 61, 45],⟨areaIndex (1,4,8),true,(22459/125000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 632, 62, 9, 46],⟨areaIndex (4,5,8),true,(97041/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 29, 666, 654, 7, 6, 56],⟨areaIndex (1,5,7),true,(104639/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 44, 23, 655, 644, 7, 48],⟨areaIndex (1,7,9),true,(101521/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 266, 11, 45, 6, 643, 618],⟨areaIndex (2,3,7),true,(146423/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(146423/1000000)⟩, ⟨areaIndex (1,7,9),true,(101521/1000000)⟩, ⟨areaIndex (1,5,7),true,(104639/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97041/1000000)⟩, ⟨areaIndex (1,4,8),true,(22459/125000)⟩, ⟨areaIndex (1,4,5),true,(140129/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(30353/250000)⟩, ⟨areaIndex (1,3,9),true,(158611/1000000)⟩, ⟨areaIndex (3,5,9),true,(228361/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141027/1000000)⟩, ⟨areaIndex (0,3,5),true,(21079/100000)⟩, ⟨areaIndex (0,2,5),true,(34011/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 47,[5, 672, 669, 657, 677, 41, 30],⟨areaIndex (0,1,4),true,(112719/1000000)⟩⟩, .regular ⟨.polynomial 48,[670, 7, 20, 637, 21, 635, 56],⟨areaIndex (0,3,8),true,(70553/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 8, 238, 638, 27, 636, 57],⟨areaIndex (2,3,8),true,(148661/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 634, 22, 639, 24, 6, 57],⟨areaIndex (0,4,8),true,(33867/250000)⟩⟩,
   .regular ⟨.polynomial 51,[651, 635, 240, 640, 650, 7, 58],⟨areaIndex (2,4,8),true,(31589/250000)⟩⟩, .regular ⟨.polynomial 54,[51, 14, 649],⟨areaIndex (1,2,4),true,(22233/62500)⟩⟩,
   .regular ⟨.polynomial 63,[657, 7, 51],⟨areaIndex (1,8,9),true,(162073/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 2, 643],⟨areaIndex (2,3,4),true,(368017/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[644, 642, 11],⟨areaIndex (3,4,5),true,(283041/1000000)⟩⟩, .regular ⟨.polynomial 18,[645, 15, 640],⟨areaIndex (3,4,9),true,(76853/250000)⟩⟩,
   .regular ⟨.polynomial 19,[33],⟨areaIndex (0,3,4),false,(693279/1000000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (1,3,4),false,(887281/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(887281/1000000)⟩, ⟨areaIndex (0,3,4),false,(693279/1000000)⟩, ⟨areaIndex (3,4,9),true,(76853/250000)⟩,
   ⟨areaIndex (3,4,5),true,(283041/1000000)⟩, ⟨areaIndex (2,3,4),true,(368017/1000000)⟩, ⟨areaIndex (1,8,9),true,(162073/500000)⟩,
   ⟨areaIndex (1,2,4),true,(22233/62500)⟩, ⟨areaIndex (2,4,8),true,(31589/250000)⟩, ⟨areaIndex (0,4,8),true,(33867/250000)⟩,
   ⟨areaIndex (2,3,8),true,(148661/1000000)⟩, ⟨areaIndex (0,3,8),true,(70553/500000)⟩, ⟨areaIndex (0,1,4),true,(112719/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(22909/40000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(74637/125000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 50] ⟨areaIndex (1,2,3),true,(34339/250000)⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,5),false,(716959/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(631983/1000000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(21173/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[647, 18, 690, 693, 687, 33, 9],⟨areaIndex (4,5,7),true,(68233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[648, 19, 691, 694, 46, 33, 653],⟨areaIndex (5,7,8),true,(124493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[9, 656, 16, 18, 31, 4, 3],⟨areaIndex (2,5,8),false,(292619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[58, 66, 685, 50, 701, 38, 680],⟨areaIndex (1,2,7),true,(121703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[645, 666, 31, 0, 15, 50, 653],⟨areaIndex (7,8,9),true,(129637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[11, 659, 27, 39, 30, 13],⟨areaIndex (3,8,9),true,(121427/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(121427/1000000)⟩, ⟨areaIndex (7,8,9),true,(129637/1000000)⟩, ⟨areaIndex (1,2,7),true,(121703/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(292619/500000)⟩, ⟨areaIndex (5,7,8),true,(124493/1000000)⟩, ⟨areaIndex (4,5,7),true,(68233/500000)⟩,
   ⟨areaIndex (2,3,4),false,(21173/31250)⟩, ⟨areaIndex (2,4,5),false,(631983/1000000)⟩, ⟨areaIndex (2,3,5),false,(716959/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(34339/250000)⟩, ⟨areaIndex (3,5,9),false,(74637/125000)⟩, ⟨areaIndex (4,5,9),false,(22909/40000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[642, 654, 25, 26, 48, 15, 14],⟨areaIndex (3,4,7),true,(81613/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[643, 655, 26, 27, 41, 659, 1],⟨areaIndex (3,7,8),true,(116499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[644, 656, 27, 28, 30, 29, 657],⟨areaIndex (4,7,8),true,(101863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[61, 4, 28, 678, 704, 54, 46],⟨areaIndex (0,5,7),true,(128227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 664, 23, 25, 13, 16],⟨areaIndex (1,3,8),false,(290583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 665, 24, 26, 23, 53],⟨areaIndex (1,4,8),true,(179691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[12, 666, 25, 27, 45, 21],⟨areaIndex (4,5,8),true,(97047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 12, 673, 675, 677, 21, 39],⟨areaIndex (3,7,9),true,(144471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 12, 58, 674, 16, 666],⟨areaIndex (3,5,7),false,(28851/62500)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [269, 16] ⟨areaIndex (2,4,9),true,(196361/1000000)⟩,
   .regular ⟨.polynomial 29,[685, 7],⟨areaIndex (1,3,4),true,(701713/1000000)⟩⟩, .regular ⟨.polynomial 32,[707, 699, 3],⟨areaIndex (0,3,9),true,(330471/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330471/1000000)⟩, ⟨areaIndex (1,3,4),true,(701713/1000000)⟩, ⟨areaIndex (2,4,9),true,(196361/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(28851/62500)⟩, ⟨areaIndex (3,7,9),true,(144471/1000000)⟩, ⟨areaIndex (4,5,8),true,(97047/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(179691/1000000)⟩, ⟨areaIndex (1,3,8),false,(290583/500000)⟩, ⟨areaIndex (0,5,7),true,(128227/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101863/1000000)⟩, ⟨areaIndex (3,7,8),true,(116499/1000000)⟩, ⟨areaIndex (3,4,7),true,(81613/250000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 34,[8, 700, 666],⟨areaIndex (0,5,9),true,(314227/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 46, 681],⟨areaIndex (1,2,4),true,(35573/100000)⟩⟩,
   .regular ⟨.polynomial 38,[695, 689, 12],⟨areaIndex (1,3,8),true,(302499/1000000)⟩⟩, .regular ⟨.polynomial 40,[683, 681, 20],⟨areaIndex (2,4,5),true,(161233/500000)⟩⟩,
   .regular ⟨.polynomial 56,[676, 674, 9],⟨areaIndex (3,4,5),true,(283047/1000000)⟩⟩, .regular ⟨.polynomial 42,[677, 17, 672],⟨areaIndex (3,4,9),true,(307427/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 693, 699, 12, 13],⟨areaIndex (1,4,7),true,(28209/200000)⟩⟩, .regular ⟨.polynomial 3,[28, 1, 8, 689, 25],⟨areaIndex (1,3,9),true,(79321/500000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 2, 0, 680, 32],⟨areaIndex (3,8,9),true,(60719/500000)⟩⟩, .regular ⟨.polynomial 6,[44, 4, 714, 10, 34],⟨areaIndex (1,4,5),true,(140151/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 682, 11, 41, 28],⟨areaIndex (1,4,8),true,(179693/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 683, 42, 6, 29],⟨areaIndex (4,5,8),true,(12131/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12131/125000)⟩, ⟨areaIndex (1,4,8),true,(179693/1000000)⟩, ⟨areaIndex (1,4,5),true,(140151/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60719/500000)⟩, ⟨areaIndex (1,3,9),true,(79321/500000)⟩, ⟨areaIndex (1,4,7),true,(28209/200000)⟩,
   ⟨areaIndex (3,4,9),true,(307427/1000000)⟩, ⟨areaIndex (3,4,5),true,(283047/1000000)⟩, ⟨areaIndex (2,4,5),true,(161233/500000)⟩,
   ⟨areaIndex (1,3,8),true,(302499/1000000)⟩, ⟨areaIndex (1,2,4),true,(35573/100000)⟩, ⟨areaIndex (0,5,9),true,(314227/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 60,[8, 6, 14, 7, 30],⟨areaIndex (4,5,9),true,(57087/250000)⟩⟩, .regular ⟨.polynomial 13,[14, 316, 7, 27, 5, 693, 668],⟨areaIndex (2,3,7),true,(73217/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 722, 719, 707, 727, 25, 17],⟨areaIndex (0,1,4),true,(112741/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 6, 287, 687, 17, 685, 38],⟨areaIndex (2,3,8),true,(74347/500000)⟩⟩,
   .regular ⟨.polynomial 51,[699, 683, 288, 688, 698, 4, 38],⟨areaIndex (2,4,8),true,(63181/500000)⟩⟩, .regular ⟨.polynomial 54,[31, 10, 697],⟨areaIndex (1,2,4),true,(88937/250000)⟩⟩,
   .regular ⟨.polynomial 18,[690, 9, 685],⟨areaIndex (3,4,9),true,(153719/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,3,4),false,(887259/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (3,4,9),false,(651789/1000000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (2,3,4),false,(338767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[2, 694, 11, 19, 14, 3],⟨areaIndex (3,8,9),true,(24289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[1, 695, 6, 7, 5, 24],⟨areaIndex (1,4,8),true,(89851/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(89851/500000)⟩, ⟨areaIndex (3,8,9),true,(24289/200000)⟩, ⟨areaIndex (2,3,4),false,(338767/500000)⟩,
   ⟨areaIndex (3,4,9),false,(651789/1000000)⟩, ⟨areaIndex (1,3,4),false,(887259/1000000)⟩, ⟨areaIndex (3,4,9),true,(153719/500000)⟩,
   ⟨areaIndex (1,2,4),true,(88937/250000)⟩, ⟨areaIndex (2,4,8),true,(63181/500000)⟩, ⟨areaIndex (2,3,8),true,(74347/500000)⟩,
   ⟨areaIndex (0,1,4),true,(112741/1000000)⟩, ⟨areaIndex (2,3,7),true,(73217/500000)⟩, ⟨areaIndex (4,5,9),true,(57087/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[3, 691, 1, 696, 10, 704, 327],⟨areaIndex (2,7,8),true,(827/8000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(827/8000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330471/1000000)⟩, ⟨areaIndex (0,5,9),true,(314227/1000000)⟩, ⟨areaIndex (1,2,4),true,(88937/250000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(701713/1000000)⟩, ⟨areaIndex (1,4,8),true,(89851/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(827/8000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage0
