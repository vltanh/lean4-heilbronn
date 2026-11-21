module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((132513/1000000),(78551/200000)), ((804441/1000000),(1)), ((118337/1000000),(608197/1000000)), ((71331/500000),(380137/500000)), ((181947/250000),(439509/500000)), ((81109/250000),(68031/100000)), ((103551/500000),(628923/1000000)), ((62711/200000),(79783/100000)), ((436289/500000),(1)), ((119863/1000000),(236433/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,6,9) false, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (4,6,7) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(12250866633/20000000000)⟩, ⟨areaIndex (2,4,7),false,(3461799617/6250000000)⟩,
   ⟨areaIndex (2,4,5),false,(244174270749/500000000000)⟩, ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩, ⟨areaIndex (2,3,4),false,(101431673/125000000)⟩,
   ⟨areaIndex (1,4,7),false,(95577784419/125000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(439025828051/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(553538402451/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(746547683517/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(69135641487/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(407854722213/500000000000)⟩,
   ⟨areaIndex (0,2,7),false,(599438919453/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(78551/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(63634249369/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(7265262631/10000000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(2776117743/25000000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(51137367037/500000000000)⟩, ⟨areaIndex (0,2,7),true,(9120717861/40000000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(9544613699/20000000000)⟩, ⟨areaIndex (0,1,9),true,(52294908407/500000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(54454742967/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (12250866633/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (3461799617/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (244174270749/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37265707/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (101431673/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (95577784419/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (439025828051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (553538402451/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (746547683517/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (69135641487/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (407854722213/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (599438919453/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (411492664307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844250376029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (63634249369/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (7265262631/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (2776117743/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (51137367037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (9120717861/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (9544613699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (52294908407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (54454742967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,4,5,6,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,6,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 2 4 5 6

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 2 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 2 3 5 6

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 3 0 4 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 3 1 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 5 0 3 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 6 0 4 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 8 0 4 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 7 0 1 2 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 7 0 1 3 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 6 0 4 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 0 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 8 0 4 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,2,4)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,6,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,4,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,5,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[(0,5,7),(0,4,7)]), ((897/1000),[(0,5,7)]), ((897/1000),[(0,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 7) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (2,3,6) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 6 1 2 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 6 1 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 4 7 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,8,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 4 2 5 6 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 4 2 5 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 56, 46],⟨areaIndex (1,2,3),true,(74261/250000)⟩⟩, .regular ⟨.polynomial 0,[13, 57, 47],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 1,[6, 48, 43],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 2,[85, 67, 82, 77, 25],⟨areaIndex (0,1,7),true,(6907/62500)⟩⟩,
   .regular ⟨.polynomial 3,[80, 71, 79, 75, 24],⟨areaIndex (0,2,6),true,(133533/1000000)⟩⟩, .regular ⟨.polynomial 4,[80, 69, 26, 22, 21],⟨areaIndex (0,2,5),true,(367589/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[74, 68, 73, 70, 22],⟨areaIndex (0,5,6),true,(98039/1000000)⟩⟩, .regular ⟨.polynomial 6,[82, 47, 1, 50, 10],⟨areaIndex (0,2,8),true,(101083/500000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 47, 53, 52, 12],⟨areaIndex (2,4,9),true,(30407/200000)⟩⟩, .regular ⟨.polynomial 8,[67, 55, 65, 58, 21],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 56, 66, 58, 22],⟨areaIndex (3,5,7),true,(95179/500000)⟩⟩, .regular ⟨.polynomial 10,[86, 39, 77, 2, 26],⟨areaIndex (2,4,7),true,(193213/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(193213/1000000)⟩, ⟨areaIndex (3,5,7),true,(95179/500000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30407/200000)⟩, ⟨areaIndex (0,2,8),true,(101083/500000)⟩, ⟨areaIndex (0,5,6),true,(98039/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(367589/1000000)⟩, ⟨areaIndex (0,2,6),true,(133533/1000000)⟩, ⟨areaIndex (0,1,7),true,(6907/62500)⟩,
   ⟨areaIndex (3,5,7),false,(559643/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,2,3),true,(74261/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[80, 2, 78, 48, 32],⟨areaIndex (4,5,7),true,(5921/62500)⟩⟩, .regular ⟨.polynomial 12,[7, 39, 76, 53, 14],⟨areaIndex (0,5,8),true,(20147/125000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 40, 77, 41, 28],⟨areaIndex (5,6,9),true,(13307/100000)⟩⟩, .regular ⟨.polynomial 14,[76, 41, 65, 55, 16],⟨areaIndex (1,5,8),true,(73863/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 6, 82, 72, 22],⟨areaIndex (0,3,7),true,(52101/500000)⟩⟩, .regular ⟨.polynomial 16,[0, 5, 83, 63, 38],⟨areaIndex (3,4,7),true,(141257/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 46, 84, 55, 20],⟨areaIndex (0,7,9),true,(15481/100000)⟩⟩, .regular ⟨.polynomial 18,[83, 47, 0, 6, 35],⟨areaIndex (5,7,9),true,(106099/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[76, 61, 71, 66, 17],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩, .regular ⟨.polynomial 20,[65, 92, 51, 97, 63, 93, 40],⟨areaIndex (2,4,6),true,(153239/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 91, 48, 98, 61, 92, 41],⟨areaIndex (2,8,9),true,(27347/250000)⟩⟩, .regular ⟨.polynomial 22,[71, 90, 65, 95, 70, 91, 46],⟨areaIndex (3,5,6),true,(23547/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(23547/125000)⟩, ⟨areaIndex (2,8,9),true,(27347/250000)⟩, ⟨areaIndex (2,4,6),true,(153239/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16169/100000)⟩, ⟨areaIndex (5,7,9),true,(106099/1000000)⟩, ⟨areaIndex (0,7,9),true,(15481/100000)⟩,
   ⟨areaIndex (3,4,7),true,(141257/1000000)⟩, ⟨areaIndex (0,3,7),true,(52101/500000)⟩, ⟨areaIndex (1,5,8),true,(73863/500000)⟩,
   ⟨areaIndex (5,6,9),true,(13307/100000)⟩, ⟨areaIndex (0,5,8),true,(20147/125000)⟩, ⟨areaIndex (4,5,7),true,(5921/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[90, 69, 52, 100, 89, 70, 29],⟨areaIndex (0,7,9),true,(53443/250000)⟩⟩, .regular ⟨.polynomial 24,[76, 70, 5, 24, 75, 71, 29],⟨areaIndex (1,7,9),true,(172383/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[96, 65, 57, 20, 95, 66, 30],⟨areaIndex (0,8,9),true,(165783/1000000)⟩⟩, .regular ⟨.polynomial 26,[93, 65, 55, 22, 2, 5, 42],⟨areaIndex (2,6,7),true,(124661/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 5, 56, 20, 3, 71, 43],⟨areaIndex (2,7,8),true,(32551/250000)⟩⟩, .regular ⟨.polynomial 28,[111, 11, 104, 85, 109, 75, 40],⟨areaIndex (0,3,7),true,(113171/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[111, 58, 85, 96, 107, 12, 36],⟨areaIndex (0,3,9),true,(146691/500000)⟩⟩, .regular ⟨.polynomial 30,[97, 16, 59, 24, 6, 61, 46],⟨areaIndex (5,6,7),true,(1103/8000)⟩⟩,
   .regular ⟨.polynomial 31,[104, 58, 67, 18, 1, 61, 47],⟨areaIndex (3,5,8),true,(4857/31250)⟩⟩, .regular ⟨.polynomial 32,[99, 59, 61, 19, 8, 62, 48],⟨areaIndex (5,7,8),true,(2259/20000)⟩⟩,
   .regular ⟨.polynomial 33,[70, 71, 78, 66, 82, 62, 39],⟨areaIndex (5,7,9),true,(122173/1000000)⟩⟩, .regular ⟨.polynomial 34,[117, 60, 110],⟨areaIndex (1,2,4),true,(78849/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(78849/200000)⟩, ⟨areaIndex (5,7,9),true,(122173/1000000)⟩, ⟨areaIndex (5,7,8),true,(2259/20000)⟩,
   ⟨areaIndex (3,5,8),true,(4857/31250)⟩, ⟨areaIndex (5,6,7),true,(1103/8000)⟩, ⟨areaIndex (0,3,9),true,(146691/500000)⟩,
   ⟨areaIndex (0,3,7),true,(113171/1000000)⟩, ⟨areaIndex (2,7,8),true,(32551/250000)⟩, ⟨areaIndex (2,6,7),true,(124661/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(165783/1000000)⟩, ⟨areaIndex (1,7,9),true,(172383/1000000)⟩, ⟨areaIndex (0,7,9),true,(53443/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[6, 11, 68],⟨areaIndex (0,3,9),true,(419943/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 93, 83],⟨areaIndex (1,2,3),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 37,[94, 12, 70],⟨areaIndex (1,3,9),true,(358383/1000000)⟩⟩, .regular ⟨.polynomial 38,[85, 11, 73],⟨areaIndex (2,3,6),true,(310661/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[86, 11, 73],⟨areaIndex (2,3,8),true,(79051/250000)⟩⟩, .regular ⟨.polynomial 40,[81, 12, 7],⟨areaIndex (2,5,7),true,(168077/500000)⟩⟩,
   .regular ⟨.polynomial 41,[82, 19, 68],⟨areaIndex (2,5,9),true,(73847/250000)⟩⟩, .regular ⟨.polynomial 42,[25, 75, 71],⟨areaIndex (3,4,9),true,(327257/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 76, 9],⟨areaIndex (3,5,9),true,(405531/1000000)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [109, 61] ⟨areaIndex (0,4,5),true,(116403/1000000)⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (1,2,5),true,(34769/100000)⟩⟩, .regular ⟨.polynomial 46,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(34769/100000)⟩, ⟨areaIndex (0,4,5),true,(116403/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(405531/1000000)⟩, ⟨areaIndex (3,4,9),true,(327257/1000000)⟩, ⟨areaIndex (2,5,9),true,(73847/250000)⟩,
   ⟨areaIndex (2,5,7),true,(168077/500000)⟩, ⟨areaIndex (2,3,8),true,(79051/250000)⟩, ⟨areaIndex (2,3,6),true,(310661/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(358383/1000000)⟩, ⟨areaIndex (1,2,3),true,(34769/100000)⟩, ⟨areaIndex (0,3,9),true,(419943/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[92],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 95, 19, 123, 3, 93, 85],⟨areaIndex (4,5,7),true,(120511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[69, 26, 43, 121, 46, 106, 101],⟨areaIndex (1,6,7),true,(40063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[70, 18, 37, 121, 47, 107, 102],⟨areaIndex (1,7,8),true,(159597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[70, 84, 27, 22, 134, 14, 111],⟨areaIndex (1,2,7),true,(162169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[66, 79, 26, 39, 119, 3, 81],⟨areaIndex (4,7,8),true,(80843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[66, 100, 110, 1, 132, 49, 125],⟨areaIndex (0,6,7),true,(98431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[67, 101, 111, 2, 65, 63],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[68, 102, 112, 3, 9, 8],⟨areaIndex (2,5,7),false,(308661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[69, 103, 113, 4, 111, 101, 93],⟨areaIndex (4,5,7),true,(122517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[2, 26, 7, 110, 117, 15, 95],⟨areaIndex (2,6,9),true,(66067/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 25, 7, 43, 118, 16, 96],⟨areaIndex (2,8,9),true,(65987/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(65987/500000)⟩, ⟨areaIndex (2,6,9),true,(66067/500000)⟩, ⟨areaIndex (4,5,7),true,(122517/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(308661/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (0,6,7),true,(98431/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(80843/500000)⟩, ⟨areaIndex (1,2,7),true,(162169/1000000)⟩, ⟨areaIndex (1,7,8),true,(159597/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(40063/250000)⟩, ⟨areaIndex (4,5,7),true,(120511/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[11, 42, 48, 106, 83, 80],⟨areaIndex (0,4,7),false,(714881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[12, 43, 49, 107, 72, 70],⟨areaIndex (1,4,7),false,(372389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 51, 20, 108, 144, 143, 141],⟨areaIndex (0,1,7),true,(122001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[15, 52, 21, 109, 14, 107],⟨areaIndex (2,4,7),false,(58393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 31, 104, 23, 146, 145, 143],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[68, 94, 105, 108, 87, 82],⟨areaIndex (0,5,8),false,(109243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 32, 37, 106, 19, 117],⟨areaIndex (1,5,8),true,(168167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[67, 95, 99, 49, 29, 31, 126],⟨areaIndex (1,2,7),true,(83749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[68, 96, 100, 50, 116, 112, 25],⟨areaIndex (2,5,7),true,(84487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[69, 97, 101, 51, 29, 47, 10],⟨areaIndex (2,6,7),true,(31777/200000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [27, 73] ⟨areaIndex (2,4,9),true,(183607/1000000)⟩, .regular ⟨.polynomial 49,[104, 37],⟨areaIndex (2,3,5),true,(891/1250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(891/1250)⟩, ⟨areaIndex (2,4,9),true,(183607/1000000)⟩, ⟨areaIndex (2,6,7),true,(31777/200000)⟩,
   ⟨areaIndex (2,5,7),true,(84487/250000)⟩, ⟨areaIndex (1,2,7),true,(83749/500000)⟩, ⟨areaIndex (1,5,8),true,(168167/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(109243/200000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (2,4,7),false,(58393/125000)⟩,
   ⟨areaIndex (0,1,7),true,(122001/1000000)⟩, ⟨areaIndex (1,4,7),false,(372389/500000)⟩, ⟨areaIndex (0,4,7),false,(714881/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[4, 128, 118],⟨areaIndex (1,2,3),true,(176749/500000)⟩⟩, .regular ⟨.polynomial 1,[25, 119, 4],⟨areaIndex (3,5,7),false,(119013/250000)⟩⟩,
   .regular ⟨.polynomial 50,[120, 4, 108],⟨areaIndex (2,3,6),true,(68977/200000)⟩⟩, .regular ⟨.polynomial 51,[115, 15, 101],⟨areaIndex (2,5,9),true,(158987/500000)⟩⟩,
   .regular ⟨.polynomial 4,[151, 140, 97, 93, 15],⟨areaIndex (0,2,5),true,(5998/15625)⟩⟩, .regular ⟨.polynomial 52,[152, 52, 150, 143, 92],⟨areaIndex (0,2,7),true,(249207/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 23, 145, 142, 17],⟨areaIndex (0,5,6),true,(10631/100000)⟩⟩, .regular ⟨.polynomial 53,[161, 8, 154, 138, 90],⟨areaIndex (0,2,9),true,(105193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[155, 120, 3, 123, 83],⟨areaIndex (0,2,8),true,(205267/1000000)⟩⟩, .regular ⟨.polynomial 9,[138, 127, 137, 9, 93],⟨areaIndex (3,5,7),true,(96439/500000)⟩⟩,
   .regular ⟨.polynomial 54,[162, 28, 148, 135, 20],⟨areaIndex (0,4,8),true,(55151/500000)⟩⟩, .regular ⟨.polynomial 10,[158, 111, 149, 12, 98],⟨areaIndex (2,4,7),true,(54527/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(54527/250000)⟩, ⟨areaIndex (0,4,8),true,(55151/500000)⟩, ⟨areaIndex (3,5,7),true,(96439/500000)⟩,
   ⟨areaIndex (0,2,8),true,(205267/1000000)⟩, ⟨areaIndex (0,2,9),true,(105193/1000000)⟩, ⟨areaIndex (0,5,6),true,(10631/100000)⟩,
   ⟨areaIndex (0,2,7),true,(249207/1000000)⟩, ⟨areaIndex (0,2,5),true,(5998/15625)⟩, ⟨areaIndex (2,5,9),true,(158987/500000)⟩,
   ⟨areaIndex (2,3,6),true,(68977/200000)⟩, ⟨areaIndex (3,5,7),false,(119013/250000)⟩, ⟨areaIndex (1,2,3),true,(176749/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[7, 50, 148, 124, 27],⟨areaIndex (0,5,8),true,(174787/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 111, 148, 112, 19],⟨areaIndex (5,6,9),true,(68131/500000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 2, 152, 132, 107],⟨areaIndex (3,4,7),true,(9303/62500)⟩⟩, .regular ⟨.polynomial 18,[151, 115, 62, 29, 26],⟨areaIndex (5,7,9),true,(3173/25000)⟩⟩,
   .regular ⟨.polynomial 19,[144, 19, 139, 134, 14],⟨areaIndex (1,2,7),true,(100799/500000)⟩⟩, .regular ⟨.polynomial 22,[17, 156, 131, 161, 14, 43, 112],⟨areaIndex (3,5,6),true,(207753/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 11, 18, 168, 43, 161, 98],⟨areaIndex (0,2,6),true,(68779/500000)⟩⟩, .regular ⟨.polynomial 57,[46, 169, 141, 162, 52, 12, 99],⟨areaIndex (0,6,9),true,(141749/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[158, 137, 120, 168, 157, 138, 43],⟨areaIndex (0,7,9),true,(240591/1000000)⟩⟩, .regular ⟨.polynomial 24,[144, 138, 5, 20, 143, 139, 45],⟨areaIndex (1,7,9),true,(95893/500000)⟩⟩,
   .regular ⟨.polynomial 58,[160, 18, 122, 17, 1, 138, 109],⟨areaIndex (2,5,7),true,(73511/200000)⟩⟩, .regular ⟨.polynomial 26,[161, 36, 123, 4, 2, 73, 110],⟨areaIndex (2,6,7),true,(160613/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(160613/1000000)⟩, ⟨areaIndex (2,5,7),true,(73511/200000)⟩, ⟨areaIndex (1,7,9),true,(95893/500000)⟩,
   ⟨areaIndex (0,7,9),true,(240591/1000000)⟩, ⟨areaIndex (0,6,9),true,(141749/1000000)⟩, ⟨areaIndex (0,2,6),true,(68779/500000)⟩,
   ⟨areaIndex (3,5,6),true,(207753/1000000)⟩, ⟨areaIndex (1,2,7),true,(100799/500000)⟩, ⟨areaIndex (5,7,9),true,(3173/25000)⟩,
   ⟨areaIndex (3,4,7),true,(9303/62500)⟩, ⟨areaIndex (5,6,9),true,(68131/500000)⟩, ⟨areaIndex (0,5,8),true,(174787/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[162, 36, 124, 15, 3, 139, 111],⟨areaIndex (2,7,8),true,(6047/40000)⟩⟩, .regular ⟨.polynomial 28,[179, 10, 172, 153, 177, 143, 108],⟨areaIndex (0,3,7),true,(114081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 12, 126, 19, 5, 128, 113],⟨areaIndex (5,6,7),true,(144099/1000000)⟩⟩, .regular ⟨.polynomial 31,[171, 125, 55, 14, 62, 128, 114],⟨areaIndex (3,5,8),true,(36539/200000)⟩⟩,
   .regular ⟨.polynomial 32,[166, 126, 128, 15, 7, 129, 115],⟨areaIndex (5,7,8),true,(58611/500000)⟩⟩, .regular ⟨.polynomial 33,[137, 138, 145, 133, 29, 129, 52],⟨areaIndex (5,7,9),true,(5597/40000)⟩⟩,
   .regular ⟨.polynomial 59,[125, 168, 38],⟨areaIndex (0,2,7),false,(59613/100000)⟩⟩, .regular ⟨.polynomial 35,[5, 10, 135],⟨areaIndex (0,3,9),true,(55959/125000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 160, 150],⟨areaIndex (1,2,3),true,(193799/500000)⟩⟩, .regular ⟨.polynomial 60,[151, 21, 18],⟨areaIndex (2,3,4),true,(114989/250000)⟩⟩,
   .regular ⟨.polynomial 61,[58, 152, 11],⟨areaIndex (3,5,7),false,(89289/200000)⟩⟩, .regular ⟨.polynomial 38,[153, 11, 141],⟨areaIndex (2,3,6),true,(346613/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(346613/1000000)⟩, ⟨areaIndex (3,5,7),false,(89289/200000)⟩, ⟨areaIndex (2,3,4),true,(114989/250000)⟩,
   ⟨areaIndex (1,2,3),true,(193799/500000)⟩, ⟨areaIndex (0,3,9),true,(55959/125000)⟩, ⟨areaIndex (0,2,7),false,(59613/100000)⟩,
   ⟨areaIndex (5,7,9),true,(5597/40000)⟩, ⟨areaIndex (5,7,8),true,(58611/500000)⟩, ⟨areaIndex (3,5,8),true,(36539/200000)⟩,
   ⟨areaIndex (5,6,7),true,(144099/1000000)⟩, ⟨areaIndex (0,3,7),true,(114081/1000000)⟩, ⟨areaIndex (2,7,8),true,(6047/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[21, 140, 136],⟨areaIndex (3,4,9),true,(5232/15625)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [173, 48] ⟨areaIndex (0,4,5),true,(140903/1000000)⟩,
   .regular ⟨.polynomial 45,[5],⟨areaIndex (1,2,5),true,(193799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[135, 157, 13, 33, 1, 155, 147],⟨areaIndex (4,5,7),true,(12341/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[135, 155, 29, 31, 19, 149, 140],⟨areaIndex (7,8,9),true,(54839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[132, 23, 34, 184, 50, 169, 164],⟨areaIndex (1,6,7),true,(3267/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 14, 29, 184, 51, 170, 165],⟨areaIndex (1,7,8),true,(40631/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[127, 161, 171, 26, 4, 67],⟨areaIndex (2,5,7),false,(305987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[123, 148, 22, 172, 194, 187, 24],⟨areaIndex (0,6,7),true,(1243/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[61, 18, 3, 169, 176, 41, 154],⟨areaIndex (2,6,9),true,(68671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[62, 17, 3, 51, 177, 42, 155],⟨areaIndex (2,8,9),true,(68559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[70, 32, 35, 165, 142, 139],⟨areaIndex (0,4,7),false,(71463/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(71463/100000)⟩, ⟨areaIndex (2,8,9),true,(68559/500000)⟩, ⟨areaIndex (2,6,9),true,(68671/500000)⟩,
   ⟨areaIndex (0,6,7),true,(1243/12500)⟩, ⟨areaIndex (2,5,7),false,(305987/500000)⟩, ⟨areaIndex (1,7,8),true,(40631/250000)⟩,
   ⟨areaIndex (1,6,7),true,(3267/20000)⟩, ⟨areaIndex (7,8,9),true,(54839/500000)⟩, ⟨areaIndex (4,5,7),true,(12341/100000)⟩,
   ⟨areaIndex (1,2,5),true,(193799/500000)⟩, ⟨areaIndex (0,4,5),true,(140903/1000000)⟩, ⟨areaIndex (3,4,9),true,(5232/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[72, 38, 25, 166, 202, 201, 199],⟨areaIndex (0,1,7),true,(12471/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[73, 39, 26, 167, 143, 140],⟨areaIndex (0,5,7),false,(767727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[74, 40, 27, 168, 73, 166],⟨areaIndex (2,4,7),false,(23257/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 22, 26, 163, 12, 174],⟨areaIndex (1,5,8),true,(44927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[124, 152, 156, 37, 16, 102, 6],⟨areaIndex (2,6,7),true,(33503/200000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [49, 128] ⟨areaIndex (2,4,9),true,(98823/500000)⟩,
   .regular ⟨.polynomial 49,[159, 25],⟨areaIndex (2,3,5),true,(44817/62500)⟩⟩, .regular ⟨.polynomial 50,[173, 2, 161],⟨areaIndex (2,3,6),true,(70703/200000)⟩⟩,
   .regular ⟨.polynomial 51,[168, 9, 154],⟨areaIndex (2,5,9),true,(161559/500000)⟩⟩, .regular ⟨.polynomial 62,[162, 161, 16],⟨areaIndex (3,8,9),true,(147839/500000)⟩⟩,
   .regular ⟨.polynomial 4,[205, 194, 27, 147, 10],⟨areaIndex (0,2,5),true,(385607/1000000)⟩⟩, .regular ⟨.polynomial 52,[206, 38, 51, 197, 146],⟨areaIndex (0,2,7),true,(54531/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54531/200000)⟩, ⟨areaIndex (0,2,5),true,(385607/1000000)⟩, ⟨areaIndex (3,8,9),true,(147839/500000)⟩,
   ⟨areaIndex (2,5,9),true,(161559/500000)⟩, ⟨areaIndex (2,3,6),true,(70703/200000)⟩, ⟨areaIndex (2,3,5),true,(44817/62500)⟩,
   ⟨areaIndex (2,4,9),true,(98823/500000)⟩, ⟨areaIndex (2,6,7),true,(33503/200000)⟩, ⟨areaIndex (1,5,8),true,(44927/250000)⟩,
   ⟨areaIndex (2,4,7),false,(23257/50000)⟩, ⟨areaIndex (0,5,7),false,(767727/1000000)⟩, ⟨areaIndex (0,1,7),true,(12471/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[22, 15, 199, 196, 12],⟨areaIndex (0,5,6),true,(109921/1000000)⟩⟩, .regular ⟨.polynomial 53,[215, 7, 208, 192, 144],⟨areaIndex (0,2,9),true,(171/1600)⟩⟩,
   .regular ⟨.polynomial 6,[209, 174, 3, 177, 137],⟨areaIndex (0,2,8),true,(205597/1000000)⟩⟩, .regular ⟨.polynomial 63,[29, 177, 7, 179, 87],⟨areaIndex (2,4,6),true,(31181/200000)⟩⟩,
   .regular ⟨.polynomial 10,[211, 164, 202, 10, 151],⟨areaIndex (2,4,7),true,(114589/500000)⟩⟩, .regular ⟨.polynomial 64,[216, 25, 27, 188, 15],⟨areaIndex (1,4,5),true,(142321/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 37, 202, 178, 22],⟨areaIndex (0,5,8),true,(179327/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 2, 205, 185, 36],⟨areaIndex (3,4,7),true,(1217/8000)⟩⟩,
   .regular ⟨.polynomial 19,[196, 45, 191, 186, 33],⟨areaIndex (1,2,7),true,(110567/500000)⟩⟩, .regular ⟨.polynomial 19,[197, 46, 192, 187, 139],⟨areaIndex (3,5,7),true,(194339/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 209, 184, 214, 14, 32, 165],⟨areaIndex (3,5,6),true,(10999/50000)⟩⟩, .regular ⟨.polynomial 65,[185, 209, 18, 33, 48, 210, 166],⟨areaIndex (5,6,7),true,(148639/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(148639/1000000)⟩, ⟨areaIndex (3,5,6),true,(10999/50000)⟩, ⟨areaIndex (3,5,7),true,(194339/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(110567/500000)⟩, ⟨areaIndex (3,4,7),true,(1217/8000)⟩, ⟨areaIndex (0,5,8),true,(179327/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(142321/1000000)⟩, ⟨areaIndex (2,4,7),true,(114589/500000)⟩, ⟨areaIndex (2,4,6),true,(31181/200000)⟩,
   ⟨areaIndex (0,2,8),true,(205597/1000000)⟩, ⟨areaIndex (0,2,9),true,(171/1600)⟩, ⟨areaIndex (0,5,6),true,(109921/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 66,[42, 219, 181, 34, 15, 210, 159],⟨areaIndex (2,5,7),true,(95001/250000)⟩⟩, .regular ⟨.polynomial 56,[40, 12, 18, 223, 34, 216, 153],⟨areaIndex (0,2,6),true,(73391/500000)⟩⟩,
   .regular ⟨.polynomial 25,[216, 17, 16, 15, 42, 186, 98],⟨areaIndex (0,8,9),true,(204739/1000000)⟩⟩, .regular ⟨.polynomial 27,[213, 28, 175, 12, 54, 190, 162],⟨areaIndex (2,7,8),true,(77633/500000)⟩⟩,
   .regular ⟨.polynomial 28,[230, 8, 223, 204, 228, 194, 159],⟨areaIndex (0,3,7),true,(114473/1000000)⟩⟩, .regular ⟨.polynomial 31,[221, 175, 40, 10, 45, 178, 164],⟨areaIndex (3,5,8),true,(9443/50000)⟩⟩,
   .regular ⟨.polynomial 32,[216, 176, 178, 11, 57, 179, 165],⟨areaIndex (5,7,8),true,(58851/500000)⟩⟩, .regular ⟨.polynomial 33,[187, 188, 195, 183, 24, 179, 102],⟨areaIndex (5,7,9),true,(35119/250000)⟩⟩,
   .regular ⟨.polynomial 67,[20, 3, 198],⟨areaIndex (0,2,3),true,(7502/15625)⟩⟩, .regular ⟨.polynomial 59,[176, 219, 30],⟨areaIndex (0,2,7),false,(297063/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 61, 186],⟨areaIndex (0,3,9),true,(7001/15625)⟩⟩, .regular ⟨.polynomial 36,[14, 211, 201],⟨areaIndex (1,2,3),true,(203567/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(203567/500000)⟩, ⟨areaIndex (0,3,9),true,(7001/15625)⟩, ⟨areaIndex (0,2,7),false,(297063/500000)⟩,
   ⟨areaIndex (0,2,3),true,(7502/15625)⟩, ⟨areaIndex (5,7,9),true,(35119/250000)⟩, ⟨areaIndex (5,7,8),true,(58851/500000)⟩,
   ⟨areaIndex (3,5,8),true,(9443/50000)⟩, ⟨areaIndex (0,3,7),true,(114473/1000000)⟩, ⟨areaIndex (2,7,8),true,(77633/500000)⟩,
   ⟨areaIndex (0,8,9),true,(204739/1000000)⟩, ⟨areaIndex (0,2,6),true,(73391/500000)⟩, ⟨areaIndex (2,5,7),true,(95001/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 60,[202, 19, 16],⟨areaIndex (2,3,4),true,(474303/1000000)⟩⟩, .regular ⟨.polynomial 61,[109, 203, 12],⟨areaIndex (3,5,7),false,(108499/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 190, 186],⟨areaIndex (3,4,9),true,(541/1600)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [223, 39] ⟨areaIndex (0,4,5),true,(141097/1000000)⟩,
   .regular ⟨.polynomial 45,[4],⟨areaIndex (1,2,5),true,(203567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[185, 207, 12, 29, 1, 205, 197],⟨areaIndex (4,5,7),true,(61759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[181, 19, 29, 233, 41, 218, 213],⟨areaIndex (1,6,7),true,(16443/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[182, 13, 24, 233, 42, 219, 214],⟨areaIndex (1,7,8),true,(163309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[177, 190, 17, 25, 230, 2, 192],⟨areaIndex (4,7,8),true,(40901/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[177, 211, 221, 24, 243, 19, 236],⟨areaIndex (0,6,7),true,(100207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[178, 212, 222, 25, 5, 118],⟨areaIndex (2,5,7),false,(152339/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[179, 213, 223, 26, 29, 211, 203],⟨areaIndex (4,5,7),true,(62267/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62267/500000)⟩, ⟨areaIndex (2,5,7),false,(152339/250000)⟩, ⟨areaIndex (0,6,7),true,(100207/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(40901/250000)⟩, ⟨areaIndex (1,7,8),true,(163309/1000000)⟩, ⟨areaIndex (1,6,7),true,(16443/100000)⟩,
   ⟨areaIndex (4,5,7),true,(61759/500000)⟩, ⟨areaIndex (1,2,5),true,(203567/500000)⟩, ⟨areaIndex (0,4,5),true,(141097/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(541/1600)⟩, ⟨areaIndex (3,5,7),false,(108499/250000)⟩, ⟨areaIndex (2,3,4),true,(474303/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[112, 24, 5, 220, 227, 39, 205],⟨areaIndex (2,6,9),true,(4333/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[113, 18, 5, 45, 228, 40, 206],⟨areaIndex (2,8,9),true,(17293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[121, 30, 33, 216, 193, 190],⟨areaIndex (0,4,7),false,(357259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[122, 31, 34, 217, 182, 180],⟨areaIndex (1,4,7),false,(371619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[124, 30, 27, 218, 254, 253, 251],⟨areaIndex (0,1,7),true,(15723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[125, 31, 28, 219, 195, 192],⟨areaIndex (0,5,7),false,(767559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[126, 32, 29, 220, 125, 218],⟨areaIndex (2,4,7),false,(463979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 24, 27, 215, 14, 226],⟨areaIndex (1,5,8),true,(184559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[176, 204, 208, 36, 48, 40, 7],⟨areaIndex (2,6,7),true,(169759/1000000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [48, 180] ⟨areaIndex (2,4,9),true,(200843/1000000)⟩,
   .regular ⟨.polynomial 49,[211, 27],⟨areaIndex (2,3,5),true,(44847/62500)⟩⟩, .regular ⟨.polynomial 50,[225, 2, 213],⟨areaIndex (2,3,6),true,(355759/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(355759/1000000)⟩, ⟨areaIndex (2,3,5),true,(44847/62500)⟩, ⟨areaIndex (2,4,9),true,(200843/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(169759/1000000)⟩, ⟨areaIndex (1,5,8),true,(184559/1000000)⟩, ⟨areaIndex (2,4,7),false,(463979/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(767559/1000000)⟩, ⟨areaIndex (0,1,7),true,(15723/125000)⟩, ⟨areaIndex (1,4,7),false,(371619/500000)⟩,
   ⟨areaIndex (0,4,7),false,(357259/500000)⟩, ⟨areaIndex (2,8,9),true,(17293/125000)⟩, ⟨areaIndex (2,6,9),true,(4333/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[220, 10, 206],⟨areaIndex (2,5,9),true,(40543/125000)⟩⟩, .regular ⟨.polynomial 4,[256, 245, 27, 198, 10],⟨areaIndex (0,2,5),true,(386637/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[257, 89, 48, 248, 197],⟨areaIndex (0,2,7),true,(273981/1000000)⟩⟩, .regular ⟨.polynomial 5,[23, 17, 250, 247, 12],⟨areaIndex (0,5,6),true,(110117/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[266, 6, 259, 243, 195],⟨areaIndex (0,2,9),true,(107259/1000000)⟩⟩, .regular ⟨.polynomial 6,[260, 225, 3, 228, 188],⟨areaIndex (0,2,8),true,(102897/500000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 228, 6, 230, 138],⟨areaIndex (2,4,6),true,(158067/1000000)⟩⟩, .regular ⟨.polynomial 54,[267, 22, 253, 240, 15],⟨areaIndex (0,4,8),true,(27703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[263, 216, 254, 10, 203],⟨areaIndex (2,4,7),true,(231699/1000000)⟩⟩, .regular ⟨.polynomial 64,[268, 21, 29, 240, 15],⟨areaIndex (1,4,5),true,(142663/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 39, 254, 230, 23],⟨areaIndex (0,5,8),true,(903/5000)⟩⟩, .regular ⟨.polynomial 16,[42, 2, 257, 237, 37],⟨areaIndex (3,4,7),true,(38319/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(38319/250000)⟩, ⟨areaIndex (0,5,8),true,(903/5000)⟩, ⟨areaIndex (1,4,5),true,(142663/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(231699/1000000)⟩, ⟨areaIndex (0,4,8),true,(27703/250000)⟩, ⟨areaIndex (2,4,6),true,(158067/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(102897/500000)⟩, ⟨areaIndex (0,2,9),true,(107259/1000000)⟩, ⟨areaIndex (0,5,6),true,(110117/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(273981/1000000)⟩, ⟨areaIndex (0,2,5),true,(386637/1000000)⟩, ⟨areaIndex (2,5,9),true,(40543/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[248, 47, 243, 238, 34],⟨areaIndex (1,2,7),true,(46029/200000)⟩⟩, .regular ⟨.polynomial 19,[249, 48, 244, 239, 191],⟨areaIndex (3,5,7),true,(98309/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 261, 236, 266, 14, 34, 217],⟨areaIndex (3,5,6),true,(220503/1000000)⟩⟩, .regular ⟨.polynomial 65,[237, 261, 18, 35, 50, 262, 218],⟨areaIndex (5,6,7),true,(15047/100000)⟩⟩,
   .regular ⟨.polynomial 66,[44, 271, 233, 36, 15, 262, 211],⟨areaIndex (2,5,7),true,(15257/40000)⟩⟩, .regular ⟨.polynomial 56,[41, 13, 18, 275, 36, 268, 205],⟨areaIndex (0,2,6),true,(150911/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[264, 243, 226, 45, 263, 244, 149],⟨areaIndex (0,7,9),true,(48193/200000)⟩⟩, .regular ⟨.polynomial 25,[269, 18, 69, 17, 44, 239, 151],⟨areaIndex (0,8,9),true,(205241/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[266, 30, 228, 14, 1, 243, 215],⟨areaIndex (2,7,8),true,(156293/1000000)⟩⟩, .regular ⟨.polynomial 28,[283, 9, 276, 257, 281, 247, 212],⟨areaIndex (0,3,7),true,(114611/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[274, 228, 43, 11, 47, 231, 217],⟨areaIndex (3,5,8),true,(95029/500000)⟩⟩, .regular ⟨.polynomial 32,[269, 229, 231, 12, 4, 232, 218],⟨areaIndex (5,7,8),true,(29469/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(29469/250000)⟩, ⟨areaIndex (3,5,8),true,(95029/500000)⟩, ⟨areaIndex (0,3,7),true,(114611/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(156293/1000000)⟩, ⟨areaIndex (0,8,9),true,(205241/1000000)⟩, ⟨areaIndex (0,7,9),true,(48193/200000)⟩,
   ⟨areaIndex (0,2,6),true,(150911/1000000)⟩, ⟨areaIndex (2,5,7),true,(15257/40000)⟩, ⟨areaIndex (5,6,7),true,(15047/100000)⟩,
   ⟨areaIndex (3,5,6),true,(220503/1000000)⟩, ⟨areaIndex (3,5,7),true,(98309/500000)⟩, ⟨areaIndex (1,2,7),true,(46029/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[240, 241, 248, 236, 25, 232, 155],⟨areaIndex (5,7,9),true,(70269/500000)⟩⟩, .regular ⟨.polynomial 67,[22, 3, 251],⟨areaIndex (0,2,3),true,(60199/125000)⟩⟩,
   .regular ⟨.polynomial 59,[229, 272, 31],⟨areaIndex (0,2,7),false,(118593/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 8, 239],⟨areaIndex (0,3,9),true,(7009/15625)⟩⟩,
   .regular ⟨.polynomial 36,[15, 264, 254],⟨areaIndex (1,2,3),true,(83229/200000)⟩⟩, .regular ⟨.polynomial 60,[255, 20, 17],⟨areaIndex (2,3,4),true,(19119/40000)⟩⟩,
   .regular ⟨.polynomial 61,[162, 256, 13],⟨areaIndex (3,5,7),false,(17303/40000)⟩⟩, .regular ⟨.polynomial 42,[19, 243, 239],⟨areaIndex (3,4,9),true,(84819/250000)⟩⟩,
   .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [276, 41] ⟨areaIndex (0,4,5),true,(2206/15625)⟩, .regular ⟨.polynomial 45,[4],⟨areaIndex (1,2,5),true,(83229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[237, 257, 26, 28, 15, 251, 242],⟨areaIndex (7,8,9),true,(2743/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[234, 20, 31, 286, 42, 271, 266],⟨areaIndex (1,6,7),true,(82359/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(82359/500000)⟩, ⟨areaIndex (7,8,9),true,(2743/25000)⟩, ⟨areaIndex (1,2,5),true,(83229/200000)⟩,
   ⟨areaIndex (0,4,5),true,(2206/15625)⟩, ⟨areaIndex (3,4,9),true,(84819/250000)⟩, ⟨areaIndex (3,5,7),false,(17303/40000)⟩,
   ⟨areaIndex (2,3,4),true,(19119/40000)⟩, ⟨areaIndex (1,2,3),true,(83229/200000)⟩, ⟨areaIndex (0,3,9),true,(7009/15625)⟩,
   ⟨areaIndex (0,2,7),false,(118593/200000)⟩, ⟨areaIndex (0,2,3),true,(60199/125000)⟩, ⟨areaIndex (5,7,9),true,(70269/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[235, 13, 25, 286, 43, 272, 267],⟨areaIndex (1,7,8),true,(2556/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[230, 243, 17, 26, 283, 49, 245],⟨areaIndex (4,7,8),true,(81929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[230, 264, 274, 25, 296, 20, 289],⟨areaIndex (0,6,7),true,(2519/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[231, 265, 275, 26, 5, 171],⟨areaIndex (2,5,7),false,(152037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[232, 266, 276, 27, 30, 264, 256],⟨areaIndex (4,5,7),true,(6229/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[165, 25, 5, 273, 280, 40, 258],⟨areaIndex (2,6,9),true,(138979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[166, 18, 5, 46, 281, 41, 259],⟨areaIndex (2,8,9),true,(138663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[174, 31, 34, 269, 246, 243],⟨areaIndex (0,4,7),false,(714493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[175, 32, 35, 270, 235, 233],⟨areaIndex (1,4,7),false,(371537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 31, 28, 271, 307, 306, 304],⟨areaIndex (0,1,7),true,(125907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[178, 32, 29, 272, 248, 245],⟨areaIndex (0,5,7),false,(767297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[179, 33, 30, 273, 178, 271],⟨areaIndex (2,4,7),false,(462167/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(462167/1000000)⟩, ⟨areaIndex (0,5,7),false,(767297/1000000)⟩, ⟨areaIndex (0,1,7),true,(125907/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(371537/500000)⟩, ⟨areaIndex (0,4,7),false,(714493/1000000)⟩, ⟨areaIndex (2,8,9),true,(138663/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(138979/1000000)⟩, ⟨areaIndex (4,5,7),true,(6229/50000)⟩, ⟨areaIndex (2,5,7),false,(152037/250000)⟩,
   ⟨areaIndex (0,6,7),true,(2519/25000)⟩, ⟨areaIndex (4,7,8),true,(81929/500000)⟩, ⟨areaIndex (1,7,8),true,(2556/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 24, 27, 268, 14, 279],⟨areaIndex (1,5,8),true,(186789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[229, 257, 261, 37, 49, 42, 7],⟨areaIndex (2,6,7),true,(85293/500000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [49, 233] ⟨areaIndex (2,4,9),true,(40321/200000)⟩, .regular ⟨.polynomial 49,[264, 27],⟨areaIndex (2,3,5),true,(358863/500000)⟩⟩,
   .regular ⟨.polynomial 50,[278, 2, 266],⟨areaIndex (2,3,6),true,(178293/500000)⟩⟩, .regular ⟨.polynomial 51,[273, 10, 259],⟨areaIndex (2,5,9),true,(324663/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[267, 266, 19],⟨areaIndex (3,8,9),true,(7393/25000)⟩⟩, .regular ⟨.polynomial 4,[310, 299, 28, 252, 11],⟨areaIndex (0,2,5),true,(96803/250000)⟩⟩,
   .regular ⟨.polynomial 52,[311, 37, 51, 302, 251],⟨areaIndex (0,2,7),true,(274579/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 18, 304, 301, 13],⟨areaIndex (0,5,6),true,(55121/500000)⟩⟩,
   .regular ⟨.polynomial 53,[320, 7, 313, 297, 249],⟨areaIndex (0,2,9),true,(2147/20000)⟩⟩, .regular ⟨.polynomial 6,[314, 279, 3, 282, 242],⟨areaIndex (0,2,8),true,(205903/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(205903/1000000)⟩, ⟨areaIndex (0,2,9),true,(2147/20000)⟩, ⟨areaIndex (0,5,6),true,(55121/500000)⟩,
   ⟨areaIndex (0,2,7),true,(274579/1000000)⟩, ⟨areaIndex (0,2,5),true,(96803/250000)⟩, ⟨areaIndex (3,8,9),true,(7393/25000)⟩,
   ⟨areaIndex (2,5,9),true,(324663/1000000)⟩, ⟨areaIndex (2,3,6),true,(178293/500000)⟩, ⟨areaIndex (2,3,5),true,(358863/500000)⟩,
   ⟨areaIndex (2,4,9),true,(40321/200000)⟩, ⟨areaIndex (2,6,7),true,(85293/500000)⟩, ⟨areaIndex (1,5,8),true,(186789/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 63,[30, 282, 7, 284, 192],⟨areaIndex (2,4,6),true,(79349/500000)⟩⟩, .regular ⟨.polynomial 54,[321, 23, 307, 294, 16],⟨areaIndex (0,4,8),true,(55437/500000)⟩⟩,
   .regular ⟨.polynomial 10,[317, 270, 308, 11, 257],⟨areaIndex (2,4,7),true,(2323/10000)⟩⟩, .regular ⟨.polynomial 68,[322, 46, 307, 29, 187],⟨areaIndex (0,2,5),true,(391277/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[323, 23, 31, 295, 17],⟨areaIndex (1,4,5),true,(35699/250000)⟩⟩, .regular ⟨.polynomial 55,[1, 41, 309, 285, 25],⟨areaIndex (0,5,8),true,(181969/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 3, 312, 292, 39],⟨areaIndex (3,4,7),true,(76873/500000)⟩⟩, .regular ⟨.polynomial 19,[303, 50, 298, 293, 36],⟨areaIndex (1,2,7),true,(231207/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[304, 51, 299, 294, 246],⟨areaIndex (3,5,7),true,(98439/500000)⟩⟩, .regular ⟨.polynomial 22,[17, 316, 291, 321, 16, 36, 272],⟨areaIndex (3,5,6),true,(110351/500000)⟩⟩,
   .regular ⟨.polynomial 65,[292, 316, 20, 37, 53, 317, 273],⟨areaIndex (5,6,7),true,(15079/100000)⟩⟩, .regular ⟨.polynomial 66,[46, 326, 288, 38, 17, 317, 266],⟨areaIndex (2,5,7),true,(76347/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(76347/200000)⟩, ⟨areaIndex (5,6,7),true,(15079/100000)⟩, ⟨areaIndex (3,5,6),true,(110351/500000)⟩,
   ⟨areaIndex (3,5,7),true,(98439/500000)⟩, ⟨areaIndex (1,2,7),true,(231207/1000000)⟩, ⟨areaIndex (3,4,7),true,(76873/500000)⟩,
   ⟨areaIndex (0,5,8),true,(181969/1000000)⟩, ⟨areaIndex (1,4,5),true,(35699/250000)⟩, ⟨areaIndex (0,2,5),true,(391277/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2323/10000)⟩, ⟨areaIndex (0,4,8),true,(55437/500000)⟩, ⟨areaIndex (2,4,6),true,(79349/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 56,[43, 14, 20, 330, 38, 323, 260],⟨areaIndex (0,2,6),true,(38207/250000)⟩⟩, .regular ⟨.polynomial 23,[319, 298, 281, 47, 318, 299, 204],⟨areaIndex (0,7,9),true,(120577/500000)⟩⟩,
   .regular ⟨.polynomial 25,[324, 20, 19, 10, 46, 294, 206],⟨areaIndex (0,8,9),true,(206857/1000000)⟩⟩, .regular ⟨.polynomial 27,[321, 32, 283, 15, 1, 298, 270],⟨areaIndex (2,7,8),true,(4893/31250)⟩⟩,
   .regular ⟨.polynomial 28,[338, 9, 331, 312, 336, 302, 267],⟨areaIndex (0,3,7),true,(28667/250000)⟩⟩, .regular ⟨.polynomial 31,[329, 283, 45, 11, 49, 286, 272],⟨areaIndex (3,5,8),true,(47719/250000)⟩⟩,
   .regular ⟨.polynomial 32,[324, 284, 286, 12, 4, 287, 273],⟨areaIndex (5,7,8),true,(118041/1000000)⟩⟩, .regular ⟨.polynomial 33,[295, 296, 303, 291, 27, 287, 210],⟨areaIndex (5,7,9),true,(140561/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 3, 306],⟨areaIndex (0,2,3),true,(482247/1000000)⟩⟩, .regular ⟨.polynomial 59,[284, 327, 33],⟨areaIndex (0,2,7),false,(591153/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 8, 294],⟨areaIndex (0,3,9),true,(224411/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 319, 309],⟨areaIndex (1,2,3),true,(417207/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(417207/1000000)⟩, ⟨areaIndex (0,3,9),true,(224411/500000)⟩, ⟨areaIndex (0,2,7),false,(591153/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(482247/1000000)⟩, ⟨areaIndex (5,7,9),true,(140561/1000000)⟩, ⟨areaIndex (5,7,8),true,(118041/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(47719/250000)⟩, ⟨areaIndex (0,3,7),true,(28667/250000)⟩, ⟨areaIndex (2,7,8),true,(4893/31250)⟩,
   ⟨areaIndex (0,8,9),true,(206857/1000000)⟩, ⟨areaIndex (0,7,9),true,(120577/500000)⟩, ⟨areaIndex (0,2,6),true,(38207/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[310, 21, 17],⟨areaIndex (2,3,4),true,(239523/500000)⟩⟩, .regular ⟨.polynomial 61,[217, 311, 13],⟨areaIndex (3,5,7),false,(86453/200000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 298, 294],⟨areaIndex (3,4,9),true,(169873/500000)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [331, 43] ⟨areaIndex (0,4,5),true,(141203/1000000)⟩,
   .regular ⟨.polynomial 45,[4],⟨areaIndex (1,2,5),true,(417207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[292, 312, 27, 29, 15, 306, 297],⟨areaIndex (7,8,9),true,(109741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[289, 20, 32, 341, 44, 326, 321],⟨areaIndex (1,6,7),true,(41189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[290, 13, 25, 341, 45, 327, 322],⟨areaIndex (1,7,8),true,(163641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[285, 298, 17, 26, 338, 51, 300],⟨areaIndex (4,7,8),true,(163927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[285, 319, 329, 25, 351, 20, 344],⟨areaIndex (0,6,7),true,(101017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[286, 320, 330, 26, 5, 226],⟨areaIndex (2,5,7),false,(304003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[287, 321, 331, 27, 30, 319, 311],⟨areaIndex (4,5,7),true,(62299/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62299/500000)⟩, ⟨areaIndex (2,5,7),false,(304003/500000)⟩, ⟨areaIndex (0,6,7),true,(101017/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(163927/1000000)⟩, ⟨areaIndex (1,7,8),true,(163641/1000000)⟩, ⟨areaIndex (1,6,7),true,(41189/250000)⟩,
   ⟨areaIndex (7,8,9),true,(109741/1000000)⟩, ⟨areaIndex (1,2,5),true,(417207/1000000)⟩, ⟨areaIndex (0,4,5),true,(141203/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(169873/500000)⟩, ⟨areaIndex (3,5,7),false,(86453/200000)⟩, ⟨areaIndex (2,3,4),true,(239523/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[220, 25, 5, 328, 335, 42, 313],⟨areaIndex (2,6,9),true,(139053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[221, 18, 5, 48, 336, 43, 314],⟨areaIndex (2,8,9),true,(69371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[229, 31, 35, 324, 301, 298],⟨areaIndex (0,4,7),false,(714487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[230, 32, 36, 325, 290, 288],⟨areaIndex (1,4,7),false,(23219/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[232, 31, 28, 326, 362, 361, 359],⟨areaIndex (0,1,7),true,(62967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[233, 32, 29, 327, 303, 300],⟨areaIndex (0,5,7),false,(191817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[234, 33, 30, 328, 233, 326],⟨areaIndex (2,4,7),false,(461961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[286, 312, 323, 326, 358, 39],⟨areaIndex (0,2,8),true,(206677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 25, 28, 324, 15, 335],⟨areaIndex (1,5,8),true,(187151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[285, 313, 317, 38, 52, 44, 8],⟨areaIndex (2,6,7),true,(42709/250000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [52, 289] ⟨areaIndex (2,4,9),true,(50451/250000)⟩, .regular ⟨.polynomial 49,[320, 28],⟨areaIndex (2,3,5),true,(717891/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(717891/1000000)⟩, ⟨areaIndex (2,4,9),true,(50451/250000)⟩, ⟨areaIndex (2,6,7),true,(42709/250000)⟩,
   ⟨areaIndex (1,5,8),true,(187151/1000000)⟩, ⟨areaIndex (0,2,8),true,(206677/1000000)⟩, ⟨areaIndex (2,4,7),false,(461961/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(191817/250000)⟩, ⟨areaIndex (0,1,7),true,(62967/500000)⟩, ⟨areaIndex (1,4,7),false,(23219/31250)⟩,
   ⟨areaIndex (0,4,7),false,(714487/1000000)⟩, ⟨areaIndex (2,8,9),true,(69371/500000)⟩, ⟨areaIndex (2,6,9),true,(139053/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[334, 2, 322],⟨areaIndex (2,3,6),true,(89209/250000)⟩⟩, .regular ⟨.polynomial 51,[329, 11, 315],⟨areaIndex (2,5,9),true,(162371/500000)⟩⟩,
   .regular ⟨.polynomial 62,[323, 322, 20],⟨areaIndex (3,8,9),true,(295741/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 37, 52, 357, 306],⟨areaIndex (0,2,7),true,(687/2500)⟩⟩,
   .regular ⟨.polynomial 5,[24, 18, 359, 356, 13],⟨areaIndex (0,5,6),true,(110297/1000000)⟩⟩, .regular ⟨.polynomial 53,[375, 6, 368, 352, 304],⟨areaIndex (0,2,9),true,(53687/500000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 336, 5, 338, 246],⟨areaIndex (2,4,6),true,(39721/250000)⟩⟩, .regular ⟨.polynomial 54,[375, 22, 361, 348, 15],⟨areaIndex (0,4,8),true,(55447/500000)⟩⟩,
   .regular ⟨.polynomial 10,[371, 324, 362, 9, 311],⟨areaIndex (2,4,7),true,(29057/125000)⟩⟩, .regular ⟨.polynomial 68,[376, 45, 361, 28, 241],⟨areaIndex (0,2,5),true,(392201/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[377, 22, 30, 349, 16],⟨areaIndex (1,4,5),true,(142821/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 40, 363, 339, 24],⟨areaIndex (0,5,8),true,(182297/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(182297/1000000)⟩, ⟨areaIndex (1,4,5),true,(142821/1000000)⟩, ⟨areaIndex (0,2,5),true,(392201/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(29057/125000)⟩, ⟨areaIndex (0,4,8),true,(55447/500000)⟩, ⟨areaIndex (2,4,6),true,(39721/250000)⟩,
   ⟨areaIndex (0,2,9),true,(53687/500000)⟩, ⟨areaIndex (0,5,6),true,(110297/1000000)⟩, ⟨areaIndex (0,2,7),true,(687/2500)⟩,
   ⟨areaIndex (3,8,9),true,(295741/1000000)⟩, ⟨areaIndex (2,5,9),true,(162371/500000)⟩, ⟨areaIndex (2,3,6),true,(89209/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[43, 3, 366, 346, 38],⟨areaIndex (3,4,7),true,(15427/100000)⟩⟩, .regular ⟨.polynomial 19,[357, 49, 352, 347, 35],⟨areaIndex (1,2,7),true,(231439/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[358, 50, 353, 348, 300],⟨areaIndex (3,5,7),true,(39387/200000)⟩⟩, .regular ⟨.polynomial 22,[15, 370, 345, 375, 14, 35, 326],⟨areaIndex (3,5,6),true,(55193/250000)⟩⟩,
   .regular ⟨.polynomial 65,[346, 370, 18, 36, 52, 371, 327],⟨areaIndex (5,6,7),true,(18859/125000)⟩⟩, .regular ⟨.polynomial 66,[45, 380, 342, 37, 15, 371, 320],⟨areaIndex (2,5,7),true,(190909/500000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 13, 18, 384, 37, 377, 314],⟨areaIndex (0,2,6),true,(30617/200000)⟩⟩, .regular ⟨.polynomial 23,[373, 352, 335, 46, 372, 353, 258],⟨areaIndex (0,7,9),true,(120619/500000)⟩⟩,
   .regular ⟨.polynomial 25,[378, 18, 17, 10, 45, 348, 260],⟨areaIndex (0,8,9),true,(207201/1000000)⟩⟩, .regular ⟨.polynomial 27,[375, 31, 337, 25, 1, 352, 324],⟨areaIndex (2,7,8),true,(156729/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[392, 9, 385, 366, 390, 356, 321],⟨areaIndex (0,3,7),true,(11473/100000)⟩⟩, .regular ⟨.polynomial 31,[383, 337, 44, 11, 48, 340, 326],⟨areaIndex (3,5,8),true,(95563/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(95563/500000)⟩, ⟨areaIndex (0,3,7),true,(11473/100000)⟩, ⟨areaIndex (2,7,8),true,(156729/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(207201/1000000)⟩, ⟨areaIndex (0,7,9),true,(120619/500000)⟩, ⟨areaIndex (0,2,6),true,(30617/200000)⟩,
   ⟨areaIndex (2,5,7),true,(190909/500000)⟩, ⟨areaIndex (5,6,7),true,(18859/125000)⟩, ⟨areaIndex (3,5,6),true,(55193/250000)⟩,
   ⟨areaIndex (3,5,7),true,(39387/200000)⟩, ⟨areaIndex (1,2,7),true,(231439/1000000)⟩, ⟨areaIndex (3,4,7),true,(15427/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[378, 338, 340, 12, 4, 341, 327],⟨areaIndex (5,7,8),true,(29521/250000)⟩⟩, .regular ⟨.polynomial 33,[349, 350, 357, 345, 25, 341, 264],⟨areaIndex (5,7,9),true,(70291/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 3, 360],⟨areaIndex (0,2,3),true,(48253/100000)⟩⟩, .regular ⟨.polynomial 59,[338, 381, 32],⟨areaIndex (0,2,7),false,(590947/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 8, 348],⟨areaIndex (0,3,9),true,(56121/125000)⟩⟩, .regular ⟨.polynomial 36,[15, 373, 363],⟨areaIndex (1,2,3),true,(417439/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[364, 21, 17],⟨areaIndex (2,3,4),true,(239863/500000)⟩⟩, .regular ⟨.polynomial 61,[271, 365, 13],⟨areaIndex (3,5,7),false,(216091/500000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 352, 348],⟨areaIndex (3,4,9),true,(34027/100000)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [385, 42] ⟨areaIndex (0,4,5),true,(17651/125000)⟩,
   .regular ⟨.polynomial 45,[4],⟨areaIndex (1,2,5),true,(417439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[346, 366, 27, 39, 15, 360, 351],⟨areaIndex (7,8,9),true,(109751/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(109751/1000000)⟩, ⟨areaIndex (1,2,5),true,(417439/1000000)⟩, ⟨areaIndex (0,4,5),true,(17651/125000)⟩,
   ⟨areaIndex (3,4,9),true,(34027/100000)⟩, ⟨areaIndex (3,5,7),false,(216091/500000)⟩, ⟨areaIndex (2,3,4),true,(239863/500000)⟩,
   ⟨areaIndex (1,2,3),true,(417439/1000000)⟩, ⟨areaIndex (0,3,9),true,(56121/125000)⟩, ⟨areaIndex (0,2,7),false,(590947/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(48253/100000)⟩, ⟨areaIndex (5,7,9),true,(70291/500000)⟩, ⟨areaIndex (5,7,8),true,(29521/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[343, 20, 31, 395, 43, 380, 375],⟨areaIndex (1,6,7),true,(32953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[344, 13, 25, 395, 44, 381, 376],⟨areaIndex (1,7,8),true,(20457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[339, 352, 17, 26, 392, 50, 354],⟨areaIndex (4,7,8),true,(163943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[339, 373, 383, 25, 405, 20, 398],⟨areaIndex (0,6,7),true,(101051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[340, 374, 384, 26, 5, 280],⟨areaIndex (2,5,7),false,(24319/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[341, 375, 385, 27, 30, 373, 365],⟨areaIndex (4,5,7),true,(124601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[274, 25, 5, 382, 389, 40, 367],⟨areaIndex (2,6,9),true,(2173/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[275, 18, 5, 46, 390, 41, 368],⟨areaIndex (2,8,9),true,(138761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[283, 31, 35, 378, 355, 352],⟨areaIndex (0,4,7),false,(142897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[284, 32, 36, 379, 344, 342],⟨areaIndex (1,4,7),false,(371467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 31, 28, 380, 416, 415, 413],⟨areaIndex (0,1,7),true,(125941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[287, 32, 29, 381, 357, 354],⟨areaIndex (0,5,7),false,(767261/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(767261/1000000)⟩, ⟨areaIndex (0,1,7),true,(125941/1000000)⟩, ⟨areaIndex (1,4,7),false,(371467/500000)⟩,
   ⟨areaIndex (0,4,7),false,(142897/200000)⟩, ⟨areaIndex (2,8,9),true,(138761/1000000)⟩, ⟨areaIndex (2,6,9),true,(2173/15625)⟩,
   ⟨areaIndex (4,5,7),true,(124601/1000000)⟩, ⟨areaIndex (2,5,7),false,(24319/40000)⟩, ⟨areaIndex (0,6,7),true,(101051/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(163943/1000000)⟩, ⟨areaIndex (1,7,8),true,(20457/125000)⟩, ⟨areaIndex (1,6,7),true,(32953/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[288, 33, 30, 382, 287, 380],⟨areaIndex (2,4,7),false,(92383/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[340, 366, 377, 380, 412, 39],⟨areaIndex (0,2,8),true,(206853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 25, 28, 378, 15, 389],⟨areaIndex (1,5,8),true,(46809/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[339, 367, 371, 38, 50, 44, 8],⟨areaIndex (2,6,7),true,(42727/250000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [50, 343] ⟨areaIndex (2,4,9),true,(201853/1000000)⟩, .regular ⟨.polynomial 49,[374, 28],⟨areaIndex (2,3,5),true,(358967/500000)⟩⟩,
   .regular ⟨.polynomial 50,[388, 2, 376],⟨areaIndex (2,3,6),true,(89227/250000)⟩⟩, .regular ⟨.polynomial 51,[383, 11, 369],⟨areaIndex (2,5,9),true,(324761/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[377, 376, 20],⟨areaIndex (3,8,9),true,(295751/1000000)⟩⟩, .regular ⟨.polynomial 52,[420, 37, 51, 411, 360],⟨areaIndex (0,2,7),true,(54977/200000)⟩⟩,
   .regular ⟨.polynomial 5,[24, 18, 413, 410, 13],⟨areaIndex (0,5,6),true,(3447/31250)⟩⟩, .regular ⟨.polynomial 53,[429, 6, 422, 406, 358],⟨areaIndex (0,2,9),true,(5369/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(5369/50000)⟩, ⟨areaIndex (0,5,6),true,(3447/31250)⟩, ⟨areaIndex (0,2,7),true,(54977/200000)⟩,
   ⟨areaIndex (3,8,9),true,(295751/1000000)⟩, ⟨areaIndex (2,5,9),true,(324761/1000000)⟩, ⟨areaIndex (2,3,6),true,(89227/250000)⟩,
   ⟨areaIndex (2,3,5),true,(358967/500000)⟩, ⟨areaIndex (2,4,9),true,(201853/1000000)⟩, ⟨areaIndex (2,6,7),true,(42727/250000)⟩,
   ⟨areaIndex (1,5,8),true,(46809/250000)⟩, ⟨areaIndex (0,2,8),true,(206853/1000000)⟩, ⟨areaIndex (2,4,7),false,(92383/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 63,[29, 390, 5, 392, 300],⟨areaIndex (2,4,6),true,(2484/15625)⟩⟩, .regular ⟨.polynomial 54,[429, 22, 415, 402, 15],⟨areaIndex (0,4,8),true,(110907/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[425, 378, 416, 9, 365],⟨areaIndex (2,4,7),true,(46499/200000)⟩⟩, .regular ⟨.polynomial 68,[430, 45, 415, 28, 295],⟨areaIndex (0,2,5),true,(98101/250000)⟩⟩,
   .regular ⟨.polynomial 64,[431, 22, 30, 403, 16],⟨areaIndex (1,4,5),true,(142827/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 40, 417, 393, 24],⟨areaIndex (0,5,8),true,(182373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 3, 420, 400, 38],⟨areaIndex (3,4,7),true,(30871/200000)⟩⟩, .regular ⟨.polynomial 19,[411, 49, 406, 401, 35],⟨areaIndex (1,2,7),true,(115751/500000)⟩⟩,
   .regular ⟨.polynomial 19,[412, 50, 407, 402, 354],⟨areaIndex (3,5,7),true,(3939/20000)⟩⟩, .regular ⟨.polynomial 22,[15, 424, 399, 429, 14, 35, 380],⟨areaIndex (3,5,6),true,(220791/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[400, 424, 18, 36, 52, 425, 381],⟨areaIndex (5,6,7),true,(30179/200000)⟩⟩, .regular ⟨.polynomial 66,[45, 434, 396, 37, 15, 425, 374],⟨areaIndex (2,5,7),true,(7637/20000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(7637/20000)⟩, ⟨areaIndex (5,6,7),true,(30179/200000)⟩, ⟨areaIndex (3,5,6),true,(220791/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(3939/20000)⟩, ⟨areaIndex (1,2,7),true,(115751/500000)⟩, ⟨areaIndex (3,4,7),true,(30871/200000)⟩,
   ⟨areaIndex (0,5,8),true,(182373/1000000)⟩, ⟨areaIndex (1,4,5),true,(142827/1000000)⟩, ⟨areaIndex (0,2,5),true,(98101/250000)⟩,
   ⟨areaIndex (2,4,7),true,(46499/200000)⟩, ⟨areaIndex (0,4,8),true,(110907/1000000)⟩, ⟨areaIndex (2,4,6),true,(2484/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 56,[42, 13, 18, 438, 37, 431, 368],⟨areaIndex (0,2,6),true,(7657/50000)⟩⟩, .regular ⟨.polynomial 23,[427, 406, 389, 46, 426, 407, 312],⟨areaIndex (0,7,9),true,(9651/40000)⟩⟩,
   .regular ⟨.polynomial 25,[432, 18, 17, 10, 45, 402, 314],⟨areaIndex (0,8,9),true,(25911/125000)⟩⟩, .regular ⟨.polynomial 27,[429, 31, 391, 25, 1, 406, 378],⟨areaIndex (2,7,8),true,(78383/500000)⟩⟩,
   .regular ⟨.polynomial 28,[446, 9, 439, 420, 444, 410, 375],⟨areaIndex (0,3,7),true,(114741/1000000)⟩⟩, .regular ⟨.polynomial 31,[437, 391, 44, 11, 48, 394, 380],⟨areaIndex (3,5,8),true,(191279/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[432, 392, 394, 12, 4, 395, 381],⟨areaIndex (5,7,8),true,(7381/62500)⟩⟩, .regular ⟨.polynomial 33,[403, 404, 411, 399, 25, 395, 318],⟨areaIndex (5,7,9),true,(140587/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 3, 414],⟨areaIndex (0,2,3),true,(241313/500000)⟩⟩, .regular ⟨.polynomial 59,[392, 435, 32],⟨areaIndex (0,2,7),false,(590901/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 8, 402],⟨areaIndex (0,3,9),true,(56127/125000)⟩⟩, .regular ⟨.polynomial 36,[15, 427, 417],⟨areaIndex (1,2,3),true,(208751/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(208751/500000)⟩, ⟨areaIndex (0,3,9),true,(56127/125000)⟩, ⟨areaIndex (0,2,7),false,(590901/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(241313/500000)⟩, ⟨areaIndex (5,7,9),true,(140587/1000000)⟩, ⟨areaIndex (5,7,8),true,(7381/62500)⟩,
   ⟨areaIndex (3,5,8),true,(191279/1000000)⟩, ⟨areaIndex (0,3,7),true,(114741/1000000)⟩, ⟨areaIndex (2,7,8),true,(78383/500000)⟩,
   ⟨areaIndex (0,8,9),true,(25911/125000)⟩, ⟨areaIndex (0,7,9),true,(9651/40000)⟩, ⟨areaIndex (0,2,6),true,(7657/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 60,[418, 21, 17],⟨areaIndex (2,3,4),true,(9597/20000)⟩⟩, .regular ⟨.polynomial 61,[325, 419, 13],⟨areaIndex (3,5,7),false,(8643/20000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 406, 402],⟨areaIndex (3,4,9),true,(68071/200000)⟩⟩, .support 44 ⟨areaIndex (0,5,7), areaIndex (0,4,7), areaIndex (0,4,5), (897/1000)⟩ [439, 42] ⟨areaIndex (0,4,5),true,(14121/100000)⟩,
   .regular ⟨.polynomial 45,[4],⟨areaIndex (1,2,5),true,(208751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[400, 420, 27, 39, 15, 414, 405],⟨areaIndex (7,8,9),true,(21951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[397, 20, 31, 449, 43, 434, 429],⟨areaIndex (1,6,7),true,(5149/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[398, 13, 25, 449, 44, 435, 430],⟨areaIndex (1,7,8),true,(163663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[393, 406, 17, 26, 446, 50, 408],⟨areaIndex (4,7,8),true,(163947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[393, 427, 437, 25, 459, 20, 452],⟨areaIndex (0,6,7),true,(101059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[394, 428, 438, 26, 5, 334],⟨areaIndex (2,5,7),false,(303983/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[395, 429, 439, 27, 30, 427, 419],⟨areaIndex (4,5,7),true,(62301/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62301/500000)⟩, ⟨areaIndex (2,5,7),false,(303983/500000)⟩, ⟨areaIndex (0,6,7),true,(101059/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(163947/1000000)⟩, ⟨areaIndex (1,7,8),true,(163663/1000000)⟩, ⟨areaIndex (1,6,7),true,(5149/31250)⟩,
   ⟨areaIndex (7,8,9),true,(21951/200000)⟩, ⟨areaIndex (1,2,5),true,(208751/500000)⟩, ⟨areaIndex (0,4,5),true,(14121/100000)⟩,
   ⟨areaIndex (3,4,9),true,(68071/200000)⟩, ⟨areaIndex (3,5,7),false,(8643/20000)⟩, ⟨areaIndex (2,3,4),true,(9597/20000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[328, 25, 5, 436, 443, 40, 421],⟨areaIndex (2,6,9),true,(34769/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[329, 18, 5, 46, 444, 41, 422],⟨areaIndex (2,8,9),true,(138767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[337, 31, 35, 432, 397, 395],⟨areaIndex (1,4,7),false,(371461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[339, 30, 27, 433, 469, 468, 466],⟨areaIndex (0,1,7),true,(15743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[340, 31, 28, 434, 339, 432],⟨areaIndex (2,4,7),false,(28869/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[392, 418, 429, 432, 464, 37],⟨areaIndex (0,2,8),true,(51723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 23, 26, 430, 13, 441],⟨areaIndex (1,5,8),true,(187259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[391, 419, 423, 36, 48, 42, 6],⟨areaIndex (2,6,7),true,(170933/1000000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [48, 395] ⟨areaIndex (2,4,9),true,(40373/200000)⟩, .regular ⟨.polynomial 49,[426, 26],⟨areaIndex (2,3,5),true,(358973/500000)⟩⟩,
   .regular ⟨.polynomial 50,[440, 2, 428],⟨areaIndex (2,3,6),true,(356933/1000000)⟩⟩, .regular ⟨.polynomial 51,[435, 9, 421],⟨areaIndex (2,5,9),true,(324767/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(324767/1000000)⟩, ⟨areaIndex (2,3,6),true,(356933/1000000)⟩, ⟨areaIndex (2,3,5),true,(358973/500000)⟩,
   ⟨areaIndex (2,4,9),true,(40373/200000)⟩, ⟨areaIndex (2,6,7),true,(170933/1000000)⟩, ⟨areaIndex (1,5,8),true,(187259/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(51723/250000)⟩, ⟨areaIndex (2,4,7),false,(28869/62500)⟩, ⟨areaIndex (0,1,7),true,(15743/125000)⟩,
   ⟨areaIndex (1,4,7),false,(371461/500000)⟩, ⟨areaIndex (2,8,9),true,(138767/1000000)⟩, ⟨areaIndex (2,6,9),true,(34769/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 62,[429, 428, 18],⟨areaIndex (3,8,9),true,(59151/200000)⟩⟩, .regular ⟨.polynomial 52,[472, 35, 49, 463, 412],⟨areaIndex (0,2,7),true,(274919/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[22, 16, 465, 462, 65],⟨areaIndex (0,5,6),true,(55153/500000)⟩⟩, .regular ⟨.polynomial 53,[481, 6, 474, 458, 410],⟨areaIndex (0,2,9),true,(107381/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[27, 442, 5, 444, 352],⟨areaIndex (2,4,6),true,(158997/1000000)⟩⟩, .regular ⟨.polynomial 54,[481, 20, 467, 454, 14],⟨areaIndex (0,4,8),true,(110909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[477, 430, 468, 9, 417],⟨areaIndex (2,4,7),true,(46501/200000)⟩⟩, .regular ⟨.polynomial 68,[482, 43, 467, 26, 347],⟨areaIndex (0,2,5),true,(392461/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 37, 468, 444, 21],⟨areaIndex (0,5,8),true,(36479/200000)⟩⟩, .regular ⟨.polynomial 16,[40, 2, 471, 451, 35],⟨areaIndex (3,4,7),true,(77187/500000)⟩⟩,
   .regular ⟨.polynomial 19,[462, 46, 457, 452, 32],⟨areaIndex (1,2,7),true,(115763/500000)⟩⟩, .regular ⟨.polynomial 19,[463, 47, 458, 453, 405],⟨areaIndex (3,5,7),true,(49239/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(49239/250000)⟩, ⟨areaIndex (1,2,7),true,(115763/500000)⟩, ⟨areaIndex (3,4,7),true,(77187/500000)⟩,
   ⟨areaIndex (0,5,8),true,(36479/200000)⟩, ⟨areaIndex (0,2,5),true,(392461/1000000)⟩, ⟨areaIndex (2,4,7),true,(46501/200000)⟩,
   ⟨areaIndex (0,4,8),true,(110909/1000000)⟩, ⟨areaIndex (2,4,6),true,(158997/1000000)⟩, ⟨areaIndex (0,2,9),true,(107381/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(55153/500000)⟩, ⟨areaIndex (0,2,7),true,(274919/1000000)⟩, ⟨areaIndex (3,8,9),true,(59151/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[14, 475, 450, 480, 13, 32, 431],⟨areaIndex (3,5,6),true,(220797/1000000)⟩⟩, .regular ⟨.polynomial 65,[451, 475, 17, 33, 49, 476, 432],⟨areaIndex (5,6,7),true,(150903/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[42, 485, 447, 34, 14, 476, 425],⟨areaIndex (2,5,7),true,(190929/500000)⟩⟩, .regular ⟨.polynomial 56,[39, 12, 17, 489, 34, 482, 419],⟨areaIndex (0,2,6),true,(30631/200000)⟩⟩,
   .regular ⟨.polynomial 23,[478, 457, 440, 43, 477, 458, 363],⟨areaIndex (0,7,9),true,(241287/1000000)⟩⟩, .regular ⟨.polynomial 25,[483, 17, 16, 9, 42, 453, 365],⟨areaIndex (0,8,9),true,(103657/500000)⟩⟩,
   .regular ⟨.polynomial 27,[480, 28, 442, 24, 1, 457, 429],⟨areaIndex (2,7,8),true,(19597/125000)⟩⟩, .regular ⟨.polynomial 28,[497, 9, 490, 471, 495, 461, 426],⟨areaIndex (0,3,7),true,(114743/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[488, 442, 41, 11, 45, 445, 431],⟨areaIndex (3,5,8),true,(19131/100000)⟩⟩, .regular ⟨.polynomial 32,[483, 443, 445, 12, 4, 446, 432],⟨areaIndex (5,7,8),true,(1181/10000)⟩⟩,
   .regular ⟨.polynomial 33,[454, 455, 462, 450, 24, 446, 369],⟨areaIndex (5,7,9),true,(140589/1000000)⟩⟩, .regular ⟨.polynomial 67,[21, 3, 465],⟨areaIndex (0,2,3),true,(241331/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(241331/500000)⟩, ⟨areaIndex (5,7,9),true,(140589/1000000)⟩, ⟨areaIndex (5,7,8),true,(1181/10000)⟩,
   ⟨areaIndex (3,5,8),true,(19131/100000)⟩, ⟨areaIndex (0,3,7),true,(114743/1000000)⟩, ⟨areaIndex (2,7,8),true,(19597/125000)⟩,
   ⟨areaIndex (0,8,9),true,(103657/500000)⟩, ⟨areaIndex (0,7,9),true,(241287/1000000)⟩, ⟨areaIndex (0,2,6),true,(30631/200000)⟩,
   ⟨areaIndex (2,5,7),true,(190929/500000)⟩, ⟨areaIndex (5,6,7),true,(150903/1000000)⟩, ⟨areaIndex (3,5,6),true,(220797/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 59,[443, 486, 31],⟨areaIndex (0,2,7),false,(59089/100000)⟩⟩, .regular ⟨.polynomial 35,[5, 8, 453],⟨areaIndex (0,3,9),true,(44903/100000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 478, 468],⟨areaIndex (1,2,3),true,(208763/500000)⟩⟩, .regular ⟨.polynomial 60,[469, 20, 17],⟨areaIndex (2,3,4),true,(479879/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[376, 470, 13],⟨areaIndex (3,5,7),false,(216071/500000)⟩⟩, .regular ⟨.polynomial 42,[19, 457, 453],⟨areaIndex (3,4,9),true,(170187/500000)⟩⟩,
   .regular ⟨.polynomial 45,[3],⟨areaIndex (1,2,5),true,(208763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[450, 470, 25, 37, 14, 464, 455],⟨areaIndex (7,8,9),true,(27439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[447, 19, 29, 499, 40, 484, 479],⟨areaIndex (1,6,7),true,(164769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[448, 12, 24, 499, 41, 485, 480],⟨areaIndex (1,7,8),true,(32733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[443, 456, 16, 25, 496, 46, 458],⟨areaIndex (4,7,8),true,(40987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[443, 477, 487, 24, 509, 19, 502],⟨areaIndex (0,6,7),true,(101061/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(101061/1000000)⟩, ⟨areaIndex (4,7,8),true,(40987/250000)⟩, ⟨areaIndex (1,7,8),true,(32733/200000)⟩,
   ⟨areaIndex (1,6,7),true,(164769/1000000)⟩, ⟨areaIndex (7,8,9),true,(27439/250000)⟩, ⟨areaIndex (1,2,5),true,(208763/500000)⟩,
   ⟨areaIndex (3,4,9),true,(170187/500000)⟩, ⟨areaIndex (3,5,7),false,(216071/500000)⟩, ⟨areaIndex (2,3,4),true,(479879/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(208763/500000)⟩, ⟨areaIndex (0,3,9),true,(44903/100000)⟩, ⟨areaIndex (0,2,7),false,(59089/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[444, 478, 488, 25, 5, 384],⟨areaIndex (2,5,7),false,(607963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,4, true⟩,[46, 2, 3, 486, 513, 499],⟨areaIndex (0,4,8),true,(11091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[378, 24, 5, 486, 493, 38, 471],⟨areaIndex (2,6,9),true,(69539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[379, 17, 5, 44, 494, 39, 472],⟨areaIndex (2,8,9),true,(138769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[388, 28, 25, 482, 387, 480],⟨areaIndex (2,4,7),false,(461899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[440, 466, 477, 480, 512, 33],⟨areaIndex (0,2,8),true,(206903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 20, 23, 478, 11, 489],⟨areaIndex (1,5,8),true,(187267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[439, 467, 471, 33, 44, 38, 4],⟨areaIndex (2,6,7),true,(170941/1000000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [44, 443] ⟨areaIndex (2,4,9),true,(50467/250000)⟩, .regular ⟨.polynomial 49,[474, 23],⟨areaIndex (2,3,5),true,(14359/20000)⟩⟩,
   .regular ⟨.polynomial 50,[488, 2, 476],⟨areaIndex (2,3,6),true,(356941/1000000)⟩⟩, .regular ⟨.polynomial 51,[483, 7, 469],⟨areaIndex (2,5,9),true,(324769/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(324769/1000000)⟩, ⟨areaIndex (2,3,6),true,(356941/1000000)⟩, ⟨areaIndex (2,3,5),true,(14359/20000)⟩,
   ⟨areaIndex (2,4,9),true,(50467/250000)⟩, ⟨areaIndex (2,6,7),true,(170941/1000000)⟩, ⟨areaIndex (1,5,8),true,(187267/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(206903/1000000)⟩, ⟨areaIndex (2,4,7),false,(461899/1000000)⟩, ⟨areaIndex (2,8,9),true,(138769/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(69539/500000)⟩, ⟨areaIndex (0,4,8),true,(11091/100000)⟩, ⟨areaIndex (2,5,7),false,(607963/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 62,[477, 476, 16],⟨areaIndex (3,8,9),true,(73939/250000)⟩⟩, .regular ⟨.polynomial 52,[520, 32, 45, 511, 460],⟨areaIndex (0,2,7),true,(274929/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[518, 510, 30, 70, 113],⟨areaIndex (0,3,5),true,(34839/50000)⟩⟩, .regular ⟨.polynomial 5,[71, 15, 514, 511, 114],⟨areaIndex (0,5,6),true,(110307/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[24, 490, 5, 492, 400],⟨areaIndex (2,4,6),true,(79501/500000)⟩⟩, .regular ⟨.polynomial 10,[524, 477, 515, 8, 464],⟨areaIndex (2,4,7),true,(232507/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[529, 39, 514, 23, 394],⟨areaIndex (0,2,5),true,(196241/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 33, 515, 491, 18],⟨areaIndex (0,5,8),true,(91201/500000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 2, 518, 498, 31],⟨areaIndex (3,4,7),true,(77189/500000)⟩⟩, .regular ⟨.polynomial 19,[509, 42, 504, 499, 28],⟨areaIndex (1,2,7),true,(57883/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 521, 496, 526, 11, 78, 477],⟨areaIndex (3,5,6),true,(220799/1000000)⟩⟩, .regular ⟨.polynomial 66,[36, 530, 492, 79, 11, 521, 470],⟨areaIndex (2,5,7),true,(190931/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(190931/500000)⟩, ⟨areaIndex (3,5,6),true,(220799/1000000)⟩, ⟨areaIndex (1,2,7),true,(57883/250000)⟩,
   ⟨areaIndex (3,4,7),true,(77189/500000)⟩, ⟨areaIndex (0,5,8),true,(91201/500000)⟩, ⟨areaIndex (0,2,5),true,(196241/500000)⟩,
   ⟨areaIndex (2,4,7),true,(232507/1000000)⟩, ⟨areaIndex (2,4,6),true,(79501/500000)⟩, ⟨areaIndex (0,5,6),true,(110307/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(34839/50000)⟩, ⟨areaIndex (0,2,7),true,(274929/1000000)⟩, ⟨areaIndex (3,8,9),true,(73939/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[522, 501, 484, 36, 521, 502, 407],⟨areaIndex (0,7,9),true,(60323/250000)⟩⟩, .regular ⟨.polynomial 25,[527, 13, 12, 6, 35, 497, 409],⟨areaIndex (0,8,9),true,(207323/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[530, 484, 32, 6, 36, 487, 473],⟨areaIndex (3,5,8),true,(95659/500000)⟩⟩, .regular ⟨.polynomial 32,[525, 485, 487, 7, 2, 488, 474],⟨areaIndex (5,7,8),true,(118101/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 44, 506],⟨areaIndex (0,2,3),true,(30167/62500)⟩⟩, .regular ⟨.polynomial 59,[484, 527, 24],⟨areaIndex (0,2,7),false,(118177/200000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 5, 494],⟨areaIndex (0,3,9),true,(89807/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 519, 509],⟨areaIndex (1,2,3),true,(104383/250000)⟩⟩,
   .regular ⟨.polynomial 60,[510, 14, 11],⟨areaIndex (2,3,4),true,(95977/200000)⟩⟩, .regular ⟨.polynomial 61,[417, 511, 9],⟨areaIndex (3,5,7),false,(216069/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 498, 494],⟨areaIndex (3,4,9),true,(170189/500000)⟩⟩, .regular ⟨.polynomial 45,[3],⟨areaIndex (1,2,5),true,(104383/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(104383/250000)⟩, ⟨areaIndex (3,4,9),true,(170189/500000)⟩, ⟨areaIndex (3,5,7),false,(216069/500000)⟩,
   ⟨areaIndex (2,3,4),true,(95977/200000)⟩, ⟨areaIndex (1,2,3),true,(104383/250000)⟩, ⟨areaIndex (0,3,9),true,(89807/200000)⟩,
   ⟨areaIndex (0,2,7),false,(118177/200000)⟩, ⟨areaIndex (0,2,3),true,(30167/62500)⟩, ⟨areaIndex (5,7,8),true,(118101/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95659/500000)⟩, ⟨areaIndex (0,8,9),true,(207323/1000000)⟩, ⟨areaIndex (0,7,9),true,(60323/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[491, 511, 34, 30, 11, 505, 496],⟨areaIndex (7,8,9),true,(109757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[488, 14, 21, 540, 551, 5, 1],⟨areaIndex (1,2,6),true,(33593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[489, 11, 18, 540, 82, 526, 521],⟨areaIndex (1,7,8),true,(81833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[484, 497, 13, 19, 543, 507, 4],⟨areaIndex (3,4,8),true,(51943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[484, 518, 528, 18, 4, 424],⟨areaIndex (2,5,7),false,(303981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[417, 13, 2, 34, 532, 29, 510],⟨areaIndex (2,8,9),true,(13877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[477, 503, 514, 517, 549, 23],⟨areaIndex (0,2,8),true,(206907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[475, 503, 507, 22, 32, 26, 40],⟨areaIndex (2,6,7),true,(85471/500000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [32, 479] ⟨areaIndex (2,4,9),true,(20187/100000)⟩, .regular ⟨.polynomial 49,[510, 17],⟨areaIndex (2,3,5),true,(717951/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[524, 2, 512],⟨areaIndex (2,3,6),true,(178471/500000)⟩⟩, .regular ⟨.polynomial 51,[519, 5, 505],⟨areaIndex (2,5,9),true,(32477/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(32477/100000)⟩, ⟨areaIndex (2,3,6),true,(178471/500000)⟩, ⟨areaIndex (2,3,5),true,(717951/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20187/100000)⟩, ⟨areaIndex (2,6,7),true,(85471/500000)⟩, ⟨areaIndex (0,2,8),true,(206907/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13877/100000)⟩, ⟨areaIndex (2,5,7),false,(303981/500000)⟩, ⟨areaIndex (3,4,8),true,(51943/250000)⟩,
   ⟨areaIndex (1,7,8),true,(81833/500000)⟩, ⟨areaIndex (1,2,6),true,(33593/200000)⟩, ⟨areaIndex (7,8,9),true,(109757/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 62,[513, 512, 11],⟨areaIndex (3,8,9),true,(295757/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 523, 2, 525, 433],⟨areaIndex (2,4,6),true,(159003/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[557, 510, 548, 5, 497],⟨areaIndex (2,4,7),true,(232509/1000000)⟩⟩, .regular ⟨.polynomial 68,[562, 27, 547, 15, 427],⟨areaIndex (0,2,5),true,(392487/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 24, 548, 524, 11],⟨areaIndex (0,5,8),true,(45601/250000)⟩⟩, .regular ⟨.polynomial 16,[69, 2, 551, 531, 23],⟨areaIndex (3,4,7),true,(154379/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[542, 30, 537, 532, 20],⟨areaIndex (1,2,7),true,(46307/200000)⟩⟩, .regular ⟨.polynomial 23,[553, 532, 515, 26, 552, 533, 438],⟨areaIndex (0,7,9),true,(241293/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[558, 8, 7, 4, 25, 528, 440],⟨areaIndex (0,8,9),true,(8293/40000)⟩⟩, .regular ⟨.polynomial 27,[555, 15, 517, 14, 1, 532, 504],⟨areaIndex (2,7,8),true,(156781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[572, 4, 565, 546, 570, 536, 501],⟨areaIndex (0,3,7),true,(14343/125000)⟩⟩, .regular ⟨.polynomial 33,[527, 528, 535, 523, 13, 519, 442],⟨areaIndex (5,7,9),true,(14059/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(14059/100000)⟩, ⟨areaIndex (0,3,7),true,(14343/125000)⟩, ⟨areaIndex (2,7,8),true,(156781/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(8293/40000)⟩, ⟨areaIndex (0,7,9),true,(241293/1000000)⟩, ⟨areaIndex (1,2,7),true,(46307/200000)⟩,
   ⟨areaIndex (3,4,7),true,(154379/1000000)⟩, ⟨areaIndex (0,5,8),true,(45601/250000)⟩, ⟨areaIndex (0,2,5),true,(392487/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(232509/1000000)⟩, ⟨areaIndex (2,4,6),true,(159003/1000000)⟩, ⟨areaIndex (3,8,9),true,(295757/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 35,[1, 4, 524],⟨areaIndex (0,3,9),true,(449037/1000000)⟩⟩, .regular ⟨.polynomial 39,[539, 3, 526],⟨areaIndex (2,3,8),true,(342781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[506, 540, 550, 7, 429, 19, 564],⟨areaIndex (0,7,8),true,(109339/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109339/1000000)⟩, ⟨areaIndex (2,3,8),true,(342781/1000000)⟩, ⟨areaIndex (0,3,9),true,(449037/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(34839/50000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(449037/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(14121/100000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(110307/1000000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(45601/250000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(109339/1000000)⟩, ⟨areaIndex (0,7,9),true,(241293/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(8293/40000)⟩, ⟨areaIndex (1,2,6),true,(33593/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(717951/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,6),true,(178471/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(342781/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(159003/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(51943/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(295757/1000000)⟩, ⟨areaIndex (5,7,9),true,(14059/100000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmpStage0
