module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(670539/1000000)), ((813863/1000000),(1)), ((23667/200000),(382239/1000000)), ((413881/1000000),(760277/1000000)), ((209057/500000),(148731/200000)), ((212863/1000000),(517399/1000000)), ((150123/250000),(44981/50000)), ((504821/1000000),(163007/200000)), ((788513/1000000),(1)), ((119863/1000000),(239969/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,4,5),false,(670539/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,8),false,(63237098587/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,6,9),false,(320207/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(130903656147/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(590166183843/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,3,4),true,(354395881/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(291006061/1000000000)⟩, ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (99530659713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (95125324113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (354910490103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (593364843/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94503204691/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (670539/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (63237098587/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (320207/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (130903656147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (590166183843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16966125639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (182559725889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (354395881/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (291006061/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (248166903/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 4 1 2 5 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 1 3 5 6

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 5 3 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 6 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 5 0 2 4 6

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 1 4 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 1 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,5,6)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,6,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-1023/1000),[(0,3,4)]), ((-1023/1000),[(0,4,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,6,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,5) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,5,7) 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,6) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,4,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,6,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 5 0 3 4 6

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 7 2 3 6 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 0 1 4 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 2 3 5 6

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 6 1 2 3 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 6 1 2 5 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 70, 30],⟨areaIndex (0,5,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 42, 48, 44, 4],⟨areaIndex (2,3,7),true,(127481/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[81, 32, 72, 59, 22],⟨areaIndex (1,3,8),true,(11907/125000)⟩⟩, .regular ⟨.polynomial 3,[77, 33, 73, 50, 23],⟨areaIndex (2,3,8),true,(56921/500000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 35, 50, 38, 9],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 47, 58, 52, 18],⟨areaIndex (3,5,6),true,(85357/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 46, 57, 48, 19],⟨areaIndex (5,6,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 29, 69, 0, 22],⟨areaIndex (5,7,9),true,(58859/500000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 75, 50, 86, 61, 81, 27],⟨areaIndex (1,2,6),true,(144257/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 76, 3, 87, 62, 81, 28],⟨areaIndex (1,3,6),true,(201457/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 75, 34, 81, 38, 78, 11],⟨areaIndex (0,5,8),true,(77881/250000)⟩⟩, .regular ⟨.polynomial 11,[56, 67, 52, 69, 54, 68, 25],⟨areaIndex (4,5,7),true,(98989/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(98989/500000)⟩, ⟨areaIndex (0,5,8),true,(77881/250000)⟩, ⟨areaIndex (1,3,6),true,(201457/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(144257/1000000)⟩, ⟨areaIndex (5,7,9),true,(58859/500000)⟩, ⟨areaIndex (5,6,9),true,(116627/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(85357/500000)⟩, ⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (2,3,8),true,(56921/500000)⟩,
   ⟨areaIndex (1,3,8),true,(11907/125000)⟩, ⟨areaIndex (2,3,7),true,(127481/1000000)⟩, ⟨areaIndex (0,5,8),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 68, 51, 70, 55, 2, 26],⟨areaIndex (4,6,7),true,(179/1600)⟩⟩, .regular ⟨.polynomial 13,[86, 66, 57, 90, 80, 74, 21],⟨areaIndex (0,2,6),true,(14623/100000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 55, 47, 75, 70, 59, 18],⟨areaIndex (1,4,7),true,(77573/500000)⟩⟩, .regular ⟨.polynomial 15,[93, 9, 82, 72, 91, 49, 35],⟨areaIndex (1,4,6),true,(57081/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 62, 57, 47, 59, 11, 19],⟨areaIndex (3,7,9),true,(26789/250000)⟩⟩, .regular ⟨.polynomial 17,[88, 41, 82, 49, 86, 43, 17],⟨areaIndex (0,4,8),true,(96077/500000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 42, 69, 50, 73, 44, 18],⟨areaIndex (1,4,8),true,(196331/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 43, 59, 51, 65, 45, 19],⟨areaIndex (2,4,8),true,(122877/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[99, 12, 76, 85, 95, 15, 26],⟨areaIndex (0,3,7),true,(4927/40000)⟩⟩, .regular ⟨.polynomial 21,[55, 71, 75, 50, 78, 46, 32],⟨areaIndex (5,7,8),true,(30019/200000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 57, 67, 50, 69, 46, 27],⟨areaIndex (5,8,9),true,(92453/500000)⟩⟩, .regular ⟨.polynomial 23,[93, 5, 55],⟨areaIndex (0,3,4),true,(189077/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(189077/500000)⟩, ⟨areaIndex (5,8,9),true,(92453/500000)⟩, ⟨areaIndex (5,7,8),true,(30019/200000)⟩,
   ⟨areaIndex (0,3,7),true,(4927/40000)⟩, ⟨areaIndex (2,4,8),true,(122877/1000000)⟩, ⟨areaIndex (1,4,8),true,(196331/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(96077/500000)⟩, ⟨areaIndex (3,7,9),true,(26789/250000)⟩, ⟨areaIndex (1,4,6),true,(57081/500000)⟩,
   ⟨areaIndex (1,4,7),true,(77573/500000)⟩, ⟨areaIndex (0,2,6),true,(14623/100000)⟩, ⟨areaIndex (4,6,7),true,(179/1600)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 86, 7],⟨areaIndex (0,3,9),true,(323331/1000000)⟩⟩, .regular ⟨.polynomial 25,[85, 10, 68],⟨areaIndex (1,2,4),true,(170573/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 79, 68],⟨areaIndex (1,2,5),true,(330257/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 8, 59],⟨areaIndex (1,3,4),true,(384587/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 8, 60],⟨areaIndex (2,3,4),true,(329719/1000000)⟩⟩, .regular ⟨.polynomial 29,[72, 68, 16],⟨areaIndex (2,4,6),true,(2383/8000)⟩⟩,
   .regular ⟨.polynomial 30,[71, 66, 22],⟨areaIndex (2,5,9),true,(151859/500000)⟩⟩, .regular ⟨.polynomial 31,[61, 60, 9],⟨areaIndex (3,5,7),true,(67219/200000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 60, 9],⟨areaIndex (3,5,9),true,(185453/500000)⟩⟩, .support 33 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [9, 35] ⟨areaIndex (0,4,7),true,(202337/1000000)⟩,
   .support 34 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [67, 35] ⟨areaIndex (4,7,9),true,(35819/250000)⟩, .support 35 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [66, 37] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(149283/1000000)⟩, ⟨areaIndex (4,7,9),true,(35819/250000)⟩, ⟨areaIndex (0,4,7),true,(202337/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(185453/500000)⟩, ⟨areaIndex (3,5,7),true,(67219/200000)⟩, ⟨areaIndex (2,5,9),true,(151859/500000)⟩,
   ⟨areaIndex (2,4,6),true,(2383/8000)⟩, ⟨areaIndex (2,3,4),true,(329719/1000000)⟩, ⟨areaIndex (1,3,4),true,(384587/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(330257/1000000)⟩, ⟨areaIndex (1,2,4),true,(170573/500000)⟩, ⟨areaIndex (0,3,9),true,(323331/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(670281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[59, 80, 104, 24, 20, 18, 64],⟨areaIndex (4,6,8),true,(21693/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[60, 81, 105, 25, 104, 8],⟨areaIndex (5,6,9),true,(23917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[60, 70, 29, 110, 117, 50],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[61, 71, 30, 111, 116, 97, 93],⟨areaIndex (1,7,8),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[61, 69, 108, 109, 18, 113],⟨areaIndex (0,3,6),true,(21119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[62, 70, 109, 110, 123, 17, 16],⟨areaIndex (1,2,6),true,(169491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[63, 71, 110, 111, 119, 29, 96],⟨areaIndex (1,6,7),true,(132103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[64, 72, 111, 112, 24, 78, 13],⟨areaIndex (3,6,7),true,(90641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[65, 73, 112, 113, 21, 77, 13],⟨areaIndex (3,6,9),true,(75117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[65, 12, 109, 13, 127, 21, 106],⟨areaIndex (1,2,7),true,(5961/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5961/50000)⟩, ⟨areaIndex (3,6,9),true,(75117/250000)⟩, ⟨areaIndex (3,6,7),true,(90641/500000)⟩,
   ⟨areaIndex (1,6,7),true,(132103/1000000)⟩, ⟨areaIndex (1,2,6),true,(169491/1000000)⟩, ⟨areaIndex (0,3,6),true,(21119/125000)⟩,
   ⟨areaIndex (1,7,8),true,(112653/1000000)⟩, ⟨areaIndex (1,5,8),false,(771091/1000000)⟩, ⟨areaIndex (5,6,9),true,(23917/200000)⟩,
   ⟨areaIndex (4,6,8),true,(21693/200000)⟩, ⟨areaIndex (2,4,5),false,(670281/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,3,4, false⟩,[65, 71, 112, 114, 24, 82, 81],⟨areaIndex (3,4,6),true,(31989/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[64, 71, 111, 113, 31, 10, 73],⟨areaIndex (4,7,8),true,(27411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[65, 72, 112, 114, 115, 10],⟨areaIndex (5,7,9),true,(118147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[65, 49, 107, 3, 129, 124, 27],⟨areaIndex (0,4,7),true,(228733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[66, 50, 108, 4, 36, 22, 3],⟨areaIndex (4,6,7),true,(29329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,2,3, true⟩,[66, 95, 106, 9, 67, 16],⟨areaIndex (2,3,6),false,(772753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[66, 91, 12, 6, 67, 13],⟨areaIndex (1,5,7),false,(330437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[64, 19, 104, 111, 131, 12, 118],⟨areaIndex (0,6,7),true,(127607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[1, 79, 11, 109, 28, 90, 89],⟨areaIndex (3,4,6),true,(160207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 11, 96, 55, 137, 136, 133],⟨areaIndex (0,1,7),true,(102417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[20, 46, 99, 101, 79, 77],⟨areaIndex (0,5,7),false,(321241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[21, 47, 100, 102, 30, 106],⟨areaIndex (2,3,7),true,(71019/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71019/500000)⟩, ⟨areaIndex (0,5,7),false,(321241/500000)⟩, ⟨areaIndex (0,1,7),true,(102417/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(160207/1000000)⟩, ⟨areaIndex (0,6,7),true,(127607/1000000)⟩, ⟨areaIndex (1,5,7),false,(330437/500000)⟩,
   ⟨areaIndex (2,3,6),false,(772753/1000000)⟩, ⟨areaIndex (4,6,7),true,(29329/200000)⟩, ⟨areaIndex (0,4,7),true,(228733/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(118147/1000000)⟩, ⟨areaIndex (4,7,8),true,(27411/250000)⟩, ⟨areaIndex (3,4,6),true,(31989/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[22, 48, 101, 103, 23, 94],⟨areaIndex (3,5,7),false,(80301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[23, 49, 102, 104, 107, 92, 28],⟨areaIndex (3,7,9),true,(31473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[63, 86, 90, 94, 133, 130, 127],⟨areaIndex (0,5,8),true,(434107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[64, 87, 91, 95, 3, 106, 99],⟨areaIndex (2,7,8),true,(25541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[65, 88, 92, 96, 32, 52, 13],⟨areaIndex (5,7,8),true,(34759/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 94, 95, 112, 5],⟨areaIndex (2,3,8),true,(121031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 95, 96, 112, 35, 102],⟨areaIndex (2,8,9),true,(24701/200000)⟩⟩, .regular ⟨.polynomial 38,[3, 96],⟨areaIndex (2,3,5),true,(351007/500000)⟩⟩,
   .regular ⟨.polynomial 39,[47, 130, 6],⟨areaIndex (0,3,9),true,(18677/50000)⟩⟩, .regular ⟨.polynomial 40,[13, 131, 91],⟨areaIndex (0,6,9),true,(313607/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 123, 112],⟨areaIndex (1,2,5),true,(355491/1000000)⟩⟩, .regular ⟨.polynomial 42,[127, 120, 9],⟨areaIndex (1,3,9),true,(68673/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(68673/200000)⟩, ⟨areaIndex (1,2,5),true,(355491/1000000)⟩, ⟨areaIndex (0,6,9),true,(313607/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(18677/50000)⟩, ⟨areaIndex (2,3,5),true,(351007/500000)⟩, ⟨areaIndex (2,8,9),true,(24701/200000)⟩,
   ⟨areaIndex (2,3,8),true,(121031/1000000)⟩, ⟨areaIndex (5,7,8),true,(34759/200000)⟩, ⟨areaIndex (2,7,8),true,(25541/250000)⟩,
   ⟨areaIndex (0,5,8),true,(434107/1000000)⟩, ⟨areaIndex (3,7,9),true,(31473/200000)⟩, ⟨areaIndex (3,5,7),false,(80301/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[125, 27, 95],⟨areaIndex (1,5,7),true,(318103/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 53, 105],⟨areaIndex (2,3,4),true,(84227/250000)⟩⟩,
   .regular ⟨.polynomial 45,[117, 113, 21],⟨areaIndex (2,4,6),true,(66529/200000)⟩⟩, .regular ⟨.polynomial 46,[116, 111, 24],⟨areaIndex (2,5,9),true,(304147/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 105, 26],⟨areaIndex (3,4,7),true,(73911/250000)⟩⟩, .regular ⟨.polynomial 48,[107, 106, 12],⟨areaIndex (3,5,7),true,(71959/200000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 119, 10, 121, 40],⟨areaIndex (2,3,7),true,(36037/250000)⟩⟩, .regular ⟨.polynomial 49,[5, 117, 125, 4, 25],⟨areaIndex (2,4,9),true,(161673/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 109, 1, 110, 19],⟨areaIndex (2,3,8),true,(122497/1000000)⟩⟩, .regular ⟨.polynomial 51,[126, 112, 1, 115, 86],⟨areaIndex (4,5,9),true,(52503/250000)⟩⟩,
   .regular ⟨.polynomial 5,[139, 124, 135, 14, 95],⟨areaIndex (3,5,6),true,(85837/500000)⟩⟩, .regular ⟨.polynomial 6,[136, 7, 134, 125, 96],⟨areaIndex (5,6,9),true,(119641/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(119641/1000000)⟩, ⟨areaIndex (3,5,6),true,(85837/500000)⟩, ⟨areaIndex (4,5,9),true,(52503/250000)⟩,
   ⟨areaIndex (2,3,8),true,(122497/1000000)⟩, ⟨areaIndex (2,4,9),true,(161673/1000000)⟩, ⟨areaIndex (2,3,7),true,(36037/250000)⟩,
   ⟨areaIndex (3,5,7),true,(71959/200000)⟩, ⟨areaIndex (3,4,7),true,(73911/250000)⟩, ⟨areaIndex (2,5,9),true,(304147/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(66529/200000)⟩, ⟨areaIndex (2,3,4),true,(84227/250000)⟩, ⟨areaIndex (1,5,7),true,(318103/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[149, 106, 146, 0, 99],⟨areaIndex (5,7,9),true,(23631/200000)⟩⟩, .regular ⟨.polynomial 11,[130, 141, 126, 57, 128, 142, 99],⟨areaIndex (4,5,7),true,(25253/125000)⟩⟩,
   .regular ⟨.polynomial 13,[159, 139, 11, 163, 153, 15, 94],⟨areaIndex (0,2,6),true,(164279/1000000)⟩⟩, .regular ⟨.polynomial 52,[63, 140, 30, 164, 154, 144, 95],⟨areaIndex (0,3,6),true,(175947/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 129, 11, 17, 144, 133, 51],⟨areaIndex (1,4,7),true,(9779/50000)⟩⟩, .regular ⟨.polynomial 53,[42, 132, 127, 12, 135, 36, 35],⟨areaIndex (4,7,9),true,(3211/20000)⟩⟩,
   .regular ⟨.polynomial 17,[161, 114, 155, 122, 21, 116, 90],⟨areaIndex (0,4,8),true,(203051/1000000)⟩⟩, .regular ⟨.polynomial 18,[148, 115, 142, 123, 19, 117, 91],⟨areaIndex (1,4,8),true,(163/800)⟩⟩,
   .regular ⟨.polynomial 19,[24, 116, 16, 124, 138, 118, 92],⟨areaIndex (2,4,8),true,(126699/1000000)⟩⟩, .regular ⟨.polynomial 20,[172, 8, 149, 158, 35, 60, 99],⟨areaIndex (0,3,7),true,(129903/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[172, 10, 161, 145, 170, 12, 110],⟨areaIndex (1,4,6),true,(114567/1000000)⟩⟩, .regular ⟨.polynomial 55,[27, 117, 12, 131, 137, 33, 41],⟨areaIndex (5,7,9),true,(62043/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(62043/500000)⟩, ⟨areaIndex (1,4,6),true,(114567/1000000)⟩, ⟨areaIndex (0,3,7),true,(129903/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126699/1000000)⟩, ⟨areaIndex (1,4,8),true,(163/800)⟩, ⟨areaIndex (0,4,8),true,(203051/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3211/20000)⟩, ⟨areaIndex (1,4,7),true,(9779/50000)⟩, ⟨areaIndex (0,3,6),true,(175947/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(164279/1000000)⟩, ⟨areaIndex (4,5,7),true,(25253/125000)⟩, ⟨areaIndex (5,7,9),true,(23631/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[130, 29, 141, 124, 28, 120, 101],⟨areaIndex (5,8,9),true,(5967/31250)⟩⟩, .regular ⟨.polynomial 23,[167, 6, 129],⟨areaIndex (0,3,4),true,(389051/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 160, 36],⟨areaIndex (0,3,9),true,(95067/250000)⟩⟩, .regular ⟨.polynomial 56,[51, 155, 20],⟨areaIndex (1,2,3),true,(22273/62500)⟩⟩,
   .regular ⟨.polynomial 25,[52, 11, 143],⟨areaIndex (1,2,4),true,(2039/5000)⟩⟩, .regular ⟨.polynomial 27,[98, 9, 133],⟨areaIndex (1,3,4),true,(196003/500000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 9, 134],⟨areaIndex (2,3,4),true,(85549/250000)⟩⟩, .regular ⟨.polynomial 30,[144, 139, 7],⟨areaIndex (2,5,9),true,(155043/500000)⟩⟩,
   .regular ⟨.polynomial 32,[134, 132, 7],⟨areaIndex (3,5,9),true,(23559/62500)⟩⟩, .regular ⟨.polynomial 57,[5],⟨areaIndex (1,2,5),true,(22273/62500)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(164451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[128, 149, 173, 20, 172, 3],⟨areaIndex (5,6,9),true,(120349/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(120349/1000000)⟩, ⟨areaIndex (2,4,5),false,(164451/250000)⟩, ⟨areaIndex (1,2,5),true,(22273/62500)⟩,
   ⟨areaIndex (3,5,9),true,(23559/62500)⟩, ⟨areaIndex (2,5,9),true,(155043/500000)⟩, ⟨areaIndex (2,3,4),true,(85549/250000)⟩,
   ⟨areaIndex (1,3,4),true,(196003/500000)⟩, ⟨areaIndex (1,2,4),true,(2039/5000)⟩, ⟨areaIndex (1,2,3),true,(22273/62500)⟩,
   ⟨areaIndex (0,3,9),true,(95067/250000)⟩, ⟨areaIndex (0,3,4),true,(389051/1000000)⟩, ⟨areaIndex (5,8,9),true,(5967/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[128, 138, 45, 178, 50, 164, 35],⟨areaIndex (1,7,8),true,(5889/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[128, 136, 175, 176, 51, 20, 36],⟨areaIndex (1,6,7),true,(75543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[129, 137, 176, 177, 11, 141, 5],⟨areaIndex (3,6,9),true,(38799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[129, 21, 173, 59, 191, 10, 170],⟨areaIndex (1,2,7),true,(126263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,8, true⟩,[53, 135, 56, 178, 21, 138, 62],⟨areaIndex (4,6,8),true,(111339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[129, 5, 43, 179, 193, 7, 172],⟨areaIndex (1,2,6),true,(93421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[129, 136, 176, 58, 23, 1, 138],⟨areaIndex (4,7,8),true,(27911/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[129, 36, 171, 3, 193, 188, 17],⟨areaIndex (0,4,7),true,(58283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[129, 158, 169, 2, 167, 12],⟨areaIndex (5,6,9),true,(120353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[129, 53, 8, 5, 22, 42, 4],⟨areaIndex (4,6,7),true,(153079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[125, 28, 167, 29, 194, 185, 48],⟨areaIndex (0,6,7),true,(17897/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[12, 33, 160, 162, 140, 138],⟨areaIndex (0,5,7),false,(639951/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(639951/1000000)⟩, ⟨areaIndex (0,6,7),true,(17897/125000)⟩, ⟨areaIndex (4,6,7),true,(153079/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(120353/1000000)⟩, ⟨areaIndex (0,4,7),true,(58283/250000)⟩, ⟨areaIndex (4,7,8),true,(27911/250000)⟩,
   ⟨areaIndex (1,2,6),true,(93421/500000)⟩, ⟨areaIndex (4,6,8),true,(111339/1000000)⟩, ⟨areaIndex (1,2,7),true,(126263/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(38799/125000)⟩, ⟨areaIndex (1,6,7),true,(75543/500000)⟩, ⟨areaIndex (1,7,8),true,(5889/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 161, 163, 17, 52],⟨areaIndex (2,3,7),true,(147629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 35, 162, 164, 84, 155],⟨areaIndex (3,5,7),false,(63739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 36, 163, 165, 168, 153, 17],⟨areaIndex (3,7,9),true,(1993/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[124, 147, 151, 155, 35, 190, 53],⟨areaIndex (0,6,8),true,(149727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[125, 148, 152, 156, 3, 167, 160],⟨areaIndex (2,7,8),true,(12901/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[126, 149, 153, 157, 42, 152, 8],⟨areaIndex (5,6,8),true,(56407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[127, 150, 154, 158, 48, 40, 30],⟨areaIndex (5,7,8),true,(182699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 156, 157, 59, 6],⟨areaIndex (2,3,8),true,(123969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 157, 158, 174, 24, 164],⟨areaIndex (2,8,9),true,(62337/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 158],⟨areaIndex (2,3,5),true,(351529/500000)⟩⟩,
   .regular ⟨.polynomial 39,[36, 192, 7],⟨areaIndex (0,3,9),true,(382343/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 193, 153],⟨areaIndex (0,6,9),true,(41147/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(41147/125000)⟩, ⟨areaIndex (0,3,9),true,(382343/1000000)⟩, ⟨areaIndex (2,3,5),true,(351529/500000)⟩,
   ⟨areaIndex (2,8,9),true,(62337/500000)⟩, ⟨areaIndex (2,3,8),true,(123969/1000000)⟩, ⟨areaIndex (5,7,8),true,(182699/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(56407/500000)⟩, ⟨areaIndex (2,7,8),true,(12901/125000)⟩, ⟨areaIndex (0,6,8),true,(149727/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1993/12500)⟩, ⟨areaIndex (3,5,7),false,(63739/100000)⟩, ⟨areaIndex (2,3,7),true,(147629/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 58,[20, 188, 11],⟨areaIndex (1,2,3),true,(91723/250000)⟩⟩, .regular ⟨.polynomial 41,[19, 186, 175],⟨areaIndex (1,2,5),true,(186421/500000)⟩⟩,
   .regular ⟨.polynomial 42,[190, 183, 11],⟨areaIndex (1,3,9),true,(2159/6250)⟩⟩, .regular ⟨.polynomial 43,[188, 25, 158],⟨areaIndex (1,5,7),true,(168543/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 43, 168],⟨areaIndex (2,3,4),true,(85917/250000)⟩⟩, .regular ⟨.polynomial 45,[180, 176, 19],⟨areaIndex (2,4,6),true,(339079/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[170, 167, 23],⟨areaIndex (3,4,7),true,(74411/250000)⟩⟩, .regular ⟨.polynomial 48,[169, 168, 12],⟨areaIndex (3,5,7),true,(368699/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 8, 9, 207, 158],⟨areaIndex (0,3,6),true,(185907/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 182, 11, 184, 34],⟨areaIndex (2,3,7),true,(29597/200000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 180, 188, 4, 88],⟨areaIndex (2,4,9),true,(20611/125000)⟩⟩, .regular ⟨.polynomial 50,[13, 172, 1, 173, 21],⟨areaIndex (2,3,8),true,(124173/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(124173/1000000)⟩, ⟨areaIndex (2,4,9),true,(20611/125000)⟩, ⟨areaIndex (2,3,7),true,(29597/200000)⟩,
   ⟨areaIndex (0,3,6),true,(185907/1000000)⟩, ⟨areaIndex (3,5,7),true,(368699/1000000)⟩, ⟨areaIndex (3,4,7),true,(74411/250000)⟩,
   ⟨areaIndex (2,4,6),true,(339079/1000000)⟩, ⟨areaIndex (2,3,4),true,(85917/250000)⟩, ⟨areaIndex (1,5,7),true,(168543/500000)⟩,
   ⟨areaIndex (1,3,9),true,(2159/6250)⟩, ⟨areaIndex (1,2,5),true,(186421/500000)⟩, ⟨areaIndex (1,2,3),true,(91723/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[189, 175, 1, 178, 149],⟨areaIndex (4,5,9),true,(52629/250000)⟩⟩, .regular ⟨.polynomial 5,[202, 187, 198, 15, 158],⟨areaIndex (3,5,6),true,(859/5000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 212, 16, 222, 12, 5, 156],⟨areaIndex (0,2,6),true,(34099/200000)⟩⟩, .regular ⟨.polynomial 11,[192, 203, 188, 45, 190, 204, 161],⟨areaIndex (4,5,7),true,(101509/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 189, 9, 14, 204, 193, 111],⟨areaIndex (1,4,7),true,(202819/1000000)⟩⟩, .regular ⟨.polynomial 53,[38, 192, 187, 10, 195, 31, 95],⟨areaIndex (4,7,9),true,(163241/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 174, 215, 182, 19, 176, 150],⟨areaIndex (0,4,8),true,(102033/500000)⟩⟩, .regular ⟨.polynomial 18,[208, 175, 202, 183, 16, 177, 151],⟨areaIndex (1,4,8),true,(203989/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 176, 48, 184, 198, 178, 152],⟨areaIndex (2,4,8),true,(7969/62500)⟩⟩, .regular ⟨.polynomial 20,[232, 57, 209, 218, 95, 48, 159],⟨areaIndex (0,3,7),true,(131633/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[232, 37, 221, 205, 230, 9, 170],⟨areaIndex (1,4,6),true,(57367/500000)⟩⟩, .regular ⟨.polynomial 55,[25, 177, 9, 191, 197, 32, 101],⟨areaIndex (5,7,9),true,(31119/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31119/250000)⟩, ⟨areaIndex (1,4,6),true,(57367/500000)⟩, ⟨areaIndex (0,3,7),true,(131633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(7969/62500)⟩, ⟨areaIndex (1,4,8),true,(203989/1000000)⟩, ⟨areaIndex (0,4,8),true,(102033/500000)⟩,
   ⟨areaIndex (4,7,9),true,(163241/1000000)⟩, ⟨areaIndex (1,4,7),true,(202819/1000000)⟩, ⟨areaIndex (4,5,7),true,(101509/500000)⟩,
   ⟨areaIndex (0,2,6),true,(34099/200000)⟩, ⟨areaIndex (3,5,6),true,(859/5000)⟩, ⟨areaIndex (4,5,9),true,(52629/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[190, 27, 201, 184, 26, 180, 161],⟨areaIndex (5,8,9),true,(19129/100000)⟩⟩, .regular ⟨.polynomial 23,[227, 6, 189],⟨areaIndex (0,3,4),true,(195033/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 220, 35],⟨areaIndex (0,3,9),true,(384073/1000000)⟩⟩, .regular ⟨.polynomial 25,[47, 10, 202],⟨areaIndex (1,2,4),true,(211041/500000)⟩⟩,
   .regular ⟨.polynomial 27,[157, 8, 192],⟨areaIndex (1,3,4),true,(78449/200000)⟩⟩, .regular ⟨.polynomial 28,[17, 8, 193],⟨areaIndex (2,3,4),true,(344677/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 198, 6],⟨areaIndex (2,5,9),true,(77619/250000)⟩⟩, .regular ⟨.polynomial 32,[193, 191, 6],⟨areaIndex (3,5,9),true,(37729/100000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(655323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[186, 207, 231, 18, 230, 2],⟨areaIndex (5,6,9),true,(24079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[186, 196, 103, 236, 108, 222, 30],⟨areaIndex (1,7,8),true,(59893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[186, 194, 233, 234, 8, 198, 3],⟨areaIndex (3,6,9),true,(155523/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(155523/500000)⟩, ⟨areaIndex (1,7,8),true,(59893/500000)⟩, ⟨areaIndex (5,6,9),true,(24079/200000)⟩,
   ⟨areaIndex (2,4,5),false,(655323/1000000)⟩, ⟨areaIndex (3,5,9),true,(37729/100000)⟩, ⟨areaIndex (2,5,9),true,(77619/250000)⟩,
   ⟨areaIndex (2,3,4),true,(344677/1000000)⟩, ⟨areaIndex (1,3,4),true,(78449/200000)⟩, ⟨areaIndex (1,2,4),true,(211041/500000)⟩,
   ⟨areaIndex (0,3,9),true,(384073/1000000)⟩, ⟨areaIndex (0,3,4),true,(195033/500000)⟩, ⟨areaIndex (5,8,9),true,(19129/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[186, 18, 230, 52, 248, 8, 227],⟨areaIndex (1,2,7),true,(31943/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,8, true⟩,[49, 192, 50, 235, 18, 195, 54],⟨areaIndex (4,6,8),true,(111849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[169, 44, 46, 236, 112, 34, 3],⟨areaIndex (1,6,7),true,(77681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[187, 5, 39, 237, 251, 37, 230],⟨areaIndex (1,2,6),true,(98831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[187, 194, 234, 53, 21, 2, 196],⟨areaIndex (4,7,8),true,(55933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[187, 31, 229, 4, 251, 246, 15],⟨areaIndex (0,4,7),true,(11693/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[187, 216, 227, 2, 225, 11],⟨areaIndex (5,6,9),true,(301/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[187, 50, 8, 6, 20, 37, 5],⟨areaIndex (4,6,7),true,(77681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[183, 26, 225, 27, 252, 243, 44],⟨areaIndex (0,6,7),true,(29741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[12, 29, 218, 220, 198, 196],⟨areaIndex (0,5,7),false,(639437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 30, 219, 221, 16, 48],⟨areaIndex (2,3,7),true,(148689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 31, 220, 222, 142, 213],⟨areaIndex (3,5,7),false,(636369/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(636369/1000000)⟩, ⟨areaIndex (2,3,7),true,(148689/1000000)⟩, ⟨areaIndex (0,5,7),false,(639437/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(29741/200000)⟩, ⟨areaIndex (4,6,7),true,(77681/500000)⟩, ⟨areaIndex (5,6,9),true,(301/2500)⟩,
   ⟨areaIndex (0,4,7),true,(11693/50000)⟩, ⟨areaIndex (4,7,8),true,(55933/500000)⟩, ⟨areaIndex (1,2,6),true,(98831/500000)⟩,
   ⟨areaIndex (1,6,7),true,(77681/500000)⟩, ⟨areaIndex (4,6,8),true,(111849/1000000)⟩, ⟨areaIndex (1,2,7),true,(31943/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 32, 221, 223, 226, 211, 16],⟨areaIndex (3,7,9),true,(159741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[182, 205, 209, 213, 40, 248, 49],⟨areaIndex (0,6,8),true,(77249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 206, 210, 214, 3, 225, 218],⟨areaIndex (2,7,8),true,(51703/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[184, 207, 211, 215, 37, 210, 8],⟨areaIndex (5,6,8),true,(56423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[185, 208, 212, 216, 44, 36, 28],⟨areaIndex (5,7,8),true,(184793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 214, 215, 55, 6],⟨areaIndex (2,3,8),true,(4979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 215, 216, 232, 23, 222],⟨areaIndex (2,8,9),true,(62391/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 216],⟨areaIndex (2,3,5),true,(87907/125000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 250, 7],⟨areaIndex (0,3,9),true,(192187/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 251, 211],⟨areaIndex (0,6,9),true,(66941/200000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 243, 232],⟨areaIndex (1,2,5),true,(191831/500000)⟩⟩, .regular ⟨.polynomial 42,[247, 240, 10],⟨areaIndex (1,3,9),true,(345741/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(345741/1000000)⟩, ⟨areaIndex (1,2,5),true,(191831/500000)⟩, ⟨areaIndex (0,6,9),true,(66941/200000)⟩,
   ⟨areaIndex (0,3,9),true,(192187/500000)⟩, ⟨areaIndex (2,3,5),true,(87907/125000)⟩, ⟨areaIndex (2,8,9),true,(62391/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4979/40000)⟩, ⟨areaIndex (5,7,8),true,(184793/1000000)⟩, ⟨areaIndex (5,6,8),true,(56423/500000)⟩,
   ⟨areaIndex (2,7,8),true,(51703/500000)⟩, ⟨areaIndex (0,6,8),true,(77249/500000)⟩, ⟨areaIndex (3,7,9),true,(159741/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[245, 21, 215],⟨areaIndex (1,5,7),true,(170681/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 40, 225],⟨areaIndex (2,3,4),true,(344979/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 233, 18],⟨areaIndex (2,4,6),true,(170681/500000)⟩⟩, .regular ⟨.polynomial 47,[227, 224, 22],⟨areaIndex (3,4,7),true,(148933/500000)⟩⟩,
   .regular ⟨.polynomial 48,[226, 225, 11],⟨areaIndex (3,5,7),true,(370793/1000000)⟩⟩, .regular ⟨.polynomial 59,[39, 7, 8, 264, 215],⟨areaIndex (0,3,6),true,(23619/125000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 239, 10, 241, 33],⟨areaIndex (2,3,7),true,(3719/25000)⟩⟩, .regular ⟨.polynomial 49,[5, 237, 245, 4, 145],⟨areaIndex (2,4,9),true,(41409/250000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 229, 1, 230, 20],⟨areaIndex (2,3,8),true,(24903/200000)⟩⟩, .regular ⟨.polynomial 51,[246, 232, 1, 235, 206],⟨areaIndex (4,5,9),true,(210633/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[259, 244, 255, 14, 215],⟨areaIndex (3,5,6),true,(171823/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 13, 40, 279, 262, 269, 209],⟨areaIndex (0,2,6),true,(43897/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(43897/250000)⟩, ⟨areaIndex (3,5,6),true,(171823/1000000)⟩, ⟨areaIndex (4,5,9),true,(210633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(24903/200000)⟩, ⟨areaIndex (2,4,9),true,(41409/250000)⟩, ⟨areaIndex (2,3,7),true,(3719/25000)⟩,
   ⟨areaIndex (0,3,6),true,(23619/125000)⟩, ⟨areaIndex (3,5,7),true,(370793/1000000)⟩, ⟨areaIndex (3,4,7),true,(148933/500000)⟩,
   ⟨areaIndex (2,4,6),true,(170681/500000)⟩, ⟨areaIndex (2,3,4),true,(344979/1000000)⟩, ⟨areaIndex (1,5,7),true,(170681/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[249, 260, 245, 43, 247, 261, 218],⟨areaIndex (4,5,7),true,(4061/20000)⟩⟩, .regular ⟨.polynomial 14,[44, 246, 9, 14, 261, 250, 168],⟨areaIndex (1,4,7),true,(25811/125000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 249, 244, 10, 252, 30, 152],⟨areaIndex (4,7,9),true,(6547/40000)⟩⟩, .regular ⟨.polynomial 17,[278, 231, 272, 239, 18, 233, 207],⟨areaIndex (0,4,8),true,(2043/10000)⟩⟩,
   .regular ⟨.polynomial 18,[265, 232, 259, 240, 16, 234, 208],⟨areaIndex (1,4,8),true,(25503/125000)⟩⟩, .regular ⟨.polynomial 19,[21, 233, 46, 241, 255, 235, 209],⟨areaIndex (2,4,8),true,(31893/250000)⟩⟩,
   .regular ⟨.polynomial 20,[289, 54, 266, 275, 152, 46, 216],⟨areaIndex (0,3,7),true,(131741/1000000)⟩⟩, .regular ⟨.polynomial 54,[289, 36, 278, 262, 287, 9, 227],⟨areaIndex (1,4,6),true,(57377/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 234, 9, 248, 254, 31, 158],⟨areaIndex (5,7,9),true,(124539/1000000)⟩⟩, .regular ⟨.polynomial 22,[247, 26, 258, 241, 25, 237, 218],⟨areaIndex (5,8,9),true,(95669/500000)⟩⟩,
   .regular ⟨.polynomial 23,[284, 6, 246],⟨areaIndex (0,3,4),true,(3903/10000)⟩⟩, .regular ⟨.polynomial 24,[4, 277, 34],⟨areaIndex (0,3,9),true,(192241/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(192241/500000)⟩, ⟨areaIndex (0,3,4),true,(3903/10000)⟩, ⟨areaIndex (5,8,9),true,(95669/500000)⟩,
   ⟨areaIndex (5,7,9),true,(124539/1000000)⟩, ⟨areaIndex (1,4,6),true,(57377/500000)⟩, ⟨areaIndex (0,3,7),true,(131741/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(31893/250000)⟩, ⟨areaIndex (1,4,8),true,(25503/125000)⟩, ⟨areaIndex (0,4,8),true,(2043/10000)⟩,
   ⟨areaIndex (4,7,9),true,(6547/40000)⟩, ⟨areaIndex (1,4,7),true,(25811/125000)⟩, ⟨areaIndex (4,5,7),true,(4061/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[47, 10, 259],⟨areaIndex (1,2,4),true,(21363/50000)⟩⟩, .regular ⟨.polynomial 27,[214, 8, 249],⟨areaIndex (1,3,4),true,(9807/25000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 8, 250],⟨areaIndex (2,3,4),true,(345087/1000000)⟩⟩, .regular ⟨.polynomial 30,[260, 255, 6],⟨areaIndex (2,5,9),true,(310539/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[250, 248, 6],⟨areaIndex (3,5,9),true,(188669/500000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(654913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[243, 264, 288, 18, 287, 2],⟨areaIndex (5,6,9),true,(120403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[243, 253, 160, 293, 165, 279, 30],⟨areaIndex (1,7,8),true,(60119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[243, 251, 290, 291, 8, 255, 3],⟨areaIndex (3,6,9),true,(155559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 18, 287, 51, 305, 8, 284],⟨areaIndex (1,2,7),true,(128319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,8, true⟩,[48, 249, 49, 292, 18, 252, 53],⟨areaIndex (4,6,8),true,(111931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[226, 43, 45, 293, 169, 34, 3],⟨areaIndex (1,6,7),true,(157987/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(157987/1000000)⟩, ⟨areaIndex (4,6,8),true,(111931/1000000)⟩, ⟨areaIndex (1,2,7),true,(128319/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(155559/500000)⟩, ⟨areaIndex (1,7,8),true,(60119/500000)⟩, ⟨areaIndex (5,6,9),true,(120403/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(654913/1000000)⟩, ⟨areaIndex (3,5,9),true,(188669/500000)⟩, ⟨areaIndex (2,5,9),true,(310539/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(345087/1000000)⟩, ⟨areaIndex (1,3,4),true,(9807/25000)⟩, ⟨areaIndex (1,2,4),true,(21363/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[244, 5, 38, 294, 308, 37, 287],⟨areaIndex (1,2,6),true,(40707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[244, 251, 291, 52, 21, 2, 253],⟨areaIndex (4,7,8),true,(111911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[244, 31, 286, 4, 308, 303, 15],⟨areaIndex (0,4,7),true,(2341/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[244, 273, 284, 2, 282, 11],⟨areaIndex (5,6,9),true,(120407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[244, 49, 8, 6, 20, 37, 5],⟨areaIndex (4,6,7),true,(9751/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[240, 26, 282, 27, 309, 300, 43],⟨areaIndex (0,6,7),true,(472/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[12, 29, 275, 277, 255, 253],⟨areaIndex (0,5,7),false,(639351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 30, 276, 278, 16, 47],⟨areaIndex (2,3,7),true,(37217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 31, 277, 279, 199, 270],⟨areaIndex (3,5,7),false,(3181/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 32, 278, 280, 283, 268, 16],⟨areaIndex (3,7,9),true,(159789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[239, 262, 266, 270, 40, 305, 48],⟨areaIndex (0,6,8),true,(1561/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[240, 263, 267, 271, 3, 282, 275],⟨areaIndex (2,7,8),true,(1293/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1293/12500)⟩, ⟨areaIndex (0,6,8),true,(1561/10000)⟩, ⟨areaIndex (3,7,9),true,(159789/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(3181/5000)⟩, ⟨areaIndex (2,3,7),true,(37217/250000)⟩, ⟨areaIndex (0,5,7),false,(639351/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(472/3125)⟩, ⟨areaIndex (4,6,7),true,(9751/62500)⟩, ⟨areaIndex (5,6,9),true,(120407/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2341/10000)⟩, ⟨areaIndex (4,7,8),true,(111911/1000000)⟩, ⟨areaIndex (1,2,6),true,(40707/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[241, 264, 268, 272, 37, 267, 8],⟨areaIndex (5,6,8),true,(112851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[242, 265, 269, 273, 44, 36, 28],⟨areaIndex (5,7,8),true,(18523/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 271, 272, 54, 6],⟨areaIndex (2,3,8),true,(124563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 272, 273, 289, 23, 279],⟨areaIndex (2,8,9),true,(124799/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 273],⟨areaIndex (2,3,5),true,(70329/100000)⟩⟩, .regular ⟨.polynomial 39,[34, 307, 7],⟨areaIndex (0,3,9),true,(38453/100000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 308, 268],⟨areaIndex (0,6,9),true,(4213/12500)⟩⟩, .regular ⟨.polynomial 41,[18, 300, 289],⟨areaIndex (1,2,5),true,(77907/200000)⟩⟩,
   .regular ⟨.polynomial 42,[304, 297, 10],⟨areaIndex (1,3,9),true,(345789/1000000)⟩⟩, .regular ⟨.polynomial 43,[302, 21, 272],⟨areaIndex (1,5,7),true,(343987/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 40, 282],⟨areaIndex (2,3,4),true,(69027/200000)⟩⟩, .regular ⟨.polynomial 45,[294, 290, 18],⟨areaIndex (2,4,6),true,(5344/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(5344/15625)⟩, ⟨areaIndex (2,3,4),true,(69027/200000)⟩, ⟨areaIndex (1,5,7),true,(343987/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(345789/1000000)⟩, ⟨areaIndex (1,2,5),true,(77907/200000)⟩, ⟨areaIndex (0,6,9),true,(4213/12500)⟩,
   ⟨areaIndex (0,3,9),true,(38453/100000)⟩, ⟨areaIndex (2,3,5),true,(70329/100000)⟩, ⟨areaIndex (2,8,9),true,(124799/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(124563/1000000)⟩, ⟨areaIndex (5,7,8),true,(18523/100000)⟩, ⟨areaIndex (5,6,8),true,(112851/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[284, 281, 22],⟨areaIndex (3,4,7),true,(297911/1000000)⟩⟩, .regular ⟨.polynomial 48,[283, 282, 11],⟨areaIndex (3,5,7),true,(37123/100000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 7, 8, 321, 272],⟨areaIndex (0,3,6),true,(190093/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 296, 10, 298, 33],⟨areaIndex (2,3,7),true,(1861/12500)⟩⟩,
   .regular ⟨.polynomial 49,[5, 294, 302, 4, 202],⟨areaIndex (2,4,9),true,(165771/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 286, 1, 287, 20],⟨areaIndex (2,3,8),true,(12457/100000)⟩⟩,
   .regular ⟨.polynomial 51,[303, 289, 1, 292, 263],⟨areaIndex (4,5,9),true,(42131/200000)⟩⟩, .regular ⟨.polynomial 5,[316, 301, 312, 14, 272],⟨areaIndex (3,5,6),true,(171827/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[305, 316, 301, 42, 303, 317, 274],⟨areaIndex (4,5,7),true,(40611/200000)⟩⟩, .regular ⟨.polynomial 14,[43, 302, 8, 13, 317, 306, 224],⟨areaIndex (1,4,7),true,(208439/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[37, 305, 300, 9, 308, 29, 208],⟨areaIndex (4,7,9),true,(81889/500000)⟩⟩, .regular ⟨.polynomial 17,[334, 287, 328, 295, 17, 289, 263],⟨areaIndex (0,4,8),true,(102159/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(102159/500000)⟩, ⟨areaIndex (4,7,9),true,(81889/500000)⟩, ⟨areaIndex (1,4,7),true,(208439/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(40611/200000)⟩, ⟨areaIndex (3,5,6),true,(171827/1000000)⟩, ⟨areaIndex (4,5,9),true,(42131/200000)⟩,
   ⟨areaIndex (2,3,8),true,(12457/100000)⟩, ⟨areaIndex (2,4,9),true,(165771/1000000)⟩, ⟨areaIndex (2,3,7),true,(1861/12500)⟩,
   ⟨areaIndex (0,3,6),true,(190093/1000000)⟩, ⟨areaIndex (3,5,7),true,(37123/100000)⟩, ⟨areaIndex (3,4,7),true,(297911/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[321, 288, 315, 296, 15, 290, 264],⟨areaIndex (1,4,8),true,(20403/100000)⟩⟩, .regular ⟨.polynomial 19,[20, 289, 45, 297, 311, 291, 265],⟨areaIndex (2,4,8),true,(127583/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[345, 53, 322, 331, 208, 45, 272],⟨areaIndex (0,3,7),true,(131757/1000000)⟩⟩, .regular ⟨.polynomial 54,[345, 35, 334, 318, 343, 8, 283],⟨areaIndex (1,4,6),true,(114757/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 290, 8, 304, 310, 30, 214],⟨areaIndex (5,7,9),true,(124549/1000000)⟩⟩, .regular ⟨.polynomial 22,[303, 25, 314, 297, 24, 293, 274],⟨areaIndex (5,8,9),true,(95673/500000)⟩⟩,
   .regular ⟨.polynomial 23,[340, 6, 302],⟨areaIndex (0,3,4),true,(195159/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 333, 33],⟨areaIndex (0,3,9),true,(192273/500000)⟩⟩,
   .regular ⟨.polynomial 25,[46, 10, 315],⟨areaIndex (1,2,4),true,(214879/500000)⟩⟩, .regular ⟨.polynomial 27,[270, 8, 305],⟨areaIndex (1,3,4),true,(196143/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 8, 306],⟨areaIndex (2,3,4),true,(345153/1000000)⟩⟩, .regular ⟨.polynomial 30,[316, 311, 6],⟨areaIndex (2,5,9),true,(310549/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(310549/1000000)⟩, ⟨areaIndex (2,3,4),true,(345153/1000000)⟩, ⟨areaIndex (1,3,4),true,(196143/500000)⟩,
   ⟨areaIndex (1,2,4),true,(214879/500000)⟩, ⟨areaIndex (0,3,9),true,(192273/500000)⟩, ⟨areaIndex (0,3,4),true,(195159/500000)⟩,
   ⟨areaIndex (5,8,9),true,(95673/500000)⟩, ⟨areaIndex (5,7,9),true,(124549/1000000)⟩, ⟨areaIndex (1,4,6),true,(114757/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(131757/1000000)⟩, ⟨areaIndex (2,4,8),true,(127583/1000000)⟩, ⟨areaIndex (1,4,8),true,(20403/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[306, 304, 6],⟨areaIndex (3,5,9),true,(188673/500000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(654847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[298, 308, 215, 348, 220, 334, 28],⟨areaIndex (1,7,8),true,(24103/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[298, 306, 345, 346, 7, 310, 2],⟨areaIndex (3,6,9),true,(311129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[298, 17, 342, 49, 360, 7, 339],⟨areaIndex (1,2,7),true,(128583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,8, true⟩,[46, 304, 47, 347, 17, 307, 51],⟨areaIndex (4,6,8),true,(111943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[281, 41, 43, 348, 224, 32, 3],⟨areaIndex (1,6,7),true,(79583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[299, 51, 36, 349, 363, 35, 342],⟨areaIndex (1,2,6),true,(41311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[299, 306, 346, 50, 20, 2, 308],⟨areaIndex (4,7,8),true,(27979/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[299, 29, 341, 4, 363, 358, 14],⟨areaIndex (0,4,7),true,(234199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[299, 328, 339, 2, 337, 10],⟨areaIndex (5,6,9),true,(15051/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[299, 47, 8, 6, 19, 35, 5],⟨areaIndex (4,6,7),true,(156249/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(156249/1000000)⟩, ⟨areaIndex (5,6,9),true,(15051/125000)⟩, ⟨areaIndex (0,4,7),true,(234199/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(27979/250000)⟩, ⟨areaIndex (1,2,6),true,(41311/200000)⟩, ⟨areaIndex (1,6,7),true,(79583/500000)⟩,
   ⟨areaIndex (4,6,8),true,(111943/1000000)⟩, ⟨areaIndex (1,2,7),true,(128583/1000000)⟩, ⟨areaIndex (3,6,9),true,(311129/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24103/200000)⟩, ⟨areaIndex (2,4,5),false,(654847/1000000)⟩, ⟨areaIndex (3,5,9),true,(188673/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[295, 25, 337, 26, 364, 355, 41],⟨areaIndex (0,6,7),true,(30431/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[11, 28, 330, 332, 310, 308],⟨areaIndex (0,5,7),false,(639337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 29, 331, 333, 15, 45],⟨areaIndex (2,3,7),true,(148897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 30, 332, 334, 254, 325],⟨areaIndex (3,5,7),false,(159043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 31, 333, 335, 338, 323, 15],⟨areaIndex (3,7,9),true,(159797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[294, 317, 321, 325, 38, 360, 46],⟨areaIndex (0,6,8),true,(156749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[295, 318, 322, 326, 3, 337, 330],⟨areaIndex (2,7,8),true,(20689/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[296, 319, 323, 327, 35, 322, 8],⟨areaIndex (5,6,8),true,(28213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[297, 320, 324, 328, 42, 35, 27],⟨areaIndex (5,7,8),true,(185319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 326, 327, 52, 6],⟨areaIndex (2,3,8),true,(62289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 327, 328, 344, 22, 334],⟨areaIndex (2,8,9),true,(62401/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 328],⟨areaIndex (2,3,5),true,(140659/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140659/200000)⟩, ⟨areaIndex (2,8,9),true,(62401/500000)⟩, ⟨areaIndex (2,3,8),true,(62289/500000)⟩,
   ⟨areaIndex (5,7,8),true,(185319/1000000)⟩, ⟨areaIndex (5,6,8),true,(28213/250000)⟩, ⟨areaIndex (2,7,8),true,(20689/200000)⟩,
   ⟨areaIndex (0,6,8),true,(156749/1000000)⟩, ⟨areaIndex (3,7,9),true,(159797/1000000)⟩, ⟨areaIndex (3,5,7),false,(159043/250000)⟩,
   ⟨areaIndex (2,3,7),true,(148897/1000000)⟩, ⟨areaIndex (0,5,7),false,(639337/1000000)⟩, ⟨areaIndex (0,6,7),true,(30431/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[33, 362, 7],⟨areaIndex (0,3,9),true,(192277/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 363, 323],⟨areaIndex (0,6,9),true,(67631/200000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 355, 344],⟨areaIndex (1,2,5),true,(78511/200000)⟩⟩, .regular ⟨.polynomial 42,[359, 352, 10],⟨areaIndex (1,3,9),true,(345797/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[357, 21, 327],⟨areaIndex (1,5,7),true,(172583/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 39, 337],⟨areaIndex (2,3,4),true,(345161/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[349, 345, 18],⟨areaIndex (2,4,6),true,(342249/1000000)⟩⟩, .regular ⟨.polynomial 47,[339, 336, 22],⟨areaIndex (3,4,7),true,(74479/250000)⟩⟩,
   .regular ⟨.polynomial 48,[338, 337, 11],⟨areaIndex (3,5,7),true,(371319/1000000)⟩⟩, .regular ⟨.polynomial 59,[38, 7, 8, 376, 327],⟨areaIndex (0,3,6),true,(190597/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 351, 10, 353, 32],⟨areaIndex (2,3,7),true,(148899/1000000)⟩⟩, .regular ⟨.polynomial 49,[5, 349, 357, 4, 257],⟨areaIndex (2,4,9),true,(10363/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(10363/62500)⟩, ⟨areaIndex (2,3,7),true,(148899/1000000)⟩, ⟨areaIndex (0,3,6),true,(190597/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(371319/1000000)⟩, ⟨areaIndex (3,4,7),true,(74479/250000)⟩, ⟨areaIndex (2,4,6),true,(342249/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(345161/1000000)⟩, ⟨areaIndex (1,5,7),true,(172583/500000)⟩, ⟨areaIndex (1,3,9),true,(345797/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(78511/200000)⟩, ⟨areaIndex (0,6,9),true,(67631/200000)⟩, ⟨areaIndex (0,3,9),true,(192277/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[12, 341, 1, 342, 20],⟨areaIndex (2,3,8),true,(124579/1000000)⟩⟩, .regular ⟨.polynomial 51,[358, 344, 1, 347, 318],⟨areaIndex (4,5,9),true,(10533/50000)⟩⟩,
   .regular ⟨.polynomial 5,[371, 356, 367, 14, 327],⟨areaIndex (3,5,6),true,(42957/250000)⟩⟩, .regular ⟨.polynomial 11,[360, 371, 356, 41, 358, 372, 329],⟨areaIndex (4,5,7),true,(12691/62500)⟩⟩,
   .regular ⟨.polynomial 14,[42, 357, 8, 13, 372, 361, 279],⟨areaIndex (1,4,7),true,(104717/500000)⟩⟩, .regular ⟨.polynomial 53,[37, 360, 355, 9, 363, 29, 263],⟨areaIndex (4,7,9),true,(16381/100000)⟩⟩,
   .regular ⟨.polynomial 17,[389, 342, 383, 350, 17, 344, 318],⟨areaIndex (0,4,8),true,(204321/1000000)⟩⟩, .regular ⟨.polynomial 18,[376, 343, 370, 351, 15, 345, 319],⟨areaIndex (1,4,8),true,(204031/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 344, 44, 352, 366, 346, 320],⟨areaIndex (2,4,8),true,(25517/200000)⟩⟩, .regular ⟨.polynomial 20,[400, 52, 377, 386, 263, 44, 327],⟨areaIndex (0,3,7),true,(1647/12500)⟩⟩,
   .regular ⟨.polynomial 54,[400, 35, 389, 373, 398, 8, 338],⟨areaIndex (1,4,6),true,(57379/500000)⟩⟩, .regular ⟨.polynomial 55,[23, 345, 8, 359, 365, 30, 269],⟨areaIndex (5,7,9),true,(124551/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(124551/1000000)⟩, ⟨areaIndex (1,4,6),true,(57379/500000)⟩, ⟨areaIndex (0,3,7),true,(1647/12500)⟩,
   ⟨areaIndex (2,4,8),true,(25517/200000)⟩, ⟨areaIndex (1,4,8),true,(204031/1000000)⟩, ⟨areaIndex (0,4,8),true,(204321/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(16381/100000)⟩, ⟨areaIndex (1,4,7),true,(104717/500000)⟩, ⟨areaIndex (4,5,7),true,(12691/62500)⟩,
   ⟨areaIndex (3,5,6),true,(42957/250000)⟩, ⟨areaIndex (4,5,9),true,(10533/50000)⟩, ⟨areaIndex (2,3,8),true,(124579/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[358, 25, 369, 352, 24, 348, 329],⟨areaIndex (5,8,9),true,(47837/250000)⟩⟩, .regular ⟨.polynomial 23,[395, 6, 357],⟨areaIndex (0,3,4),true,(390321/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 388, 33],⟨areaIndex (0,3,9),true,(384557/1000000)⟩⟩, .regular ⟨.polynomial 25,[46, 10, 370],⟨areaIndex (1,2,4),true,(431017/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[325, 8, 360],⟨areaIndex (1,3,4),true,(392287/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 8, 361],⟨areaIndex (2,3,4),true,(86291/250000)⟩⟩,
   .regular ⟨.polynomial 30,[371, 366, 6],⟨areaIndex (2,5,9),true,(310551/1000000)⟩⟩, .regular ⟨.polynomial 32,[361, 359, 6],⟨areaIndex (3,5,9),true,(94337/250000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(163709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[353, 363, 270, 403, 275, 389, 28],⟨areaIndex (1,7,8),true,(377/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[353, 361, 400, 401, 7, 365, 2],⟨areaIndex (3,6,9),true,(311131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[353, 17, 397, 49, 415, 7, 394],⟨areaIndex (1,2,7),true,(32179/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32179/250000)⟩, ⟨areaIndex (3,6,9),true,(311131/1000000)⟩, ⟨areaIndex (1,7,8),true,(377/3125)⟩,
   ⟨areaIndex (2,4,5),false,(163709/250000)⟩, ⟨areaIndex (3,5,9),true,(94337/250000)⟩, ⟨areaIndex (2,5,9),true,(310551/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(86291/250000)⟩, ⟨areaIndex (1,3,4),true,(392287/1000000)⟩, ⟨areaIndex (1,2,4),true,(431017/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(384557/1000000)⟩, ⟨areaIndex (0,3,4),true,(390321/1000000)⟩, ⟨areaIndex (5,8,9),true,(47837/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,4,8, true⟩,[46, 359, 47, 402, 17, 362, 51],⟨areaIndex (4,6,8),true,(13993/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[336, 41, 43, 403, 279, 32, 3],⟨areaIndex (1,6,7),true,(6387/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[354, 51, 36, 404, 418, 35, 397],⟨areaIndex (1,2,6),true,(208091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[353, 28, 395, 3, 417, 412, 13],⟨areaIndex (0,4,7),true,(234247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,5,9, true⟩,[353, 382, 393, 1, 391, 9],⟨areaIndex (5,6,9),true,(120409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[353, 46, 7, 5, 18, 34, 4],⟨areaIndex (4,6,7),true,(7817/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[349, 24, 391, 25, 418, 409, 40],⟨areaIndex (0,6,7),true,(152709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 27, 384, 386, 13, 43],⟨areaIndex (2,3,7),true,(74451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 385, 387, 307, 378],⟨areaIndex (3,5,7),false,(79521/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 29, 386, 388, 391, 376, 13],⟨areaIndex (3,7,9),true,(79899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,6, true⟩,[347, 370, 374, 378, 36, 413, 44],⟨areaIndex (0,6,8),true,(39263/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[348, 371, 375, 379, 3, 390, 383],⟨areaIndex (2,7,8),true,(51723/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(51723/500000)⟩, ⟨areaIndex (0,6,8),true,(39263/250000)⟩, ⟨areaIndex (3,7,9),true,(79899/500000)⟩,
   ⟨areaIndex (3,5,7),false,(79521/125000)⟩, ⟨areaIndex (2,3,7),true,(74451/500000)⟩, ⟨areaIndex (0,6,7),true,(152709/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(7817/50000)⟩, ⟨areaIndex (5,6,9),true,(120409/1000000)⟩, ⟨areaIndex (0,4,7),true,(234247/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(208091/1000000)⟩, ⟨areaIndex (1,6,7),true,(6387/40000)⟩, ⟨areaIndex (4,6,8),true,(13993/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[349, 372, 376, 380, 33, 375, 7],⟨areaIndex (5,6,8),true,(112853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[350, 373, 377, 381, 40, 33, 25],⟨areaIndex (5,7,8),true,(185337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 379, 380, 50, 6],⟨areaIndex (2,3,8),true,(6229/50000)⟩⟩, .regular ⟨.polynomial 40,[8, 413, 373],⟨areaIndex (0,6,9),true,(338709/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 405, 394],⟨areaIndex (1,2,5),true,(394091/1000000)⟩⟩, .regular ⟨.polynomial 43,[406, 15, 376],⟨areaIndex (1,5,7),true,(13827/40000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 33, 386],⟨areaIndex (2,3,4),true,(69033/200000)⟩⟩, .regular ⟨.polynomial 45,[398, 394, 13],⟨areaIndex (2,4,6),true,(17117/50000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 397, 48, 3, 412, 401, 319],⟨areaIndex (1,4,7),true,(209939/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 400, 395, 49, 403, 15, 303],⟨areaIndex (4,7,9),true,(163821/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[437, 34, 414, 423, 300, 26, 364],⟨areaIndex (0,3,7),true,(131761/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 421, 13],⟨areaIndex (0,3,9),true,(384559/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(384559/1000000)⟩, ⟨areaIndex (0,3,7),true,(131761/1000000)⟩, ⟨areaIndex (4,7,9),true,(163821/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(209939/1000000)⟩, ⟨areaIndex (2,4,6),true,(17117/50000)⟩, ⟨areaIndex (2,3,4),true,(69033/200000)⟩,
   ⟨areaIndex (1,5,7),true,(13827/40000)⟩, ⟨areaIndex (1,2,5),true,(394091/1000000)⟩, ⟨areaIndex (0,6,9),true,(338709/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6229/50000)⟩, ⟨areaIndex (5,7,8),true,(185337/1000000)⟩, ⟨areaIndex (5,6,8),true,(112853/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[24, 3, 403],⟨areaIndex (1,2,4),true,(86331/200000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(130967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[382, 392, 299, 432, 304, 418, 8],⟨areaIndex (1,7,8),true,(60347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[382, 390, 429, 430, 3, 394, 31],⟨areaIndex (3,6,9),true,(77783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[382, 6, 426, 24, 444, 3, 423],⟨areaIndex (1,2,7),true,(8049/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[364, 16, 18, 431, 307, 11, 2],⟨areaIndex (1,6,7),true,(4997/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[382, 25, 14, 432, 446, 13, 425],⟨areaIndex (1,2,6),true,(20887/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[381, 23, 423, 2, 445, 440, 41],⟨areaIndex (0,4,7),true,(7321/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[380, 20, 5, 3, 45, 12, 31],⟨areaIndex (4,6,7),true,(156377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[376, 11, 418, 12, 445, 436, 17],⟨areaIndex (0,6,7),true,(38247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 54, 411, 413, 416, 401, 38],⟨areaIndex (3,7,9),true,(159799/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 433, 0],⟨areaIndex (0,3,9),true,(4807/12500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(4807/12500)⟩, ⟨areaIndex (3,7,9),true,(159799/1000000)⟩, ⟨areaIndex (0,6,7),true,(38247/250000)⟩,
   ⟨areaIndex (4,6,7),true,(156377/1000000)⟩, ⟨areaIndex (0,4,7),true,(7321/31250)⟩, ⟨areaIndex (1,2,6),true,(20887/100000)⟩,
   ⟨areaIndex (1,6,7),true,(4997/31250)⟩, ⟨areaIndex (1,2,7),true,(8049/62500)⟩, ⟨areaIndex (3,6,9),true,(77783/250000)⟩,
   ⟨areaIndex (1,7,8),true,(60347/500000)⟩, ⟨areaIndex (2,4,5),false,(130967/200000)⟩, ⟨areaIndex (1,2,4),true,(86331/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 40,[2, 434, 394],⟨areaIndex (0,6,9),true,(84747/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 426, 415],⟨areaIndex (1,2,5),true,(39487/100000)⟩⟩,
   .regular ⟨.polynomial 43,[427, 8, 397],⟨areaIndex (1,5,7),true,(21619/62500)⟩⟩, .regular ⟨.polynomial 45,[418, 414, 6],⟨areaIndex (2,4,6),true,(342377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 417, 68, 2, 432, 421, 339],⟨areaIndex (1,4,7),true,(42039/200000)⟩⟩, .regular ⟨.polynomial 53,[13, 420, 415, 69, 423, 8, 323],⟨areaIndex (4,7,9),true,(6553/40000)⟩⟩,
   .regular ⟨.polynomial 17,[449, 402, 443, 410, 6, 404, 378],⟨areaIndex (0,4,8),true,(102161/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 2, 422],⟨areaIndex (1,2,4),true,(431979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[400, 410, 317, 450, 322, 436, 5],⟨areaIndex (1,7,8),true,(60359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[399, 3, 443, 13, 461, 1, 440],⟨areaIndex (1,2,7),true,(64409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[398, 41, 9, 448, 462, 8, 441],⟨areaIndex (1,2,6),true,(104633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,8, true⟩,[398, 405, 445, 13, 4, 46, 407],⟨areaIndex (4,7,8),true,(111917/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(111917/1000000)⟩, ⟨areaIndex (1,2,6),true,(104633/500000)⟩, ⟨areaIndex (1,2,7),true,(64409/500000)⟩,
   ⟨areaIndex (1,7,8),true,(60359/500000)⟩, ⟨areaIndex (1,2,4),true,(431979/1000000)⟩, ⟨areaIndex (0,4,8),true,(102161/500000)⟩,
   ⟨areaIndex (4,7,9),true,(6553/40000)⟩, ⟨areaIndex (1,4,7),true,(42039/200000)⟩, ⟨areaIndex (2,4,6),true,(342377/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(21619/62500)⟩, ⟨areaIndex (1,2,5),true,(39487/100000)⟩, ⟨areaIndex (0,6,9),true,(84747/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,6, false⟩,[396, 36, 3, 2, 61, 8, 47],⟨areaIndex (4,6,7),true,(156393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[392, 7, 434, 8, 461, 452, 12],⟨areaIndex (0,6,7),true,(153129/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 448, 408],⟨areaIndex (0,6,9),true,(339129/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 440, 429],⟨areaIndex (1,2,5),true,(197633/500000)⟩⟩,
   .regular ⟨.polynomial 47,[420, 417, 4],⟨areaIndex (3,4,7),true,(297917/1000000)⟩⟩, .regular ⟨.polynomial 14,[60, 430, 0, 1, 445, 434, 352],⟨areaIndex (1,4,7),true,(8413/40000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 433, 428, 1, 436, 5, 336],⟨areaIndex (4,7,9),true,(40957/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[398, 0, 440, 1, 467, 458, 4],⟨areaIndex (0,6,7),true,(153201/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 454, 414],⟨areaIndex (0,6,9),true,(339201/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(339201/1000000)⟩, ⟨areaIndex (0,6,7),true,(153201/1000000)⟩, ⟨areaIndex (4,7,9),true,(40957/250000)⟩,
   ⟨areaIndex (1,4,7),true,(8413/40000)⟩, ⟨areaIndex (3,4,7),true,(297917/1000000)⟩, ⟨areaIndex (1,2,5),true,(197633/500000)⟩,
   ⟨areaIndex (0,6,9),true,(339129/1000000)⟩, ⟨areaIndex (0,6,7),true,(153129/1000000)⟩, ⟨areaIndex (4,6,7),true,(156393/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(339201/1000000)⟩, ⟨areaIndex (3,4,7),true,(297917/1000000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpmpStage0
