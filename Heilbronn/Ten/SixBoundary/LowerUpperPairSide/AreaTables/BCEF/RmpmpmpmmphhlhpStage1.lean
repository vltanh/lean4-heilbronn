module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(670539/1000000)), ((813863/1000000),(1)), ((21133/200000),(393189/1000000)), ((397251/1000000),(774649/1000000)), ((209057/500000),(148731/200000)), ((212863/1000000),(20709/40000)), ((150123/250000),(44981/50000)), ((504821/1000000),(163007/200000)), ((788513/1000000),(1)), ((119863/1000000),(239969/500000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(354910490103/500000000000)⟩, ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩, ⟨areaIndex (1,5,9),false,(94503204691/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(590166183843/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16966125639/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(182559725889/250000000000)⟩, ⟨areaIndex (1,3,4),true,(354395881/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(215297904709/500000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(248166903/500000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 5]), ((-1),[0, 4])] (590166183843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16966125639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (215297904709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 8 0 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 9 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 8 1 3 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((20164/15625),[(0,5,9)]), ((-20164/15625),[(1,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((-1),[(0,5,9),(0,4,5)]), ((1156/625),[(0,5,9)]), ((-1156/625),[(0,4,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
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
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,5,7) 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,4,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 3 2 5 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 1 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 6 1 2 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 53, 59, 55, 12],⟨areaIndex (0,2,6),true,(122179/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 52, 55, 54, 13],⟨areaIndex (0,6,9),true,(2769/15625)⟩⟩,
   .regular ⟨.polynomial 2,[43, 37, 42, 39, 5],⟨areaIndex (2,3,7),true,(127481/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 29, 60, 49, 17],⟨areaIndex (1,3,8),true,(11907/125000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 30, 61, 44, 18],⟨areaIndex (2,3,8),true,(56921/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 32, 44, 35, 9],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 51, 41, 53, 43, 52, 15],⟨areaIndex (4,5,7),true,(98989/500000)⟩⟩, .regular ⟨.polynomial 7,[65, 27, 58, 35, 63, 29, 7],⟨areaIndex (0,4,8),true,(96077/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 28, 42, 36, 47, 30, 8],⟨areaIndex (2,4,8),true,(122877/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 27, 54, 60, 71, 3, 14],⟨areaIndex (0,3,7),true,(14837/125000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 53, 54, 35, 56, 31, 18],⟨areaIndex (5,7,8),true,(30019/200000)⟩⟩, .regular ⟨.polynomial 11,[41, 42, 49, 35, 51, 31, 15],⟨areaIndex (5,8,9),true,(92453/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(92453/500000)⟩, ⟨areaIndex (5,7,8),true,(30019/200000)⟩, ⟨areaIndex (0,3,7),true,(14837/125000)⟩,
   ⟨areaIndex (2,4,8),true,(122877/1000000)⟩, ⟨areaIndex (0,4,8),true,(96077/500000)⟩, ⟨areaIndex (4,5,7),true,(98989/500000)⟩,
   ⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (2,3,8),true,(56921/500000)⟩, ⟨areaIndex (1,3,8),true,(11907/125000)⟩,
   ⟨areaIndex (2,3,7),true,(127481/1000000)⟩, ⟨areaIndex (0,6,9),true,(2769/15625)⟩, ⟨areaIndex (0,2,6),true,(122179/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 4, 40],⟨areaIndex (0,3,4),true,(189077/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 58, 10],⟨areaIndex (1,2,3),true,(313481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 5, 42],⟨areaIndex (2,3,4),true,(329719/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 40, 4],⟨areaIndex (3,5,7),true,(67219/200000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 40, 4],⟨areaIndex (3,5,9),true,(185453/500000)⟩⟩, .support 17 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [44, 19] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(313481/1000000)⟩⟩, .regular ⟨.polynomial 19,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(670281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,2,3, true⟩,[36, 57, 74, 20, 37, 1],⟨areaIndex (2,3,6),false,(789757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 4, 72, 12, 88, 8, 70],⟨areaIndex (1,2,7),true,(119049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[35, 46, 76, 78, 10, 81],⟨areaIndex (0,3,6),true,(21119/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(21119/125000)⟩, ⟨areaIndex (1,2,7),true,(119049/1000000)⟩, ⟨areaIndex (2,3,6),false,(789757/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(670281/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(313481/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(149283/1000000)⟩, ⟨areaIndex (3,5,9),true,(185453/500000)⟩, ⟨areaIndex (3,5,7),true,(67219/200000)⟩,
   ⟨areaIndex (2,3,4),true,(329719/1000000)⟩, ⟨areaIndex (1,2,3),true,(313481/1000000)⟩, ⟨areaIndex (0,3,4),true,(189077/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[36, 47, 77, 79, 14, 53, 8],⟨areaIndex (3,6,7),true,(35643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[35, 43, 75, 77, 17, 47, 45],⟨areaIndex (4,7,8),true,(103477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[35, 23, 71, 3, 90, 86, 13],⟨areaIndex (0,4,7),true,(9147/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[33, 9, 69, 72, 90, 3, 25],⟨areaIndex (0,6,7),true,(1427/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 3, 61, 25, 94, 93, 91],⟨areaIndex (0,1,7),true,(51107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 22, 64, 66, 14, 69],⟨areaIndex (2,3,7),true,(71019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 23, 65, 67, 10, 60],⟨areaIndex (3,5,7),false,(80301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 24, 66, 68, 70, 58, 14],⟨areaIndex (3,7,9),true,(31473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[33, 52, 56, 60, 72, 70, 66],⟨areaIndex (2,5,8),true,(94453/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[34, 53, 57, 61, 3, 70, 65],⟨areaIndex (2,7,8),true,(25541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[35, 54, 58, 62, 18, 27, 52],⟨areaIndex (5,7,8),true,(79023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 60, 61, 75, 5],⟨areaIndex (2,3,8),true,(121031/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(121031/1000000)⟩, ⟨areaIndex (5,7,8),true,(79023/500000)⟩, ⟨areaIndex (2,7,8),true,(25541/250000)⟩,
   ⟨areaIndex (2,5,8),true,(94453/250000)⟩, ⟨areaIndex (3,7,9),true,(31473/200000)⟩, ⟨areaIndex (3,5,7),false,(80301/125000)⟩,
   ⟨areaIndex (2,3,7),true,(71019/500000)⟩, ⟨areaIndex (0,1,7),true,(51107/500000)⟩, ⟨areaIndex (0,6,7),true,(1427/12500)⟩,
   ⟨areaIndex (0,4,7),true,(9147/40000)⟩, ⟨areaIndex (4,7,8),true,(103477/1000000)⟩, ⟨areaIndex (3,6,7),true,(35643/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 61, 62, 75, 70, 68],⟨areaIndex (2,8,9),true,(59963/500000)⟩⟩, .support 21 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (20164/15625)⟩ [88, 54] ⟨areaIndex (1,5,9),true,(251763/500000)⟩,
   .support 22 ⟨areaIndex (0,5,9), areaIndex (0,4,5), areaIndex (0,4,9), (1156/625)⟩ [89, 50] ⟨areaIndex (0,4,9),true,(5907/12500)⟩, .regular ⟨.polynomial 23,[5, 64],⟨areaIndex (2,3,5),true,(351007/500000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 90, 8],⟨areaIndex (0,3,9),true,(369061/1000000)⟩⟩, .regular ⟨.polynomial 25,[94, 13, 60],⟨areaIndex (0,5,7),true,(938/3125)⟩⟩,
   .regular ⟨.polynomial 26,[87, 84, 10],⟨areaIndex (1,3,9),true,(68673/200000)⟩⟩, .regular ⟨.polynomial 27,[7, 34, 71],⟨areaIndex (2,3,4),true,(84227/250000)⟩⟩,
   .regular ⟨.polynomial 28,[72, 69, 18],⟨areaIndex (3,4,7),true,(289477/1000000)⟩⟩, .regular ⟨.polynomial 1,[100, 96, 6, 98, 57],⟨areaIndex (0,6,9),true,(183829/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 81, 6, 83, 25],⟨areaIndex (2,3,7),true,(36037/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 72, 0, 73, 16],⟨areaIndex (2,3,8),true,(122497/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(122497/1000000)⟩, ⟨areaIndex (2,3,7),true,(36037/250000)⟩, ⟨areaIndex (0,6,9),true,(183829/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(289477/1000000)⟩, ⟨areaIndex (2,3,4),true,(84227/250000)⟩, ⟨areaIndex (1,3,9),true,(68673/200000)⟩,
   ⟨areaIndex (0,5,7),true,(938/3125)⟩, ⟨areaIndex (0,3,9),true,(369061/1000000)⟩, ⟨areaIndex (2,3,5),true,(351007/500000)⟩,
   ⟨areaIndex (0,4,9),true,(5907/12500)⟩, ⟨areaIndex (1,5,9),true,(251763/500000)⟩, ⟨areaIndex (2,8,9),true,(59963/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[83, 44, 14, 94, 15, 93, 57],⟨areaIndex (5,7,8),true,(42723/250000)⟩⟩, .regular ⟨.polynomial 31,[96, 84, 4, 30, 94, 87, 29],⟨areaIndex (1,4,7),true,(176659/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 70, 101, 78, 9, 72, 50],⟨areaIndex (0,4,8),true,(40507/200000)⟩⟩, .regular ⟨.polynomial 32,[97, 71, 13, 79, 8, 73, 51],⟨areaIndex (1,4,8),true,(90897/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 72, 86, 80, 91, 74, 52],⟨areaIndex (2,4,8),true,(123801/1000000)⟩⟩, .regular ⟨.polynomial 9,[118, 71, 98, 104, 24, 36, 58],⟨areaIndex (0,3,7),true,(25053/200000)⟩⟩,
   .regular ⟨.polynomial 11,[84, 17, 92, 78, 14, 74, 58],⟨areaIndex (5,8,9),true,(190383/1000000)⟩⟩, .regular ⟨.polynomial 12,[112, 4, 83],⟨areaIndex (0,3,4),true,(77707/200000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 101, 9],⟨areaIndex (1,2,3),true,(356197/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 7, 94],⟨areaIndex (1,2,4),true,(97177/250000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 6, 86],⟨areaIndex (1,3,4),true,(7401/20000)⟩⟩, .regular ⟨.polynomial 14,[11, 6, 87],⟨areaIndex (2,3,4),true,(169649/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(169649/500000)⟩, ⟨areaIndex (1,3,4),true,(7401/20000)⟩, ⟨areaIndex (1,2,4),true,(97177/250000)⟩,
   ⟨areaIndex (1,2,3),true,(356197/1000000)⟩, ⟨areaIndex (0,3,4),true,(77707/200000)⟩, ⟨areaIndex (5,8,9),true,(190383/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25053/200000)⟩, ⟨areaIndex (2,4,8),true,(123801/1000000)⟩, ⟨areaIndex (1,4,8),true,(90897/500000)⟩,
   ⟨areaIndex (0,4,8),true,(40507/200000)⟩, ⟨areaIndex (1,4,7),true,(176659/1000000)⟩, ⟨areaIndex (5,7,8),true,(42723/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[86, 85, 11],⟨areaIndex (3,5,7),true,(89223/250000)⟩⟩, .regular ⟨.polynomial 16,[87, 85, 6],⟨areaIndex (3,5,9),true,(376383/1000000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [17, 63] ⟨areaIndex (4,7,9),true,(9291/62500)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(356197/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(330351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[77, 88, 118, 120, 9, 123],⟨areaIndex (0,3,6),true,(42647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 3, 116, 39, 132, 8, 114],⟨areaIndex (1,2,7),true,(62123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[77, 85, 117, 25, 16, 89, 87],⟨areaIndex (4,7,8),true,(52287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[77, 21, 113, 1, 132, 128, 12],⟨areaIndex (0,4,7),true,(58079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[75, 37, 111, 114, 132, 3, 23],⟨areaIndex (0,6,7),true,(461/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 63, 105, 107, 10, 30],⟨areaIndex (2,3,7),true,(73287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 64, 106, 108, 51, 101],⟨areaIndex (3,5,7),false,(159643/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(159643/250000)⟩, ⟨areaIndex (2,3,7),true,(73287/500000)⟩, ⟨areaIndex (0,6,7),true,(461/4000)⟩,
   ⟨areaIndex (0,4,7),true,(58079/250000)⟩, ⟨areaIndex (4,7,8),true,(52287/500000)⟩, ⟨areaIndex (1,2,7),true,(62123/500000)⟩,
   ⟨areaIndex (0,3,6),true,(42647/250000)⟩, ⟨areaIndex (2,4,5),false,(330351/500000)⟩, ⟨areaIndex (1,2,5),true,(356197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9291/62500)⟩, ⟨areaIndex (3,5,9),true,(376383/1000000)⟩, ⟨areaIndex (3,5,7),true,(89223/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 65, 107, 109, 111, 99, 10],⟨areaIndex (3,7,9),true,(15907/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[74, 93, 97, 101, 33, 111, 107],⟨areaIndex (2,5,8),true,(379309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[75, 94, 98, 102, 3, 111, 106],⟨areaIndex (2,7,8),true,(103011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 26, 100, 101, 35, 4],⟨areaIndex (2,3,8),true,(61793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 27, 101, 102, 115, 110, 108],⟨areaIndex (2,8,9),true,(15011/125000)⟩⟩, .regular ⟨.polynomial 23,[2, 102],⟨areaIndex (2,3,5),true,(702861/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 128, 5],⟨areaIndex (0,3,9),true,(75467/200000)⟩⟩, .regular ⟨.polynomial 25,[132, 9, 98],⟨areaIndex (0,5,7),true,(241/800)⟩⟩,
   .regular ⟨.polynomial 26,[125, 122, 7],⟨areaIndex (1,3,9),true,(34507/100000)⟩⟩, .regular ⟨.polynomial 27,[5, 28, 109],⟨areaIndex (2,3,4),true,(340387/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 107, 14],⟨areaIndex (3,4,7),true,(145287/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 118, 5, 120, 18],⟨areaIndex (2,3,7),true,(73423/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(73423/500000)⟩, ⟨areaIndex (3,4,7),true,(145287/500000)⟩, ⟨areaIndex (2,3,4),true,(340387/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(34507/100000)⟩, ⟨areaIndex (0,5,7),true,(241/800)⟩, ⟨areaIndex (0,3,9),true,(75467/200000)⟩,
   ⟨areaIndex (2,3,5),true,(702861/1000000)⟩, ⟨areaIndex (2,8,9),true,(15011/125000)⟩, ⟨areaIndex (2,3,8),true,(61793/500000)⟩,
   ⟨areaIndex (2,7,8),true,(103011/1000000)⟩, ⟨areaIndex (2,5,8),true,(379309/1000000)⟩, ⟨areaIndex (3,7,9),true,(15907/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[149, 23, 142, 129, 91],⟨areaIndex (0,3,7),true,(126907/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 110, 1, 111, 13],⟨areaIndex (2,3,8),true,(123749/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 131, 121, 27, 123, 132, 95],⟨areaIndex (4,5,7),true,(50019/250000)⟩⟩, .regular ⟨.polynomial 30,[122, 83, 12, 133, 13, 132, 96],⟨areaIndex (5,7,8),true,(10749/62500)⟩⟩,
   .regular ⟨.polynomial 31,[29, 123, 5, 24, 133, 126, 68],⟨areaIndex (1,4,7),true,(192329/1000000)⟩⟩, .regular ⟨.polynomial 7,[147, 109, 140, 117, 10, 111, 89],⟨areaIndex (0,4,8),true,(203489/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[136, 110, 52, 118, 9, 112, 90],⟨areaIndex (1,4,8),true,(181991/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 111, 125, 119, 130, 113, 91],⟨areaIndex (2,4,8),true,(61949/500000)⟩⟩,
   .regular ⟨.polynomial 11,[122, 15, 130, 116, 14, 112, 96],⟨areaIndex (5,8,9),true,(190541/1000000)⟩⟩, .regular ⟨.polynomial 12,[150, 3, 121],⟨areaIndex (0,3,4),true,(389489/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 139, 10],⟨areaIndex (1,2,3),true,(91023/250000)⟩⟩, .regular ⟨.polynomial 33,[28, 6, 132],⟨areaIndex (1,2,4),true,(16383/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(16383/40000)⟩, ⟨areaIndex (1,2,3),true,(91023/250000)⟩, ⟨areaIndex (0,3,4),true,(389489/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(190541/1000000)⟩, ⟨areaIndex (2,4,8),true,(61949/500000)⟩, ⟨areaIndex (1,4,8),true,(181991/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(203489/1000000)⟩, ⟨areaIndex (1,4,7),true,(192329/1000000)⟩, ⟨areaIndex (5,7,8),true,(10749/62500)⟩,
   ⟨areaIndex (4,5,7),true,(50019/250000)⟩, ⟨areaIndex (2,3,8),true,(123749/1000000)⟩, ⟨areaIndex (0,3,7),true,(126907/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[92, 5, 124],⟨areaIndex (1,3,4),true,(370247/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 5, 125],⟨areaIndex (2,3,4),true,(340647/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[124, 123, 10],⟨areaIndex (3,5,7),true,(11187/31250)⟩⟩, .regular ⟨.polynomial 16,[125, 123, 6],⟨areaIndex (3,5,9),true,(376541/1000000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [17, 101] ⟨areaIndex (4,7,9),true,(7461/50000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(91023/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(659353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[115, 126, 156, 158, 9, 161],⟨areaIndex (0,3,6),true,(170739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[115, 3, 154, 35, 170, 8, 152],⟨areaIndex (1,2,7),true,(126451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[115, 123, 155, 25, 15, 127, 125],⟨areaIndex (4,7,8),true,(52337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[115, 22, 151, 1, 170, 166, 12],⟨areaIndex (0,4,7),true,(233279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 20, 142, 144, 9, 29],⟨areaIndex (2,3,7),true,(9199/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(9199/62500)⟩, ⟨areaIndex (0,4,7),true,(233279/1000000)⟩, ⟨areaIndex (4,7,8),true,(52337/500000)⟩,
   ⟨areaIndex (1,2,7),true,(126451/1000000)⟩, ⟨areaIndex (0,3,6),true,(170739/1000000)⟩, ⟨areaIndex (2,4,5),false,(659353/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(91023/250000)⟩, ⟨areaIndex (4,7,9),true,(7461/50000)⟩, ⟨areaIndex (3,5,9),true,(376541/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11187/31250)⟩, ⟨areaIndex (2,3,4),true,(340647/1000000)⟩, ⟨areaIndex (1,3,4),true,(370247/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 21, 143, 145, 88, 138],⟨areaIndex (3,5,7),false,(638023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 22, 144, 146, 148, 136, 9],⟨areaIndex (3,7,9),true,(159227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[111, 130, 134, 138, 2, 147, 142],⟨areaIndex (2,7,8),true,(33/320)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 23, 136, 137, 33, 3],⟨areaIndex (2,3,8),true,(1936/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 24, 137, 138, 151, 146, 144],⟨areaIndex (2,8,9),true,(120111/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 138],⟨areaIndex (2,3,5),true,(28119/40000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 164, 4],⟨areaIndex (0,3,9),true,(189567/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 160, 7],⟨areaIndex (1,2,3),true,(73327/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 24, 144],⟨areaIndex (2,3,4),true,(170401/500000)⟩⟩, .regular ⟨.polynomial 28,[145, 142, 11],⟨areaIndex (3,4,7),true,(145337/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 153, 4, 155, 15],⟨areaIndex (2,3,7),true,(147221/1000000)⟩⟩, .regular ⟨.polynomial 36,[184, 20, 177, 164, 126],⟨areaIndex (0,3,7),true,(15887/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(15887/125000)⟩, ⟨areaIndex (2,3,7),true,(147221/1000000)⟩, ⟨areaIndex (3,4,7),true,(145337/500000)⟩,
   ⟨areaIndex (2,3,4),true,(170401/500000)⟩, ⟨areaIndex (1,2,3),true,(73327/200000)⟩, ⟨areaIndex (0,3,9),true,(189567/500000)⟩,
   ⟨areaIndex (2,3,5),true,(28119/40000)⟩, ⟨areaIndex (2,8,9),true,(120111/1000000)⟩, ⟨areaIndex (2,3,8),true,(1936/15625)⟩,
   ⟨areaIndex (2,7,8),true,(33/320)⟩, ⟨areaIndex (3,7,9),true,(159227/1000000)⟩, ⟨areaIndex (3,5,7),false,(638023/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[6, 145, 1, 146, 11],⟨areaIndex (2,3,8),true,(61963/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 174, 7, 184, 19, 17, 128],⟨areaIndex (0,2,6),true,(163243/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[160, 167, 157, 25, 159, 168, 131],⟨areaIndex (4,5,7),true,(100051/500000)⟩⟩, .regular ⟨.polynomial 31,[26, 158, 5, 21, 168, 161, 103],⟨areaIndex (1,4,7),true,(97459/500000)⟩⟩,
   .regular ⟨.polynomial 7,[182, 144, 175, 152, 9, 146, 124],⟨areaIndex (0,4,8),true,(12731/62500)⟩⟩, .regular ⟨.polynomial 8,[11, 145, 159, 153, 164, 147, 125],⟨areaIndex (2,4,8),true,(123911/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[156, 13, 164, 150, 12, 146, 130],⟨areaIndex (5,8,9),true,(95281/500000)⟩⟩, .regular ⟨.polynomial 12,[184, 2, 155],⟨areaIndex (0,3,4),true,(6089/15625)⟩⟩,
   .regular ⟨.polynomial 33,[23, 4, 165],⟨areaIndex (1,2,4),true,(414369/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 3, 157],⟨areaIndex (2,3,4),true,(340837/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[156, 154, 3],⟨areaIndex (3,5,9),true,(188281/500000)⟩⟩, .support 35 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [13, 132] ⟨areaIndex (4,7,9),true,(149271/1000000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(149271/1000000)⟩, ⟨areaIndex (3,5,9),true,(188281/500000)⟩, ⟨areaIndex (2,3,4),true,(340837/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(414369/1000000)⟩, ⟨areaIndex (0,3,4),true,(6089/15625)⟩, ⟨areaIndex (5,8,9),true,(95281/500000)⟩,
   ⟨areaIndex (2,4,8),true,(123911/1000000)⟩, ⟨areaIndex (0,4,8),true,(12731/62500)⟩, ⟨areaIndex (1,4,7),true,(97459/500000)⟩,
   ⟨areaIndex (4,5,7),true,(100051/500000)⟩, ⟨areaIndex (0,2,6),true,(163243/1000000)⟩, ⟨areaIndex (2,3,8),true,(61963/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(659163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[145, 156, 186, 188, 5, 191],⟨areaIndex (0,3,6),true,(170771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[145, 2, 184, 27, 200, 5, 182],⟨areaIndex (1,2,7),true,(126957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[144, 16, 180, 0, 198, 13, 1],⟨areaIndex (0,6,7),true,(729/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 13, 171, 173, 175, 163, 5],⟨areaIndex (3,7,9),true,(159249/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 187, 0],⟨areaIndex (0,3,9),true,(75869/200000)⟩⟩,
   .regular ⟨.polynomial 25,[191, 2, 157],⟨areaIndex (0,5,7),true,(3783/12500)⟩⟩, .regular ⟨.polynomial 7,[197, 159, 190, 167, 1, 161, 139],⟨areaIndex (0,4,8),true,(5093/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[150, 158, 190, 1, 0, 162, 160],⟨areaIndex (4,7,8),true,(104699/1000000)⟩⟩, .regular ⟨.polynomial 28,[169, 166, 0],⟨areaIndex (3,4,7),true,(290699/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(290699/1000000)⟩, ⟨areaIndex (4,7,8),true,(104699/1000000)⟩, ⟨areaIndex (0,4,8),true,(5093/25000)⟩,
   ⟨areaIndex (0,5,7),true,(3783/12500)⟩, ⟨areaIndex (0,3,9),true,(75869/200000)⟩, ⟨areaIndex (3,7,9),true,(159249/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(729/6250)⟩, ⟨areaIndex (1,2,7),true,(126957/1000000)⟩, ⟨areaIndex (0,3,6),true,(170771/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(659163/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(290699/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpStage1
